/-
Local synthesis at the left edge of the unary fields.
Table obtained from dukedomlyx's accepted 17-state machine, revision
18907f35. Remove O and leave E0, J0, J1, Q1 arbitrary.
-/
import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

namespace Ports16
inductive S | A | B | C | D | E | F | G | H | I | J | K | L | M | N | P | Q
  deriving DecidableEq, Repr
open S
abbrev Act := Option (Bool × Bool × S)
abbrev Key := S × Bool
abbrev Table := Key → Act
abbrev Partial := Key → Option Act
def Covers (m : Table) (p : Partial) := ∀ k a, p k = some a → m k = a
def part (v r j : Bool) : Partial
  | (A,b) => some (some <| if b == r then (true,true,A) else (false,true,K))
  | (B,b) => some (some <| if b then (true,true,B) else (false,false,C))
  | (C,b) => some (some <| if b then (!v,false,G) else (true,false,F))
  | (D,b) => some (some <| if b then (true,false,P) else (false,true,B))
  | (E,b) => if b then some (some (false,true,P)) else none
  | (F,b) => some (some <| if b == v then (true,true,F) else (true,false,M))
  | (G,b) => some (some <| if b then (v,false,G) else (!r,false,H))
  | (H,b) => some (some <| if b then (r,false,H) else (r,false,I))
  | (I,b) => some (some <| if b then (false,true,L) else (false,true,A))
  | (J,b) => if b == j then some none else none
  | (K,b) => some (some <| if b == v then (false,true,N) else (false,true,D))
  | (L,b) => some (some <| if b == r then (true,true,L) else (false,true,F))
  | (M,b) => some (some <| if b then (!v,false,G) else (false,true,B))
  | (N,b) => some (some <| if b == v then (true,true,N) else (true,true,B))
  | (P,b) => some (some <| if b then (true,true,P) else (true,false,Q))
  | (Q,b) => if b then none else some (some (false,false,E))

abbrev Bits := List Bool
structure Cfg where
  s : S
  l : Bits
  r : Bits
  deriving DecidableEq, Repr

def start (b : Bool) : Cfg := ⟨E,[b],[false,false,true]⟩
def goal (b : Bool) : Cfg :=
  if b then ⟨Q,[],[false,true,false,true]⟩ else ⟨P,[false,false,false,false],[]⟩
def out (c : Cfg) := c.r.isEmpty
def key (c : Cfg) : Key := (c.s,c.r.headD false)
def move (c : Cfg) : Act → Option Cfg
  | none => none
  | some (x,true,t) => some ⟨t,x::c.l,c.r.tail⟩
  | some (x,false,t) =>
    match c.l with
    | [] => none
    | b::u => some ⟨t,u,b::x::c.r.tail⟩
def reaches (m : Table) (y c : Cfg) : Nat → Prop
  | 0 => c=y
  | n+1 => out c = false ∧ ∃ d, move c (m (key c)) = some d ∧ reaches m y d n
def joint (m : Table) := ∀ b, ∃ n, reaches m (goal b) (start b) n

inductive Obs | no | yes | ask (k : Key) | unknown
  deriving DecidableEq, Repr
def probe (p : Partial) (y c : Cfg) (past : List Cfg) : Nat → Obs
  | 0 => .unknown
  | n+1 =>
    if c = y then .yes
    else if out c || past.contains c then .no
    else match p (key c) with
      | none => .ask (key c)
      | some a => match move c a with
        | none => .no
        | some d => probe p y d (c::past) n

def values : List Act :=
  none::([A,B,C,D,E,F,G,H,I,J,K,L,M,N,P,Q].flatMap fun s =>
    [some (false,false,s),some (true,false,s),some (false,true,s),some (true,true,s)])
def patch (p : Partial) (k : Key) (a : Act) : Partial :=
  fun b => if b=k then some a else p b
def both (p : Partial) : Obs :=
  match probe p (goal false) (start false) [] 30 with
  | .yes => probe p (goal true) (start true) [] 30
  | o => o
def exclude (p : Partial) : Nat → Bool
  | 0 => false
  | n+1 =>
    match both p with
    | .no => true
    | .ask k => values.all fun a => exclude (patch p k a) n
    | _ => false

def earlier (m : Table) (y c : Cfg) (past : List Cfg) :=
  ∀ a ∈ past, ∀ n, reaches m y a n → ∃ k, k<n ∧ reaches m y c k

theorem probe_ok {m : Table} {p : Partial} (h : Covers m p) {y c : Cfg}
    {past : List Cfg} (old : earlier m y c past) {n : Nat}
    (way : reaches m y c n) (fuel : Nat) : probe p y c past fuel ≠ .no := by
  induction fuel generalizing past c n with
  | zero => intro e; contradiction
  | succ f ih =>
    rw [probe]
    split
    · intro e; contradiction
    next ne =>
      cases n with
      | zero => exact (ne way).elim
      | succ n =>
        obtain ⟨hc,d,hd,g⟩ := way
        have fresh : c ∉ past := by
          intro yes
          have loop (j : Nat) : ¬ reaches m y c j := by
            induction j using Nat.strongRecOn with
            | ind j step =>
              intro v
              obtain ⟨k,lt,w⟩ := old c yes j v
              exact step k lt w
          exact loop (n+1) ⟨hc,d,hd,g⟩
        simp only [hc,List.contains_eq_mem,decide_eq_false fresh,Bool.or_self,
          Bool.false_eq_true,ite_false]
        cases cp : p (key c) with
        | none => intro e; contradiction
        | some a =>
          rw [h _ _ cp] at hd
          simp only [hd]
          apply ih _ g
          intro x hx j w
          have next (u : Nat) (hu : u ≤ j) (v : reaches m y c u) :
              ∃ k, k<j ∧ reaches m y d k := by
            cases u with
            | zero => exact (ne v).elim
            | succ k =>
              obtain ⟨_,b,hb,z⟩ := v
              rw [h _ _ cp,hd] at hb
              cases Option.some.inj hb
              exact ⟨_,hu,z⟩
          rcases List.mem_cons.mp hx with rfl|hx
          · exact next _ (Nat.le_refl _) w
          obtain ⟨k,lt,t⟩ := old _ hx j w
          exact next _ (Nat.le_of_lt lt) t

theorem both_ok {m : Table} {p : Partial} (h : Covers m p) (j : joint m) : both p ≠ .no := by
  have a (b : Bool) : probe p (goal b) (start b) [] 30 ≠ .no := by
    obtain ⟨n,hb⟩ := j b
    exact probe_ok h (by simp [earlier]) hb _
  unfold both
  split
  · exact a true
  next => exact a false

theorem member (a : Act) : a ∈ values := by
  rcases a with _ | ⟨b,d,s⟩
  · exact List.mem_cons_self
  cases s <;> cases b <;> cases d <;> decide

theorem sound {m : Table} {p : Partial} (h : Covers m p) (j : joint m)
   (fuel : Nat) : exclude p fuel = false := by
  induction fuel generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [exclude]
    split
    next e => exact (both_ok h j e).elim
    next k _ =>
      apply Bool.eq_false_iff.mpr
      intro test
      have t := List.all_eq_true.mp test (m k) (member _)
      have ok : Covers m (patch p k (m k)) := by
        intro b a e
        unfold patch at e
        split at e
        next be => exact be.symm ▸ Option.some.inj e
        next => exact h _ _ e
      rw [ih ok] at t
      contradiction
    · rfl
theorem deadZero (v r : Bool) : exclude (part v r false) 4 = true := by
  cases v <;> cases r <;> decide +kernel
theorem deadOne (v r : Bool) : exclude (part v r true) 4 = true := by
  cases v <;> cases r <;> decide +kernel

theorem noHaltAux (m : Table) (v r j : Bool) (h : Covers m (part v r j)) : ¬ joint m := by
  intro J
  have t := sound h J 4
  cases j
  · rw [deadZero] at t; contradiction
  · rw [deadOne] at t; contradiction
end Ports16
#print axioms Ports16.noHaltAux
