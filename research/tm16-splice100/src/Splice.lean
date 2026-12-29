/-
Untimed turning tests for the accepted 17-state program.
Based on the R98 bounded-space checker by STARDUSTLC666 and Codex,
rewritten for this table, the two turn arms and the four new tests.
The accepted table is due to dukedomlyx with OpenAI Codex, see NOTICE.
-/
import Std
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 6000

namespace Splice100
inductive S | A | B | C | D | E | F | G | H | I | J | K | L | O | N | P | Q
  deriving DecidableEq, Repr
open S
abbrev Act := Option (Bool × Bool × S)
abbrev Key := S × Bool
abbrev Table := Key → Act
abbrev Partial := Key → Option Act
def Covers (m : Table) (p : Partial) := ∀ k a, p k = some a → m k = a
def part (freeQ : Bool) : Partial
  | (A,b) => some (some <| if b then (true,true,A) else (false,true,K))
  | (B,b) => if b then some (some (true,true,B)) else none
  | (C,_) => none
  | (D,b) => some (some <| if b then (true,false,P) else (false,true,B))
  | (E,b) => some (some <| if b then (false,true,P) else (false,false,J))
  | (F,b) => if b then none else some (some (true,true,F))
  | (G,b) => some (some <| if b then (false,false,G) else (false,false,H))
  | (H,b) => some (some <| if b then (true,false,H) else (true,false,I))
  | (I,b) => some (some <| if b then (false,true,L) else (false,true,A))
  | (J,b) => some (some <| if b then (false,true,P) else (false,true,J))
  | (K,b) => some (some <| if b then (false,true,D) else (false,true,N))
  | (L,b) => some (some <| if b then (true,true,L) else (false,true,F))
  | (O,b) => if b then none else some none
  | (N,b) => some (some <| if b then (true,true,B) else (true,true,N))
  | (P,b) => some (some <| if b then (true,true,P) else (true,false,Q))
  | (Q,b) => if b then (if freeQ then none else some (some (false,false,O)))
              else some (some (false,false,E))

abbrev Bits := List Bool
structure Cfg where
  s : S
  l : Bits
  r : Bits
  deriving DecidableEq, Repr

inductive Test | turn | entry | wrap | grow
  deriving DecidableEq, Repr
open Test

/-- One extra false at the extreme left is a sentinel and may not be read. -/
def start : Test → Cfg
  | turn => ⟨F,[true,false],[true]⟩
  | entry => ⟨B,[true,false],[false]⟩
  | wrap => ⟨F,[false,false],[true,false]⟩
  | grow => ⟨B,[false,false,false],[false]⟩

def goal : Test → Cfg
  | turn => ⟨G,[],[false,true,true]⟩
  | entry => ⟨G,[],[false,true,false]⟩
  | wrap => ⟨G,[false],[false,true,false]⟩
  | grow => ⟨G,[],[false,true,true,false]⟩

def out (c : Cfg) := c.r.isEmpty || c.l.isEmpty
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
def joint (m : Table) := ∀ b : Test, ∃ n, reaches m (goal b) (start b) n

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
  none::([A,B,C,D,E,F,G,H,I,J,K,L,O,N,P,Q].flatMap fun s =>
    [some (false,false,s),some (true,false,s),some (false,true,s),some (true,true,s)])
def patch (p : Partial) (k : Key) (a : Act) : Partial :=
  fun b => if b=k then some a else p b
def check (p : Partial) : List Test → Obs
  | [] => .yes
  | i::rest => match probe p (goal i) (start i) [] 20 with
    | .yes => check p rest
    | o => o

def both (p : Partial) := check p [turn,entry,wrap,grow]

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

theorem check_ok {m : Table} {p : Partial} (h : Covers m p) (j : joint m)
    (tests : List Test) : check p tests ≠ .no := by
  induction tests with
  | nil => intro eq; contradiction
  | cons i xs ih =>
    obtain ⟨n,hb⟩ := j i
    have a := probe_ok (past:=[]) h (by simp [earlier]) hb 20
    rw [check]
    split
    · exact ih
    next => exact a

theorem both_ok {m : Table} {p : Partial} (h : Covers m p) (j : joint m) : both p ≠ .no :=
  check_ok h j _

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

end Splice100
#print axioms Splice100.sound
