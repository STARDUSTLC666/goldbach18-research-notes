/-
A local obstruction for a proposed reduction of dukedomlyx's 17-state
blank-search table, revision 18907f35, to sixteen states. C is merged into
M. The two independent colours r,v of the trial counter and the instruction
D0 are completely free. O0 is kept as the exhaustion halt.
-/
import Std

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 7000000
namespace Compact16
inductive S | A | B | D | E | F | G | H | I | J | K | L | M | N | O | P | Q
  deriving DecidableEq, Repr
open S
abbrev Act := Option (Bool × Bool × S)
structure Type16 where
  v : Bool
  r : Bool
  d : Act
def step (m : Type16) (s : S) (b : Bool) : Act :=
  match s with
  | A => if b == m.r then some (true,true,A) else some (false,true,K)
  | B => if b then some (true,true,B) else some (false,false,M)
  | D => if b then some (true,false,P) else m.d
  | E => if b then some (false,true,P) else some (false,false,J)
  | F => if b == m.v then some (true,true,F) else some (true,false,M)
  | G => if b then some (m.v,false,G) else some (!m.r,false,H)
  | H => if b then some (m.r,false,H) else some (m.r,false,I)
  | I => if b then some (false,true,L) else some (false,true,A)
  | J => if b then some (false,true,P) else some (false,true,J)
  | K => if b == m.v then some (false,true,N) else some (false,true,D)
  | L => if b == m.r then some (true,true,L) else some (false,true,F)
  | M => if b then some (!m.v,false,G) else some (false,true,B)
  | N => if b == m.v then some (true,true,N) else some (true,true,B)
  | O => if b then some (true,true,B) else none
  | P => if b then some (true,true,P) else some (true,false,Q)
  | Q => if b then some (false,false,O) else some (false,false,E)

abbrev Bits := List Bool
structure Cfg where
  s : S
  l : Bits -- nearest cell first
  r : Bits -- starts with the cell currently under the head
  deriving DecidableEq, Repr
def bit (l : Bits) := l.headD false
def move (c : Cfg) (w dir : Bool) (t : S) : Cfg :=
  if dir then ⟨t,w::c.l,c.r.tail⟩
  else ⟨t,c.l.tail,bit c.l::w::c.r.tail⟩
def tick (m : Type16) (c : Cfg) : Option Cfg :=
  (step m c.s (bit c.r)).map fun (w,dir,t) => move c w dir t
def visit (m : Type16) (cut ok : Cfg → Bool) (c : Cfg) : Nat → Prop
  | 0 => cut c = true ∧ ok c = true
  | n+1 => cut c = false ∧ ∃ d, tick m c = some d ∧ visit m cut ok d n
def dry (c : Cfg) : Bool := c.s == B && !(bit c.r)
def normal (c : Cfg) : Bool := dry c && bit c.l
def portal (c : Cfg) : Bool :=
  c.l.take 6 == [true,true,false,false,false,true] && !(bit c.r.tail)
def prompt : Cfg := ⟨D,[false,false,true,true,true,true],[false,true,true]⟩
def second (l : Bits) : Cfg := ⟨D,false::false::l,[]⟩
def opens (m : Type16) : Prop := ∃ n, visit m dry portal prompt n
def rises (m : Type16) (l : Bits) : Prop := ∃ n, visit m normal (fun _ => true) (second l) n

def avoids (m : Type16) (c : Cfg) : Prop := ∀ n, ¬ visit m dry portal c n

theorem escapes (m : Type16) (s : S) (w : Bool)
    (h : step m s false = some (w,true,s)) (l : Bits)
    (ok cut : Cfg → Bool) (hcut : ∀ a, cut ⟨s,a,[]⟩ = false) :
    ∀ n, ¬visit m cut ok ⟨s,l,[]⟩ n := by
  intro n
  induction n generalizing l with
  | zero => simp [visit,hcut]
  | succ n ih =>
    rintro ⟨_,d,eq,e⟩
    change Option.map _ (step m s false) = _ at eq
    rw [h] at eq
    cases Option.some.inj eq
    exact ih _ e

def longAct (d : Act) : Bool :=
  match d with
  | some (_,true,A) | some (false,true,H) | some (true,false,H)
  | some (true,false,I) => true
  | _ => false

def gone (m : Type16) (c : Cfg) : Bool :=
  c.r.isEmpty && c.s != B &&
   (match step m c.s false with
    | some (_,true,t) => t == c.s
    | _ => false)
def wave (m : Type16) (c : Cfg) : Bool :=
  m.v && m.r && longAct m.d && c.s == D && c.r.isEmpty &&
   c.l.take 2 == [false,false]
def loopK (m : Type16) (c : Cfg) : Bool :=
  m.v && m.d == some (false,false,K) && c.s == D &&
  c.r.head? == some false && c.l.head? == some false

def verify (m : Type16) (c : Cfg) : Nat → Bool
 | 0 => false
 | n+1 =>
   if dry c then !portal c
   else if gone m c || wave m c || loopK m c then true
   else match tick m c with
   | none => true
   | some d => verify m d n

def keep (m : Type16) : Bool :=
  match m.d with
  | some (false,true,B) | some (false,true,O) => true
  | some (false,true,F) | some (false,true,N) => !m.v
  | some (false,false,A) => !m.v && m.r
  | _ => false

def checkOne (m : Type16) := keep m || verify m prompt 60
def check (v r : Bool) := checkOne ⟨v,r,none⟩ &&
  [A,B,D,E,F,G,H,I,J,K,L,M,N,O,P,Q].all fun s =>
   [false,true].all fun w => [false,true].all fun d =>
    checkOne ⟨v,r,some (w,d,s)⟩
def travel (m : Type16) (cut : Cfg → Bool) (c : Cfg) : Nat → Option Cfg
  | 0 => some c
  | n+1 => if cut c then none else (tick m c).bind fun d => travel m cut d n

theorem earlier {m : Type16} {cut ok : Cfg → Bool} {c y : Cfg} {n k : Nat}
    (pos : 0 < k) (way : travel m cut c k = some y)
    (hit : visit m cut ok c n) : ∃ j, j < n ∧ visit m cut ok y j := by
  suffices ∃ j, j+k=n ∧ visit m cut ok y j by
    obtain ⟨j,h,e⟩ := this
    exact ⟨j,by omega,e⟩
  clear pos
  induction k generalizing n c with
  | zero =>
    cases Option.some.inj way
    exact ⟨_,rfl,hit⟩
  | succ k ih =>
    cases n with
    | zero => simp [travel,hit.1] at way
    | succ n =>
      obtain ⟨a,d,st,q⟩ := hit
      simp only [travel,a,Bool.false_eq_true,ite_false,st,Option.bind_some] at way
      obtain ⟨j,hj,b⟩ := ih way q
      exact ⟨j,by omega,b⟩

theorem noWave (d : Act) (h : longAct d = true) (l : Bits) :
    avoids ⟨true,true,d⟩ (second l) := by
  intro n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    intro hit
    have cut (u : Bits) (k : Nat) (pos : 0<k)
        (way : travel ⟨true,true,d⟩ dry (second l) k = some (second u)) : False := by
      obtain ⟨j,jl,jh⟩ := earlier pos way hit
      exact ih j jl u jh
    have hd : (∃ w, d = some (w,true,A)) ∨ d = some (false,true,H) ∨
         d = some (true,false,H) ∨ d = some (true,false,I) := by
      cases d with
      | none => contradiction
      | some z =>
        rcases z with ⟨w,b,s⟩
        cases b <;> cases s <;> cases w <;> first | contradiction | simp
    rcases hd with ⟨w,rfl⟩ | rfl | rfl | rfl
    · exact cut (w::false::false::l) 3 (by decide) rfl
    · exact cut (true::false::false::false::l) 6 (by decide) rfl
    · exact cut (true::true::false::l) 7 (by decide) rfl
    · exact cut (true::false::false::l) 5 (by decide) rfl

theorem trapped {m : Type16} {c : Cfg}
    (h : (gone m c || wave m c || loopK m c) = true) : avoids m c := by
  rcases m with ⟨v,r,d⟩
  rcases c with ⟨s,l,u⟩
  simp only [Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · simp [gone] at h
    rcases h with ⟨⟨rfl,ne⟩,h⟩
    split at h
    next w t e =>
      have hs : t=s := by simpa using h
      subst t
      exact escapes _ _ _ e _ portal dry (by simp [dry,ne])
    next => contradiction
  · simp [wave] at h
    rcases h with ⟨⟨⟨⟨⟨rfl,rfl⟩,h⟩,rfl⟩,rfl⟩,a⟩
    match l with
    | x::y::l =>
      simp at a
      rcases a with ⟨rfl,rfl⟩
      exact noWave _ h l
    | [] | [_] => simp at a
  · simp [loopK,List.head?_eq_some_iff] at h
    rcases h with ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,⟨u,rfl⟩⟩,⟨l,rfl⟩⟩
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hit
      obtain ⟨j,hj,h⟩ := earlier (k:=2) (by decide)
        (y:=⟨D,false::l,false::u⟩) (by rfl) hit
      exact ih j hj h

theorem rejects {m : Type16} {c : Cfg} {k : Nat}
    (h : verify m c k = true) : avoids m c := by
  induction k generalizing c with
  | zero => contradiction
  | succ k ih =>
    simp only [verify] at h
    split at h
    next hcut =>
      intro n hit
      cases n with
      | zero => simp [hit.2] at h
      | succ n => simp [hit.1] at hcut
    next nc =>
      split at h
      next ht => exact trapped ht
      next =>
        intro n hit
        cases n with
        | zero => exact nc hit.1
        | succ n =>
          obtain ⟨_,d,st,q⟩ := hit
          rw [st] at h
          exact ih h _ q

theorem tested (v r : Bool) : check v r = true := by
  cases v <;> cases r <;> decide +kernel

theorem force {m : Type16} (ok : opens m) : keep m = true := by
  rcases m with ⟨v,r,d⟩
  have h := tested v r
  simp only [check,Bool.and_eq_true,List.all_eq_true] at h
  have t : checkOne ⟨v,r,d⟩ = true := by
    cases d with
    | none => exact h.1
    | some a =>
      rcases a with ⟨w,b,s⟩
      exact h.2 s (by cases s <;> decide) w (by cases w <;> decide) b (by cases b <;> decide)
  rw [checkOne,Bool.or_eq_true] at t
  rcases t with h|h
  · exact h
  · obtain ⟨i,y⟩ := ok
    exact (rejects h i y).elim

theorem form (m : Type16) (h : keep m = true) :
    m.d = some (false,true,B) ∨ m.d = some (false,true,O) ∨
    (m.v = false ∧ m.d = some (false,true,F)) ∨
    (m.v = false ∧ m.d = some (false,true,N)) ∨
    (m.v = false ∧ m.r = true ∧ m.d = some (false,false,A)) := by
  rcases m with ⟨v,r,_ | ⟨w,b,s⟩⟩
  · contradiction
  cases w <;> cases b <;> cases s <;> first | contradiction | simp [keep] at h ⊢ <;> simp_all

theorem opens_iff (m : Type16) : opens m ↔ keep m = true := by
  refine ⟨force,fun h => ?_⟩
  rcases m with ⟨v,r,d⟩
  rcases form _ h with hd | hd | ⟨hv,hd⟩ | ⟨hv,hd⟩ | ⟨hv,hr,hd⟩ <;> dsimp only at *
  all_goals subst_vars
  all_goals first
    | exact ⟨3,rfl,_,rfl,rfl,_,rfl,rfl,_,rfl,rfl,rfl⟩
    | exact ⟨5,rfl,_,rfl,rfl,_,rfl,rfl,_,rfl,rfl,_,rfl,rfl,_,rfl,rfl,rfl⟩

theorem inside (m : Type16) (l : Bits) :
    ∀ n, ¬visit m normal (fun _ => true) ⟨M,l,[false,false]⟩ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e
    obtain ⟨j,hj,t⟩ := earlier (k:=2) (by decide)
      (y:=⟨M,l,[false,false]⟩) (by rfl) e
    exact ih j hj t

theorem no_rise (m : Type16) (l : Bits) (ok : opens m) : ¬ rises m l := by
  rcases m with ⟨v,r,d⟩
  rintro ⟨n,e⟩
  rcases form _ (force ok) with hd | hd | ⟨hv,hd⟩ | ⟨hv,hd⟩ | ⟨hv,hr,hd⟩ <;>
    dsimp only at * <;> subst_vars
  · obtain ⟨j,_,t⟩ := earlier (k:=2) (by decide)
      (y:=⟨M,false::false::l,[false,false]⟩) (by rfl) e
    exact inside _ _ j t
  · obtain ⟨j,_,t⟩ := earlier (k:=1) (by decide)
      (y:=⟨O,false::false::false::l,[]⟩) (by rfl) e
    cases j with
    | zero => have z := t.1; contradiction
    | succ j => obtain ⟨_,_,u,_⟩ := t; contradiction
  · obtain ⟨j,_,t⟩ := earlier (k:=1) (by decide)
      (y:=⟨F,false::false::false::l,[]⟩) (by rfl) e
    exact escapes _ F true (by rfl) _ _ _ (by intros; rfl) j t
  · obtain ⟨j,_,t⟩ := earlier (k:=1) (by decide)
      (y:=⟨N,false::false::false::l,[]⟩) (by rfl) e
    exact escapes _ N true (by rfl) _ _ _ (by intros; rfl) j t
  · obtain ⟨j,_,t⟩ := earlier (k:=3) (by decide)
      (y:=⟨N,false::false::false::l,[]⟩) (by rfl) e
    exact escapes _ N true (by rfl) _ _ _ (by intros; rfl) j t

end Compact16
#print axioms Compact16.opens_iff
#print axioms Compact16.no_rise
