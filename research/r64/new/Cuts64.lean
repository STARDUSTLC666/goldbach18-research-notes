import Defs64
import AnyDrift64
import Rule64
/-! Every removed edge is checked on a partial transition table. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Goldbach18.Cuts64
open Cross49 Masks61 Patch60 Count64

inductive Trace
  | stop (p q n : ℕ) (i : ℤ)
  | drift (p q n : ℕ) (d : Bool) (k j : ℕ)
  | early (p q n a b m : ℕ)

def check (P : Plan) : Trace → Bool
  | .stop p q n i => Change62.verify P (.stop p q n i)
  | .drift p q n d k j => Drift64.checkAny (machine (Change62.partialWord P)) p q n d k j
  | .early p q n a b m => Rule64.verify P p q n a b m

abbrev Pin := Option (Slot × Digit)
abbrev Tests := List ((Digit × Digit) × Trace)

def pin (P : Plan) : Pin → Plan
  | none => P
  | some (j,b) => fun i => if i=j then some b else P i

def Holds (w : Word) : Pin → Prop
  | none => True
  | some (j,b) => w j=b

def audit (s : Start) (i j : Slot) (c : Pin) (L : Tests) : Bool :=
  L.all fun y => check (pin (Screen63.pairPlan s i j y.1.1 y.1.2) c) y.2

def covers (R S : Digit → ℕ) (A B : List Digit) (D : List (Digit × Digit)) : Bool :=
  A.all fun a =>
    let bad := (D.filter fun e => decide (e.1=a)).map Prod.snd
    B.all fun b => !(R a).testBit b.val || (S a).testBit b.val || decide (b∈bad)

variable {s : Start} {i j : Slot} {c : Pin} {w : Word} {z : Fin 18} {P : Plan} {L : Tests}
  {R S : Digit → ℕ} {A B : List Digit}

theorem sound (h : w ∈ space P) (d : Trace) (ok : check P d=true) : ¬Valid (machine w) 14 z := by
  cases d with
  | stop p q n i => exact Change62.sound h (.stop p q n i) ok
  | drift p q n d k j => exact Drift64.soundAny (p:=p) (q:=q) (n:=n) (d:=d) (k:=k) (j:=j) (Change62.covered h) ok
  | early p q n a b m => exact Rule64.sound (p:=p) (q:=q) (n:=n) (a:=a) (b:=b) (m:=m) h ok

lemma addPin (h : w ∈ space P) (e : Holds w c) : w ∈ space (pin P c) := by
  rcases c with _ | ⟨k,b⟩
  · exact h
  change w k=b at e
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases m : i=k
  · subst i
    simp [pin,options,e]
  simpa only [options,pin,ite_eq_right m] using Fintype.mem_piFinset.mp h i

theorem gate (t : audit s i j c L=true)
    (g : covers R S A B (L.map Prod.fst)=true)
    (h : w ∈ space (plan s true true)) (v : Valid (machine w) 14 z) (hc : Holds w c)
    (x : w i ∈ A) (y : w j ∈ B) (d : (R (w i)).testBit (w j).val=true) :
    (S (w i)).testBit (w j).val=true := by
  unfold covers at g
  have q := List.all_eq_true.mp (List.all_eq_true.mp g _ x) _ y
  simp only [d,Bool.not_true,Bool.false_or,Bool.or_eq_true] at q
  rcases q with r|r
  · exact r
  obtain ⟨⟨a,b⟩,e,m⟩ := List.mem_map.mp (of_decide_eq_true r)
  obtain ⟨u,p⟩ := List.mem_filter.mp e
  have eq : a=w i := of_decide_eq_true p
  change b=w j at m
  subst a b
  obtain ⟨⟨ab,l⟩,hl,he⟩ := List.mem_map.mp u
  change ab=(w i,w j) at he
  subst ab
  exact False.elim (sound (addPin (Screen63.specialize h i j) hc) l
    (List.all_eq_true.mp t _ hl) v)

end Goldbach18.Cuts64
#print axioms Goldbach18.Cuts64.sound
#print axioms Goldbach18.Cuts64.addPin
#print axioms Goldbach18.Cuts64.gate
