import Bounds62
/-! Trust only reached coincidences and tape bits at true halts.
An unspecified transition has no power to certify a halt. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
namespace Goldbach18.Change62
open Cross49 Seed54 Patch60 Masks61

variable {P : Plan} {w : Word} {z : Fin 18} {s : Start}

def partialWord (P : Plan) : Word := fun i => (P i).getD 0

lemma forced (h : w ∈ space P) (i : Slot) {v : Digit} (u : P i=some v) : w i=v := by
  have a := Fintype.mem_piFinset.mp h i
  simpa only [options,u,Finset.mem_singleton] using a

lemma covered (h : w ∈ space P) : Extends (machine (partialWord P)) (machine w) id := by
  intro s b v d t a
  have ar (x : Word) : act (machine x) s b=decode (x (index s b)).val := by cases b <;> rfl
  change act (machine w) s b=some (v,d,t)
  rw [ar] at a ⊢
  unfold partialWord at a
  cases e : P (index s b) with
  | none =>
    rw [e] at a
    contradiction
  | some x =>
    rw [e] at a
    rw [forced h _ e]
    exact a

def verify (P : Plan) : Cert → Bool
  | .stop p q n i =>
    match snap (machine (partialWord P)) 14 p q n with
    | none => false
    | some t => decide (1≤p ∧ 2≤q ∧ P (index t.s t.here)=some 0 ∧ Malformed (view t) i)
  | .meet p q n a b m =>
    match snap (machine (partialWord P)) 14 p q n with
    | none => false
    | some t => decide (1≤p ∧ 2≤q ∧ 1≤a ∧ 2≤b ∧ ClashAt p q n a b m ∧
        snap (machine (partialWord P)) 14 a b m=some t)

theorem sound (h : w ∈ space P) (c : Cert) (ok : verify P c=true) : ¬Valid (machine w) 14 z := by
  intro v
  have promote {p q n : ℕ} {t : Tape 18}
      (g : snap (machine (partialWord P)) 14 p q n=some t) :
      run (machine w) (pair 14 p q) n=some (view t) :=
    (covered h).run (correct g)
  cases c with
  | stop p q n i =>
    simp only [verify] at ok
    split at ok
    · contradiction
    next t ht =>
      obtain ⟨hp,hq,m,bad⟩ := of_decide_eq_true ok
      apply mismatch v hp hq (promote ht) _ bad
      apply Option.map_eq_none_iff.mpr
      have u := forced h _ m
      have a : act (machine w) t.s t.here=decode (w (index t.s t.here)).val := by
        cases t.here <;> rfl
      rw [u] at a
      exact a
  | meet p q n a b m =>
    simp only [verify] at ok
    split at ok
    · contradiction
    next t ht =>
      obtain ⟨hp,hq,ha,hb,e,g⟩ := of_decide_eq_true ok
      exact conflict v hp hq ha hb e (promote ht) (promote g)

abbrev Patch := Option Digit × Option Digit × Option Digit
def fill (s : Start) (x : Patch) : Plan := fun i =>
  if i.val=22 then x.1 else if i.val=24 then x.2.1 else
  if i.val=34 ∧ s ≠ .one then x.2.2 else some (digit (template s) i)

def fits (x : Option Digit) (c : Digit) := x=none ∨ x=some c
instance (x : Option Digit) (c : Digit) : Decidable (fits x c) := by unfold fits;infer_instance

theorem extend (h : w ∈ space (plan s false true)) {x : Patch}
    (l : fits x.1 (w 22)) (m : fits x.2.1 (w 24)) (r : fits x.2.2 (w 34)) :
    w ∈ space (fill s x) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases j : i.val=22
  · have eq : i=22 := Fin.ext j
    subst i
    rcases l with e|e <;> simp [options,fill,e]
  by_cases k : i.val=24
  · have eq : i=24 := Fin.ext k
    subst i
    rcases m with e|e <;> simp [options,fill,e]
  by_cases d : i.val=34 ∧ s≠.one
  · have eq : i=34 := Fin.ext d.1
    subst i
    rcases r with e|e <;> simp [options,fill,e,d.2]
  have t : fill s x i=plan s false true i := by
    unfold fill plan
    rw [ite_eq_right j,ite_eq_right k,ite_eq_right d,ite_eq_right (by grind)]
  have u := Fintype.mem_piFinset.mp h i
  unfold options at *
  rw [t]
  exact u

end Goldbach18.Change62
#print axioms Goldbach18.Change62.sound
#print axioms Goldbach18.Change62.extend
