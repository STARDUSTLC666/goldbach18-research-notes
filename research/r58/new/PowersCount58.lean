import Mathlib
/-! State cost of observing a power of one finite self-map.
Reserve one cycle for every distinct positive orbit period. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Goldbach18.Powers58
open Finset Function
variable {α : Type} [Fintype α] {f : α → α} {S : Finset ℕ} {k : ℕ}

noncomputable def periods (f : α → α) : Finset ℕ :=
  (univ.image (minimalPeriod f)).erase 0

abbrev cost (S : Finset ℕ) := ∑ p ∈ S, p

lemma member {p : ℕ} : p ∈ periods f ↔ 0 < p ∧ ∃ x, minimalPeriod f x = p := by
  simp [periods, Nat.pos_iff_ne_zero]

omit [Fintype α] in
lemma step_period {x : α} (hx : x ∈ periodicPts f) (n : ℕ) :
    f^[n] x ∈ periodicPts f := by
  rw [← minimalPeriod_pos_iff_mem_periodicPts, minimalPeriod_apply_iterate hx]
  exact minimalPeriod_pos_of_mem_periodicPts hx

omit [Fintype α] in
lemma before {x : α} {i n : ℕ} (h : f^[n] x ∉ periodicPts f) (le : i ≤ n) :
    f^[i] x ∉ periodicPts f := by
  intro a
  have z := step_period a (n-i)
  rw [← iterate_add_apply, Nat.sub_add_cancel le] at z
  exact h z

omit [Fintype α] in
lemma chain {x : α} {n : ℕ} (h : f^[n] x ∉ periodicPts f) :
    Injective (fun i : Fin (n+1) => f^[i.val] x) := by
  have sep {i j : ℕ} (lt : i < j) (hj : j ≤ n) (eq : f^[i] x = f^[j] x) : False := by
    apply before h (lt.le.trans hj)
    apply mk_mem_periodicPts (Nat.sub_pos_of_lt lt)
    change f^[j-i] (f^[i] x) = f^[i] x
    rw [← iterate_add_apply,Nat.sub_add_cancel lt.le,eq]
  intro a b e
  rcases lt_trichotomy a b with lt|eq|gt
  · exact (sep lt (Nat.lt_succ_iff.mp b.isLt) e).elim
  · exact eq
  · exact (sep gt (Nat.lt_succ_iff.mp a.isLt) e.symm).elim

abbrev Slots (S : Finset ℕ) := Σ d : ↥S, Fin d.val

theorem count (S : Finset ℕ) : Fintype.card (Slots S) = cost S := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_coe_sort S id

theorem reserve (f : α → α) :
    ∃ slot : Slots (periods f) → α, Injective slot ∧ ∀ z, slot z ∈ periodicPts f := by
  have avail (d : ↥(periods f)) := (member.mp d.property).2
  choose x hx using avail
  have pos (d : ↥(periods f)) : x d ∈ periodicPts f :=
    minimalPeriod_pos_iff_mem_periodicPts.mp (by rw [hx]; exact (member.mp d.property).1)
  let slot : Slots (periods f) → α := fun z => f^[z.2.val] (x z.1)
  have iden (z : Slots (periods f)) : minimalPeriod f (slot z) = z.1.val :=
    (minimalPeriod_apply_iterate (pos z.1) _).trans (hx _)
  refine ⟨slot, ?_, fun z => step_period (pos z.1) _⟩
  rintro ⟨d,i⟩ ⟨e,j⟩ eq
  have a : d = e := Subtype.ext ((iden ⟨d,i⟩).symm.trans
    ((congrArg (minimalPeriod f) eq).trans (iden ⟨e,j⟩)))
  subst e
  have u : i.val < minimalPeriod f (x d) := by rw [hx];exact i.isLt
  have v : j.val < minimalPeriod f (x d) := by rw [hx];exact j.isLt
  have same : i = j := Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod u v).mp eq)
  rw [same]

theorem paid (f : α → α) : cost (periods f) ≤ Fintype.card α := by
  obtain ⟨slot,inj,_⟩ := reserve f
  rw [← count]
  exact Fintype.card_le_of_injective slot inj

theorem reached (f : α → α) (x : α) :
    f^[Fintype.card α - cost (periods f)] x ∈ periodicPts f := by
  by_contra h
  obtain ⟨slot,inj,periodic⟩ := reserve f
  have r := Fintype.card_le_of_injective _ (Sum.elim_injective.mpr
    ⟨chain h, inj, fun a b eq => before h (Nat.lt_succ_iff.mp a.isLt)
      (by rw [show f^[a.val] x = slot b from eq];exact periodic b)⟩)
  rw [Fintype.card_sum,Fintype.card_fin,count] at r
  omega

theorem populated (f : Fin k → Fin k) (hk : 0 < k) : (periods f).Nonempty :=
  ⟨_,member.mpr ⟨minimalPeriod_pos_of_mem_periodicPts (reached f ⟨0,hk⟩),_,rfl⟩⟩

end Goldbach18.Powers58
#print axioms Goldbach18.Powers58.reserve
#print axioms Goldbach18.Powers58.paid
#print axioms Goldbach18.Powers58.reached
