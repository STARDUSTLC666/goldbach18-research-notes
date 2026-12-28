import Drift59
/-! Distinct displacements greater than one require disjoint cycles.
The budget depends only on the number of states on nontrivial cycles. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Goldbach18.Drift59
open Function Finset Powers58 Strip58 Port56
variable {k c : ℕ} {M : Machine k}

noncomputable def strides (M : Machine k) : Finset ℕ :=
  (univ.image (drift M)).filter (fun i => 1 < i)

theorem belongs {d : ℕ} :
    d ∈ strides M ↔ 1 < d ∧ ∃ s, drift M s = d := by
  simp [strides,and_comm]

def Budget (M : Machine k) (c : ℕ) : Prop :=
  ∃ S : Finset (Fin k), S.card ≤ c ∧ ∀ s, 1 < minimalPeriod (follow M) s → s ∈ S

theorem charge (h : Budget M c) : cost (strides M) ≤ c := by
  obtain ⟨S,le,sup⟩ := h
  have avail (d : ↥(strides M)) := (belongs.mp d.property).2
  choose x hx using avail
  have big (d : ↥(strides M)) := (belongs.mp d.property).1
  have paid (d : ↥(strides M)) : d.val ≤ minimalPeriod (follow M) (x d) := by
    rw [←hx d]
    exact size M _
  have pos (d : ↥(strides M)) : x d ∈ periodicPts (follow M) :=
    minimalPeriod_pos_iff_mem_periodicPts.mp (lt_trans Nat.zero_lt_one ((big d).trans_le (paid d)))
  let slot : Slots (strides M) → ↥S := fun z =>
    ⟨(follow M)^[z.2.val] (x z.1),sup _ (by
      rw [minimalPeriod_apply_iterate (pos _)]
      exact (big _).trans_le (paid _))⟩
  have iden (z : Slots (strides M)) : drift M (slot z).val = z.1.val :=
    (rotate M _ (pos z.1) _).trans (hx _)
  have inj : Injective slot := by
    rintro ⟨d,i⟩ ⟨e,j⟩ eq
    have a : d = e := Subtype.ext ((iden ⟨d,i⟩).symm.trans
      ((congrArg (fun y : ↥S => drift M y.val) eq).trans (iden ⟨e,j⟩)))
    subst e
    have u := i.isLt.trans_le (paid d)
    have v := j.isLt.trans_le (paid d)
    have same : i = j := Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod u v).mp
      (congrArg Subtype.val eq))
    rw [same]
  have bound := Fintype.card_le_of_injective slot inj
  rw [count,Fintype.card_coe] at bound
  exact bound.trans le

lemma fixedNext {s : Fin k} (e : follow M (follow M s) = follow M s)
    (h : 1 < minimalPeriod (follow M) s) : False := by
  have p : s ∈ periodicPts (follow M) :=
    minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
  have one : minimalPeriod (follow M) (follow M s) = 1 :=
    minimalPeriod_eq_one_iff_isFixedPt.mpr e
  rw [minimalPeriod_apply p] at one
  omega

theorem port (g : Plug) : Budget (board g) 10 := by
  refine ⟨Probe.allowed true,by decide,?_⟩
  intro s h
  fin_cases s <;> first | decide | exact (fixedNext rfl h).elim

theorem ten (g : Plug) : cost (strides (board g)) ≤ 10 := charge (port g)

end Goldbach18.Drift59
#print axioms Goldbach18.Drift59.charge
#print axioms Goldbach18.Drift59.ten
