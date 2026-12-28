import DriftReturn59
/-! A single set of seven freely programmable states pays for all
non-unit primitive displacements of a progressing controller. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Goldbach18.Drift59
open Function Port56 Finset Powers58
variable {g : Plug} {d : ℕ}

theorem reserveFree (pr : Progress g) (hd : d ∈ strides (board g)) :
    ∃ x, drift (board g) x = d ∧ ∀ i < d, (follow (board g))^[i] x ∈ free := by
  by_cases y : drift (board g) 1 = d
  · rw [←y] at hd ⊢
    exact reserveB pr (belongs.mp hd).1
  obtain ⟨x,e,avail⟩ := reserveCore pr hd
  refine ⟨x,e,?_⟩
  intro i hi
  have z := avail i hi
  change (follow (board g))^[i] x ∈ insert 1 free at z
  apply (mem_insert.mp z).resolve_left
  intro a
  have big := (belongs.mp hd).1
  have v : x ∈ periodicPts (follow (board g)) :=
    minimalPeriod_pos_iff_mem_periodicPts.mp (by have := size (board g) x;omega)
  have r := rotate _ _ v i
  rw [a] at r
  exact y (r.trans e)

theorem seven (pr : Progress g) : cost (strides (board g)) ≤ 7 := by
  have avail (d : ↥(strides (board g))) := reserveFree pr d.property
  choose x hx useFree using avail
  have paid (d : ↥(strides (board g))) : d.val ≤ minimalPeriod (follow (board g)) (x d) :=
    (hx d).symm.le.trans (size _ _)
  have pos (d : ↥(strides (board g))) : x d ∈ periodicPts (follow (board g)) :=
    minimalPeriod_pos_iff_mem_periodicPts.mp
      (lt_trans Nat.zero_lt_one ((belongs.mp d.property).1.trans_le (paid d)))
  let slot : Slots (strides (board g)) → ↥free := fun z =>
    ⟨(follow (board g))^[z.2.val] (x z.1),useFree _ _ z.2.isLt⟩
  have iden (z : Slots (strides (board g))) : drift (board g) (slot z).val = z.1.val :=
    (rotate _ _ (pos z.1) _).trans (hx _)
  have inj : Injective slot := by
    rintro ⟨d,i⟩ ⟨e,j⟩ eq
    have a : d = e := Subtype.ext ((iden ⟨d,i⟩).symm.trans
      ((congrArg (fun y : ↥free => drift (board g) y.val) eq).trans (iden ⟨e,j⟩)))
    subst e
    have same : i = j := Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (i.isLt.trans_le (paid d)) (j.isLt.trans_le (paid d))).mp (congrArg Subtype.val eq))
    rw [same]
  have bound := Fintype.card_le_of_injective slot inj
  rw [count,Fintype.card_coe,show free.card=7 by decide] at bound
  exact bound

end Goldbach18.Drift59
#print axioms Goldbach18.Drift59.seven
