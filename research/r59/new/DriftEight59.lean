import DriftHalt59
/-! Pay for every nonunit displacement using only B and the seven
programmable states. In a cycle through R, start just after R and stop
at least two steps before its return. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Goldbach18.Drift59
open Function Port56 Finset Powers58
variable {g : Plug} {d : ℕ}

def core : Finset (Fin 18) := {1,6,7,8,10,11,12,13}

lemma inside {s : Fin 18} (h : 1 < minimalPeriod (follow (board g)) s)
    (a : s≠14) (b : s≠17) : s ∈ core := by
  fin_cases s <;> first | decide | exact (fixedNext rfl h).elim | exact (a rfl).elim | exact (b rfl).elim

lemma reserveR (pr : Progress g) (h : 1 < drift (board g) 17) :
    ∃ x, drift (board g) x = drift (board g) 17 ∧
      ∀ i < drift (board g) 17, (follow (board g))^[i] x ≠ 14 ∧
        (follow (board g))^[i] x ≠ 17 := by
  have bound := saveTwo pr h
  have pos : (17:Fin 18) ∈ periodicPts (follow (board g)) :=
    minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
  refine ⟨follow (board g) 17, rotate _ _ pos 1,?_⟩
  intro i hi
  rw [← iterate_succ_apply]
  constructor
  · intro e
    have r : IsPeriodicPt (follow (board g)) (i+2) 17 := by
      change (follow (board g))^[i+2] 17=17
      rw [iterate_succ_apply',e]
      rfl
    have := r.minimalPeriod_le (by omega)
    omega
  intro e
  have r : IsPeriodicPt (follow (board g)) (i+1) 17 := e
  have := r.minimalPeriod_le (by omega)
  omega

lemma reserveCore (pr : Progress g) (hd : d ∈ strides (board g)) :
    ∃ x, drift (board g) x = d ∧ ∀ i < d, (follow (board g))^[i] x ∈ core := by
  obtain ⟨big,t,ht⟩ := belongs.mp hd
  obtain ⟨x,e,avoid⟩ : ∃ x, drift (board g) x = d ∧
      ∀ i < d, (follow (board g))^[i] x ≠ 14 ∧ (follow (board g))^[i] x ≠ 17 := by
    by_cases y : drift (board g) 17 = d
    · rw [←y] at big ⊢
      exact reserveR pr big
    have hp : t ∈ periodicPts (follow (board g)) :=
      minimalPeriod_pos_iff_mem_periodicPts.mp (by have := size (board g) t;omega)
    refine ⟨t,ht,?_⟩
    intro i _
    constructor
    · intro u
      have z := rotate _ _ hp (i+1)
      rw [iterate_succ_apply',u,show follow (board g) 14=17 from rfl] at z
      exact y (z.trans ht)
    intro u
    have z := rotate _ _ hp i
    rw [u] at z
    exact y (z.trans ht)
  have lo : 1 < minimalPeriod (follow (board g)) x := by have := size (board g) x;omega
  have v := minimalPeriod_pos_iff_mem_periodicPts.mp (show 0 < minimalPeriod (follow (board g)) x by omega)
  refine ⟨x,e,?_⟩
  intro i hi
  exact inside (by rw [minimalPeriod_apply_iterate v];exact lo) (avoid i hi).1 (avoid i hi).2

theorem eight (pr : Progress g) : cost (strides (board g)) ≤ 8 := by
  have avail (d : ↥(strides (board g))) := reserveCore pr d.property
  choose x hx useCore using avail
  have paid (d : ↥(strides (board g))) : d.val ≤ minimalPeriod (follow (board g)) (x d) :=
    (hx d).symm.le.trans (size _ _)
  have pos (d : ↥(strides (board g))) : x d ∈ periodicPts (follow (board g)) :=
    minimalPeriod_pos_iff_mem_periodicPts.mp
      (lt_trans Nat.zero_lt_one ((belongs.mp d.property).1.trans_le (paid d)))
  let slot : Slots (strides (board g)) → ↥core := fun z =>
    ⟨(follow (board g))^[z.2.val] (x z.1),useCore _ _ z.2.isLt⟩
  have iden (z : Slots (strides (board g))) : drift (board g) (slot z).val = z.1.val :=
    (rotate _ _ (pos z.1) _).trans (hx _)
  have inj : Injective slot := by
    rintro ⟨d,i⟩ ⟨e,j⟩ eq
    have a : d = e := Subtype.ext ((iden ⟨d,i⟩).symm.trans
      ((congrArg (fun y : ↥core => drift (board g) y.val) eq).trans (iden ⟨e,j⟩)))
    subst e
    have same : i = j := Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (i.isLt.trans_le (paid d)) (j.isLt.trans_le (paid d))).mp (congrArg Subtype.val eq))
    rw [same]
  have bound := Fintype.card_le_of_injective slot inj
  rw [count,Fintype.card_coe,show core.card=8 by decide] at bound
  exact bound

end Goldbach18.Drift59
#print axioms Goldbach18.Drift59.reserveCore
#print axioms Goldbach18.Drift59.eight
