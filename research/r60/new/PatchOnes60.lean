import PatchCore60
/-! Fix only sixteen read-one entries of the 17-state board. All
eighteen read-zero entries and two more read-one entries are free.
The only nonunit displacements are 2 and 3. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000
namespace Goldbach18.Patch60
open Cross49 Strip58 Drift59 Powers58 Finset Function Drop60

def preset (U : Machine 18) : Machine 18 := fun i =>
  ((U i).1,if i=5 ∨ i=17 then (U i).2 else (OneRepair60.tm i).2)

def movable (d : Bool) : Finset (Fin 18) :=
  if d then {0,1,5,7,8,14,17} else {5,10,11,12,15,17}

theorem room (U : Machine 18) : Room (preset U) 7 := by
  intro d
  refine ⟨movable d,by cases d <;> decide,?_⟩
  intro s t h ne
  cases d <;> fin_cases s <;>
    first | decide | (solve | simp [act,preset,OneRepair60.tm,OneRepair60.board,OneRepair60.rows,OneRepair60.wheel] at h) |
      (simp [act,preset,OneRepair60.tm,OneRepair60.board,OneRepair60.rows,OneRepair60.wheel] at h; exact (ne h).elim)

lemma future {f : Fin 18 → Fin 18} {s : Fin 18} (n : ℕ) (h : 1 < minimalPeriod f s)
    (fixed : f (f^[n] s) = f^[n] s) : False := by
  have p : s ∈ periodicPts f := minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
  have one : minimalPeriod f (f^[n] s) = 1 := minimalPeriod_eq_one_iff_isFixedPt.mpr fixed
  rw [minimalPeriod_apply_iterate p] at one
  omega

theorem fee (U : Machine 18) : cost (strides (preset U)) ≤ 7 := by
  apply charge
  refine ⟨{5,7,8,10,11,12,17},by decide,?_⟩
  intro s h
  fin_cases s <;> first | decide | exact (future 3 h rfl).elim

theorem twoThree (U : Machine 18) :
    2 ∈ strides (preset U) ∧ 3 ∈ strides (preset U) := by
  have first : ∀ i ∈ Ico 1 2, (follow (preset U))^[i] 7 ≠ 7 := by
    intro i hi
    have := mem_Ico.mp hi
    rw [show i=1 by omega]
    exact (show (8 : Fin 18) ≠ 7 by decide)
  refine ⟨Drift59.cycle (s:=7) (by decide) rfl rfl first,?_⟩
  have per : IsPeriodicPt (follow (preset U)) 3 10 := rfl
  have p := per.minimalPeriod_le (by decide)
  have b := per.minimalPeriod_pos (by decide)
  let f := follow (preset U)
  have g : f^[minimalPeriod f 10] 10=10 := iterate_minimalPeriod
  have h : minimalPeriod f 10=3 := by
    change minimalPeriod f 10 ≤ 3 at p
    change 0 < minimalPeriod f 10 at b
    interval_cases minimalPeriod f 10
    ·
      exact (show (11 : Fin 18) ≠ 10 by decide) g |>.elim
    ·
      exact (show (12 : Fin 18) ≠ 10 by decide) g |>.elim
    rfl
  refine belongs.mpr ⟨by decide,10,?_⟩
  unfold drift
  rw [h]
  rfl

theorem sixSteps (U : Machine 18) : Compatible (preset U) 6 := by
  have all : ∀ S ∈ parts 7 7, 2 ∈ S → 3 ∈ S → ∀ d ∈ S, d ∣ 6 := by decide +kernel
  have u : strides (preset U) ⊆ Icc 1 7 := by
    intro d hd
    exact mem_Icc.mpr ⟨(belongs.mp hd).1.le,
      (single_le_sum (f:=fun n => n) (fun _ _ => Nat.zero_le _) hd).trans (fee U)⟩
  exact all _ (listed u (fee U)) (twoThree U).1 (twoThree U).2

variable {U : Machine 18} {o z : Fin 18}

theorem required (v : Valid (preset U) o z) (q : ℕ) (hq : 2 ≤ q) (cop : q.Coprime 6) :
    Mark (preset U) o q 7 :=
  need (room U) (by decide) (sixSteps U) (by decide) v hq cop

theorem threeErasures (v : Valid (preset U) o z) :
    Writes (preset U) o 2 25 1 26 3 := by
  refine ⟨(v.updates 2 25 le_rfl (by decide)).2 (by decide +kernel),?_⟩
  intro n f tr
  exact (required v 25 (by decide) (by decide)).count tr

end Goldbach18.Patch60
#print axioms Goldbach18.Patch60.room
#print axioms Goldbach18.Patch60.fee
#print axioms Goldbach18.Patch60.sixSteps
#print axioms Goldbach18.Patch60.required
#print axioms Goldbach18.Patch60.threeErasures
