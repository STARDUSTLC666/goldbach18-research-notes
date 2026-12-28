import DriftFront59
/-! The first d states immediately after B on a cycle of displacement d
cannot contain B, R or O. The two right steps from O are essential. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Drift59
open Port56 Function
variable {g : Plug} {i : ℕ}

theorem passingR (pr : Progress g) (h : 1 < drift (board g) 1)
    (e : (follow (board g))^[i] 1 = 17) :
    drift (board g) 1 + 2 ≤ minimalPeriod (follow (board g)) 1 := by
  have pos : (1:Fin 18) ∈ periodicPts (follow (board g)) :=
    minimalPeriod_pos_iff_mem_periodicPts.mp (by have := size (board g) 1;omega)
  have a := rotate _ _ pos i
  have b := minimalPeriod_apply_iterate pos i
  rw [e] at a b
  rw [←a,←b]
  exact saveTwo pr (by omega)

theorem passingO (pr : Progress g) (h : 1 < drift (board g) 1)
    (short : i < drift (board g) 1)
    (e : (follow (board g))^[i+1] 1 = 14) : False := by
  have r : (follow (board g))^[i+2] 1 = 17 := by
    rw [iterate_succ_apply',e];rfl
  have hit : (follow (board g))^[i+3] 1 = 1 := by
    rw [iterate_succ_apply',r];rfl
  have per : IsPeriodicPt (follow (board g)) (i+3) 1 := hit
  have save := passingR pr h r
  have upper := per.minimalPeriod_le (by omega)
  have eq : minimalPeriod (follow (board g)) 1 = i+3 := by omega
  have z : travel (board g) 1 (i+3) = travel (board g) 1 (i+1)+2 := by
    rw [show i+3=i+1+2 by omega,add,e,show travel (board g) 14 2=2 from rfl]
  have y : travel (board g) 1 (i+2) = travel (board g) 1 (i+1)+1 := by
    rw [show i+2=i+1+1 by omega,add,e,show travel (board g) 14 1=1 from rfl]
  have low : (i:ℤ)+1 ≤ travel (board g) 1 (i+3) := by
    unfold drift at short
    rw [eq] at short
    have := bound (board g) 1 (i+1)
    omega
  apply frontier pr hit (by omega)
  intro t lt
  have f := add (board g) 1 t (i+3-t)
  rw [Nat.add_sub_of_le lt.le] at f
  have u := bound (board g) ((follow (board g))^[t] 1) (i+3-t)
  have v := bound (board g) 1 t
  by_cases t1 : t=i+1
  · subst t;omega
  by_cases t2 : t=i+2
  · subst t;omega
  omega

def free : Finset (Fin 18) := {6,7,8,10,11,12,13}

theorem found {s : Fin 18} (h : 1 < minimalPeriod (follow (board g)) s)
    (o : s≠14) (r : s≠17) (b : s≠1) : s ∈ free := by
  have := inside h o r
  change s ∈ insert 1 free at this
  exact (Finset.mem_insert.mp this).resolve_left b

theorem reserveB (pr : Progress g) (h : 1 < drift (board g) 1) :
    ∃ x, drift (board g) x = drift (board g) 1 ∧
      ∀ i < drift (board g) 1, (follow (board g))^[i] x ∈ free := by
  have b := saveB pr h
  have pos : (1:Fin 18) ∈ periodicPts (follow (board g)) :=
    minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
  refine ⟨follow (board g) 1, rotate _ _ pos 1,?_⟩
  intro i hi
  rw [← iterate_succ_apply]
  apply found (g:=g) (by rw [minimalPeriod_apply_iterate pos];omega) (passingO pr h hi)
  · intro e
    have two := passingR pr h e
    have r : IsPeriodicPt (follow (board g)) (i+2) 1 := by
      change (follow (board g))^[i+2] 1=1
      rw [iterate_succ_apply',e]
      rfl
    have := r.minimalPeriod_le (by omega)
    omega
  intro e
  have r : IsPeriodicPt (follow (board g)) (i+1) 1 := e
  have := r.minimalPeriod_le (by omega)
  omega

end Goldbach18.Drift59
#print axioms Goldbach18.Drift59.passingO
#print axioms Goldbach18.Drift59.reserveB
