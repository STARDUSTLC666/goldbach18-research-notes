import SeedCert42
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Goldbach18.Mirror41.Shift.Seed42

def batch (i j : Bool) (r : Fin 4) :=
  (List.finRange 19).all fun q => test i j r q false && test i j r q true

theorem batches (i j : Bool) (r : Fin 4) : batch i j r = true := by
  cases i <;> cases j <;> fin_cases r <;> decide +kernel

theorem tested (i j : Bool) (r : Fin 4) (q : Fin 19) (d : Bool) :
    test i j r q d = true := by
  have t := batches i j r
  unfold batch at t
  have u := Bool.and_eq_true_iff.mp (List.all_eq_true.mp t q (List.mem_finRange q))
  cases d
  · exact u.1
  · exact u.2

end Goldbach18.Mirror41.Shift.Seed42
#print axioms Goldbach18.Mirror41.Shift.Seed42.batches
#print axioms Goldbach18.Mirror41.Shift.Seed42.tested
