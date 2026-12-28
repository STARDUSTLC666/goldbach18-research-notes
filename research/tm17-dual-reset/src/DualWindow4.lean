import DualLoop
import DualCells
-- Generated certificates. All transitions are checked by the kernel.
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 12000000
namespace TM17.Dual.Reset

theorem case1RQ1RN : Outcome (some (true,true,16),some (true,true,13)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 13 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,true,16),some (true,true,13)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ1RO : Outcome (some (true,true,16),some (true,true,14)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 3 0
    (fun w => (one 1 (zero 1 (one 1 w)))) (cert (some (true,true,16),some (true,true,14)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ1RQ : Outcome (some (true,true,16),some (true,true,16)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 1 0
    (fun w => (one 1 w)) (cert (some (true,true,16),some (true,true,16)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)
end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.case1RQ1RQ
