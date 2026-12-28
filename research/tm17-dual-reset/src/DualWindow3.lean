import DualLoop
import DualCells
-- Generated certificates. All transitions are checked by the kernel.
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 12000000
namespace TM17.Dual.Reset

theorem case1RP0LP : Outcome (some (true,true,15),some (false,false,15)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 6 0
    (fun w => w) (cert (some (true,true,15),some (false,false,15)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP0RA : Outcome (some (true,true,15),some (false,true,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 12 0
    (fun w => (one 1 (zero 2 (one 2 (zero 1 w))))) (cert (some (true,true,15),some (false,true,0)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP0RD : Outcome (some (true,true,15),some (false,true,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 10 0
    (fun w => (one 1 (zero 3 w))) (cert (some (true,true,15),some (false,true,3)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP0RH : Outcome (some (true,true,15),some (false,true,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 19 0
    (fun w => (one 5 (zero 2 w))) (cert (some (true,true,15),some (false,true,7)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP0RI : Outcome (some (true,true,15),some (false,true,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 13 0
    (fun w => (one 1 (zero 2 (one 2 (zero 2 w))))) (cert (some (true,true,15),some (false,true,8)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP0RK : Outcome (some (true,true,15),some (false,true,10)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 11 0
    (fun w => (one 1 (zero 2 (one 1 (zero 1 w))))) (cert (some (true,true,15),some (false,true,10)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP0RL : Outcome (some (true,true,15),some (false,true,11)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 24 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,true,15),some (false,true,11)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP0RO : Outcome (some (true,true,15),some (false,true,14)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 9 0
    (fun w => (zero 1 (one 1 (zero 1 w)))) (cert (some (true,true,15),some (false,true,14)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP0RP : Outcome (some (true,true,15),some (false,true,15)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 11 0
    (fun w => (zero 1 (one 1 (zero 1 w)))) (cert (some (true,true,15),some (false,true,15)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP0RQ : Outcome (some (true,true,15),some (false,true,16)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 1 0
    (fun w => (zero 1 w)) (cert (some (true,true,15),some (false,true,16)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP1LA : Outcome (some (true,true,15),some (true,false,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 14 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,true,15),some (true,false,0)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP1LH : Outcome (some (true,true,15),some (true,false,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 16 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,true,15),some (true,false,7)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP1LI : Outcome (some (true,true,15),some (true,false,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 26 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,true,15),some (true,false,8)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP1RA : Outcome (some (true,true,15),some (true,true,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 12 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,true,15),some (true,true,0)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP1RD : Outcome (some (true,true,15),some (true,true,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 10 0
    (fun w => (zero 1 (one 2 (zero 1 w)))) (cert (some (true,true,15),some (true,true,3)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP1RE : Outcome (some (true,true,15),some (true,true,4)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 17 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,true,15),some (true,true,4)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP1RF : Outcome (some (true,true,15),some (true,true,5)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 21 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,true,15),some (true,true,5)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP1RG : Outcome (some (true,true,15),some (true,true,6)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 38 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,true,15),some (true,true,6)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP1RH : Outcome (some (true,true,15),some (true,true,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 31 0
    (fun w => (one 5 (zero 2 w))) (cert (some (true,true,15),some (true,true,7)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP1RI : Outcome (some (true,true,15),some (true,true,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 13 0
    (fun w => (one 1 (zero 2 (one 2 (zero 1 (one 1 w)))))) (cert (some (true,true,15),some (true,true,8)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP1RK : Outcome (some (true,true,15),some (true,true,10)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 11 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,true,15),some (true,true,10)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP1RL : Outcome (some (true,true,15),some (true,true,11)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 34 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,true,15),some (true,true,11)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP1RM : Outcome (some (true,true,15),some (true,true,12)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 17 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,true,15),some (true,true,12)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP1RN : Outcome (some (true,true,15),some (true,true,13)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 19 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,true,15),some (true,true,13)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP1RQ : Outcome (some (true,true,15),some (true,true,16)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 1 0
    (fun w => (one 1 w)) (cert (some (true,true,15),some (true,true,16)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ0LA : Outcome (some (true,true,16),some (false,false,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 7 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,true,16),some (false,false,0)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ0LD : Outcome (some (true,true,16),some (false,false,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 6 0
    (fun w => w) (cert (some (true,true,16),some (false,false,3)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ0LH : Outcome (some (true,true,16),some (false,false,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 9 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,true,16),some (false,false,7)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ0LI : Outcome (some (true,true,16),some (false,false,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 17 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,true,16),some (false,false,8)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ0LJ : Outcome (some (true,true,16),some (false,false,9)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 w)) (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 2 0
    (fun w => w) (cert (some (true,true,16),some (false,false,9)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ0LP : Outcome (some (true,true,16),some (false,false,15)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 6 0
    (fun w => w) (cert (some (true,true,16),some (false,false,15)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ0RA : Outcome (some (true,true,16),some (false,true,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 6 0
    (fun w => (one 1 (zero 2 (one 2 (zero 1 w))))) (cert (some (true,true,16),some (false,true,0)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ0RD : Outcome (some (true,true,16),some (false,true,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 4 0
    (fun w => (one 1 (zero 3 w))) (cert (some (true,true,16),some (false,true,3)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ0RH : Outcome (some (true,true,16),some (false,true,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 13 0
    (fun w => (one 5 (zero 2 w))) (cert (some (true,true,16),some (false,true,7)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ0RI : Outcome (some (true,true,16),some (false,true,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 7 0
    (fun w => (one 1 (zero 2 (one 2 (zero 2 w))))) (cert (some (true,true,16),some (false,true,8)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ0RJ : Outcome (some (true,true,16),some (false,true,9)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 w)) (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 2 0
    (fun w => (zero 1 (one 1 w))) (cert (some (true,true,16),some (false,true,9)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ0RK : Outcome (some (true,true,16),some (false,true,10)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 5 0
    (fun w => (one 1 (zero 2 (one 1 (zero 1 w))))) (cert (some (true,true,16),some (false,true,10)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ0RL : Outcome (some (true,true,16),some (false,true,11)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 18 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,true,16),some (false,true,11)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ0RO : Outcome (some (true,true,16),some (false,true,14)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 3 0
    (fun w => (zero 1 (one 1 (zero 1 w)))) (cert (some (true,true,16),some (false,true,14)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ0RP : Outcome (some (true,true,16),some (false,true,15)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 5 0
    (fun w => (zero 1 (one 1 (zero 1 w)))) (cert (some (true,true,16),some (false,true,15)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ0RQ : Outcome (some (true,true,16),some (false,true,16)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 1 0
    (fun w => (zero 1 w)) (cert (some (true,true,16),some (false,true,16)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ1LA : Outcome (some (true,true,16),some (true,false,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 8 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,true,16),some (true,false,0)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ1LH : Outcome (some (true,true,16),some (true,false,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 10 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,true,16),some (true,false,7)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ1LI : Outcome (some (true,true,16),some (true,false,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 20 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,true,16),some (true,false,8)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ1RA : Outcome (some (true,true,16),some (true,true,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 6 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,true,16),some (true,true,0)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ1RD : Outcome (some (true,true,16),some (true,true,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 4 0
    (fun w => (zero 1 (one 2 (zero 1 w)))) (cert (some (true,true,16),some (true,true,3)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ1RE : Outcome (some (true,true,16),some (true,true,4)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 11 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,true,16),some (true,true,4)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ1RF : Outcome (some (true,true,16),some (true,true,5)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 15 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,true,16),some (true,true,5)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ1RG : Outcome (some (true,true,16),some (true,true,6)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 32 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,true,16),some (true,true,6)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ1RH : Outcome (some (true,true,16),some (true,true,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 25 0
    (fun w => (one 5 (zero 2 w))) (cert (some (true,true,16),some (true,true,7)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ1RI : Outcome (some (true,true,16),some (true,true,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 7 0
    (fun w => (one 1 (zero 2 (one 2 (zero 1 (one 1 w)))))) (cert (some (true,true,16),some (true,true,8)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ1RJ : Outcome (some (true,true,16),some (true,true,9)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 2 0
    (fun w => (one 2 w)) (cert (some (true,true,16),some (true,true,9)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ1RK : Outcome (some (true,true,16),some (true,true,10)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 5 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,true,16),some (true,true,10)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ1RL : Outcome (some (true,true,16),some (true,true,11)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 28 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,true,16),some (true,true,11)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RQ1RM : Outcome (some (true,true,16),some (true,true,12)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 11 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,true,16),some (true,true,12)) 1 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)
end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.case1RQ1RM
