import DualLoop
import DualCells
-- Generated certificates. All transitions are checked by the kernel.
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 12000000
namespace TM17.Dual.Reset

theorem case0RQ0RI : Outcome (some (false,true,16),some (false,true,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 7 0
    (fun w => (zero 3 (one 2 (zero 2 w)))) (cert (some (false,true,16),some (false,true,8)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ0RJ : Outcome (some (false,true,16),some (false,true,9)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 2 w)) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 2 0
    (fun w => (zero 2 w)) (cert (some (false,true,16),some (false,true,9)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ0RK : Outcome (some (false,true,16),some (false,true,10)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 5 0
    (fun w => (zero 3 (one 1 (zero 1 w)))) (cert (some (false,true,16),some (false,true,10)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ0RO : Outcome (some (false,true,16),some (false,true,14)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 1 w)) (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 3 0
    (fun w => (zero 3 w)) (cert (some (false,true,16),some (false,true,14)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ0RP : Outcome (some (false,true,16),some (false,true,15)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 1 w)) (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 5 0
    (fun w => (zero 3 w)) (cert (some (false,true,16),some (false,true,15)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ0RQ : Outcome (some (false,true,16),some (false,true,16)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 1 0
    (fun w => (zero 1 w)) (cert (some (false,true,16),some (false,true,16)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ1LA : Outcome (some (false,true,16),some (true,false,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 3 w)) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 15 0
    (fun w => (one 3 (zero 2 w))) (cert (some (false,true,16),some (true,false,0)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ1LI : Outcome (some (false,true,16),some (true,false,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 2 w)) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 8 0
    (fun w => (zero 1 (one 3 (zero 2 w)))) (cert (some (false,true,16),some (true,false,8)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ1RA : Outcome (some (false,true,16),some (true,true,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 2 w)) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 6 0
    (fun w => (zero 1 (one 3 (zero 2 w)))) (cert (some (false,true,16),some (true,true,0)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ1RD : Outcome (some (false,true,16),some (true,true,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 1 w)) (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 4 0
    (fun w => (zero 2 (one 1 (zero 1 w)))) (cert (some (false,true,16),some (true,true,3)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ1RH : Outcome (some (false,true,16),some (true,true,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 2 w)) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 11 0
    (fun w => (zero 1 (one 4 (zero 2 w)))) (cert (some (false,true,16),some (true,true,7)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ1RI : Outcome (some (false,true,16),some (true,true,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 7 0
    (fun w => (zero 3 (one 2 (zero 1 (one 1 w))))) (cert (some (false,true,16),some (true,true,8)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ1RJ : Outcome (some (false,true,16),some (true,true,9)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 2 0
    (fun w => (zero 1 (one 1 w))) (cert (some (false,true,16),some (true,true,9)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ1RK : Outcome (some (false,true,16),some (true,true,10)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 1 w)) (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 5 0
    (fun w => (zero 2 (one 2 (zero 1 w)))) (cert (some (false,true,16),some (true,true,10)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ1RL : Outcome (some (false,true,16),some (true,true,11)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 2 w)) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 16 0
    (fun w => (zero 1 (one 3 (zero 2 w)))) (cert (some (false,true,16),some (true,true,11)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ1RO : Outcome (some (false,true,16),some (true,true,14)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 3 0
    (fun w => (zero 2 (one 1 w))) (cert (some (false,true,16),some (true,true,14)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ1RQ : Outcome (some (false,true,16),some (true,true,16)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 1 0
    (fun w => (one 1 w)) (cert (some (false,true,16),some (true,true,16)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LAX (q : Slot) : Outcome (some (true,false,0),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 3 (zero 1 (one 3 (zero 1 w)))))) (one 6 (zero 1 (one 8 (zero 6 [])))) 33 14 0
    (fun w => (one 3 (zero 1 w))) (cert (some (true,false,0),q) 28 f0 (window 9 (zero 2 (one 3 (zero 1 (one 3 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))))))) false 33) rfl) (by decide) (fun _ => rfl)

theorem case1LIX (q : Slot) : Outcome (some (true,false,8),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 3 (zero 2 w)))) (one 6 (zero 1 (one 8 (zero 6 [])))) 36 7 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,8),q) 7 f0 (window 9 (zero 2 (one 3 (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))))) false 36) rfl) (by decide) (fun _ => rfl)

theorem case1LO0LA : Outcome (some (true,false,14),some (false,false,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 9 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,14),some (false,false,0)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO0LD : Outcome (some (true,false,14),some (false,false,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 6 0
    (fun w => w) (cert (some (true,false,14),some (false,false,3)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO0LH : Outcome (some (true,false,14),some (false,false,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 11 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,14),some (false,false,7)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO0LI : Outcome (some (true,false,14),some (false,false,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 19 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,14),some (false,false,8)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO0LJ : Outcome (some (true,false,14),some (false,false,9)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 w)) (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 2 0
    (fun w => w) (cert (some (true,false,14),some (false,false,9)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO0LP : Outcome (some (true,false,14),some (false,false,15)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 6 0
    (fun w => w) (cert (some (true,false,14),some (false,false,15)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO0RA : Outcome (some (true,false,14),some (false,true,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 8 0
    (fun w => (one 1 (zero 2 (one 2 (zero 1 w))))) (cert (some (true,false,14),some (false,true,0)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO0RD : Outcome (some (true,false,14),some (false,true,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 6 0
    (fun w => (one 1 (zero 3 w))) (cert (some (true,false,14),some (false,true,3)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO0RH : Outcome (some (true,false,14),some (false,true,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 15 0
    (fun w => (one 5 (zero 2 w))) (cert (some (true,false,14),some (false,true,7)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO0RI : Outcome (some (true,false,14),some (false,true,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 9 0
    (fun w => (one 1 (zero 2 (one 2 (zero 2 w))))) (cert (some (true,false,14),some (false,true,8)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO0RJ : Outcome (some (true,false,14),some (false,true,9)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 w)) (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 4 0
    (fun w => (zero 1 (one 1 w))) (cert (some (true,false,14),some (false,true,9)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO0RK : Outcome (some (true,false,14),some (false,true,10)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 7 0
    (fun w => (one 1 (zero 2 (one 1 (zero 1 w))))) (cert (some (true,false,14),some (false,true,10)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO0RL : Outcome (some (true,false,14),some (false,true,11)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 20 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,false,14),some (false,true,11)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO0RO : Outcome (some (true,false,14),some (false,true,14)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 5 0
    (fun w => (zero 1 (one 1 (zero 1 w)))) (cert (some (true,false,14),some (false,true,14)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO0RP : Outcome (some (true,false,14),some (false,true,15)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 7 0
    (fun w => (zero 1 (one 1 (zero 1 w)))) (cert (some (true,false,14),some (false,true,15)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO0RQ : Outcome (some (true,false,14),some (false,true,16)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 1 0
    (fun w => (zero 1 w)) (cert (some (true,false,14),some (false,true,16)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO1LA : Outcome (some (true,false,14),some (true,false,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 10 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,false,14),some (true,false,0)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO1LH : Outcome (some (true,false,14),some (true,false,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 12 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,false,14),some (true,false,7)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO1LI : Outcome (some (true,false,14),some (true,false,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 22 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,false,14),some (true,false,8)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO1RA : Outcome (some (true,false,14),some (true,true,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 8 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,false,14),some (true,true,0)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO1RD : Outcome (some (true,false,14),some (true,true,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 6 0
    (fun w => (zero 1 (one 2 (zero 1 w)))) (cert (some (true,false,14),some (true,true,3)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO1RE : Outcome (some (true,false,14),some (true,true,4)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 13 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,14),some (true,true,4)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO1RF : Outcome (some (true,false,14),some (true,true,5)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 17 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,14),some (true,true,5)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO1RG : Outcome (some (true,false,14),some (true,true,6)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 34 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,false,14),some (true,true,6)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO1RH : Outcome (some (true,false,14),some (true,true,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 27 0
    (fun w => (one 5 (zero 2 w))) (cert (some (true,false,14),some (true,true,7)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO1RI : Outcome (some (true,false,14),some (true,true,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 9 0
    (fun w => (one 1 (zero 2 (one 2 (zero 1 (one 1 w)))))) (cert (some (true,false,14),some (true,true,8)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO1RK : Outcome (some (true,false,14),some (true,true,10)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 7 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,14),some (true,true,10)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO1RL : Outcome (some (true,false,14),some (true,true,11)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 30 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,false,14),some (true,true,11)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO1RM : Outcome (some (true,false,14),some (true,true,12)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 13 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,14),some (true,true,12)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO1RN : Outcome (some (true,false,14),some (true,true,13)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 15 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,14),some (true,true,13)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO1RO : Outcome (some (true,false,14),some (true,true,14)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 5 0
    (fun w => (one 1 (zero 1 (one 1 w)))) (cert (some (true,false,14),some (true,true,14)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LO1RQ : Outcome (some (true,false,14),some (true,true,16)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 1 0
    (fun w => (one 1 w)) (cert (some (true,false,14),some (true,true,16)) 3 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP0LA : Outcome (some (true,false,15),some (false,false,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 11 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,15),some (false,false,0)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP0LD : Outcome (some (true,false,15),some (false,false,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 6 0
    (fun w => w) (cert (some (true,false,15),some (false,false,3)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP0LH : Outcome (some (true,false,15),some (false,false,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 13 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,15),some (false,false,7)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP0LI : Outcome (some (true,false,15),some (false,false,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 21 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,15),some (false,false,8)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)
end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.case1LP0LI
