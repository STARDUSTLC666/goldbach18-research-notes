import DualLoop
import DualCells
-- Generated certificates. All transitions are checked by the kernel.
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 12000000
namespace TM17.Dual.Reset

theorem case0LAX (q : Slot) : Outcome (some (false,false,0),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 2 (zero 1 w)))) (one 6 (zero 1 (one 8 (zero 6 [])))) 38 5 0
    (fun w => (one 2 (zero 1 w))) (cert (some (false,false,0),q) 5 f0 (window 9 (zero 2 (one 2 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))))) false 38) rfl) (by decide) (fun _ => rfl)

theorem case0LDX (q : Slot) : Outcome (some (false,false,3),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 3 w)) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 3 0
    (fun w => (zero 1 w)) (cert (some (false,false,3),q) 3 f0 (window 9 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0LIX (q : Slot) : Outcome (some (false,false,8),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 2 (zero 1 w)))) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 37 6 0
    (fun w => (zero 1 (one 2 (zero 1 w)))) (cert (some (false,false,8),q) 6 f0 (window 9 (zero 2 (one 2 (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))))) false 37) rfl) (by decide) (fun _ => rfl)

theorem case0LJ0LB : Outcome (some (false,false,9),some (false,false,1)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 6 (zero 1 (one 8 (zero 1 w)))))) (zero 5 []) 41 58 0
    (fun w => w) (cert (some (false,false,9),some (false,false,1)) 0 f0 (window 9 (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) false 41) rfl) (by decide) (fun _ => rfl)

theorem case0LJ0LJ : Outcome (some (false,false,9),some (false,false,9)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 w)) (one 5 (zero 1 (one 8 (zero 6 [])))) 43 2 0
    (fun w => w) (cert (some (false,false,9),some (false,false,9)) 4 f0 (window 16 (one 6 (zero 1 (one 8 (zero 6 [])))) false 43) rfl) (by decide) (fun _ => rfl)

theorem case0LJ0RA : Outcome (some (false,false,9),some (false,true,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 1 (one 1 w))) (one 5 (zero 1 (one 8 (zero 6 [])))) 42 9 1
    (fun w => (one 1 (zero 1 (one 1 w)))) (cert (some (false,false,9),some (false,true,0)) 1 f0 (window 9 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) false 42) rfl) (by decide) (fun _ => rfl)

theorem case0LJ0RD : Outcome (some (false,false,9),some (false,true,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 6 (zero 1 (one 8 (zero 1 w)))))) (zero 5 []) 41 8 1
    (fun w => w) (cert (some (false,false,9),some (false,true,3)) 0 f0 (window 9 (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) false 41) rfl) (by decide) (fun _ => rfl)

theorem case0LJ0RI : Outcome (some (false,false,9),some (false,true,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 1 (one 1 w))) (one 5 (zero 1 (one 8 (zero 6 [])))) 42 10 1
    (fun w => (one 1 (zero 2 (one 1 w)))) (cert (some (false,false,9),some (false,true,8)) 1 f0 (window 9 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) false 42) rfl) (by decide) (fun _ => rfl)

theorem case0LJ0RJ : Outcome (some (false,false,9),some (false,true,9)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 1 (one 1 w))) (one 5 (zero 1 (one 8 (zero 6 [])))) 42 4 0
    (fun w => w) (cert (some (false,false,9),some (false,true,9)) 1 f0 (window 9 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) false 42) rfl) (by decide) (fun _ => rfl)

theorem case0LJ0RK : Outcome (some (false,false,9),some (false,true,10)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 1 (one 1 w))) (one 5 (zero 1 (one 8 (zero 6 [])))) 42 8 1
    (fun w => (zero 1 (one 1 w))) (cert (some (false,false,9),some (false,true,10)) 1 f0 (window 9 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) false 42) rfl) (by decide) (fun _ => rfl)

theorem case0LJ0RO : Outcome (some (false,false,9),some (false,true,14)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 6 (zero 1 (one 8 (zero 1 w)))))) (zero 5 []) 41 6 0
    (fun w => w) (cert (some (false,false,9),some (false,true,14)) 0 f0 (window 9 (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) false 41) rfl) (by decide) (fun _ => rfl)

theorem case0LJ0RP : Outcome (some (false,false,9),some (false,true,15)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 6 (zero 1 (one 8 (zero 1 w)))))) (zero 5 []) 41 8 0
    (fun w => w) (cert (some (false,false,9),some (false,true,15)) 0 f0 (window 9 (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) false 41) rfl) (by decide) (fun _ => rfl)

theorem case0LJ0RQ : Outcome (some (false,false,9),some (false,true,16)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 6 (zero 1 (one 8 (zero 6 [])))) 43 1 0
    (fun w => (zero 1 w)) (cert (some (false,false,9),some (false,true,16)) 4 f0 (window 16 (one 6 (zero 1 (one 8 (zero 6 [])))) false 43) rfl) (by decide) (fun _ => rfl)

theorem case0LJ1RI : Outcome (some (false,false,9),some (true,true,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 1 (one 1 w))) (one 5 (zero 1 (one 8 (zero 6 [])))) 42 10 1
    (fun w => (one 1 (zero 1 (one 2 w)))) (cert (some (false,false,9),some (true,true,8)) 1 f0 (window 9 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) false 42) rfl) (by decide) (fun _ => rfl)

theorem case0LJ1RJ : Outcome (some (false,false,9),some (true,true,9)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (one 1 w)) (one 5 (zero 1 (one 8 (zero 6 [])))) 43 3 0
    (fun w => (one 1 w)) (cert (some (false,false,9),some (true,true,9)) 2 f0 (window 9 (one 6 (zero 1 (one 8 (zero 6 [])))) false 43) rfl) (by decide) (fun _ => rfl)

theorem case0LJ1RO : Outcome (some (false,false,9),some (true,true,14)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 1 (one 1 w))) (one 5 (zero 1 (one 8 (zero 6 [])))) 42 5 0
    (fun w => (one 1 w)) (cert (some (false,false,9),some (true,true,14)) 1 f0 (window 9 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) false 42) rfl) (by decide) (fun _ => rfl)

theorem case0LJ1RQ : Outcome (some (false,false,9),some (true,true,16)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 6 (zero 1 (one 8 (zero 6 [])))) 43 1 0
    (fun w => (one 1 w)) (cert (some (false,false,9),some (true,true,16)) 4 f0 (window 16 (one 6 (zero 1 (one 8 (zero 6 [])))) false 43) rfl) (by decide) (fun _ => rfl)

theorem case0LKX (q : Slot) : Outcome (some (false,false,10),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 1 (zero 1 w)))) (one 6 (zero 1 (one 8 (zero 6 [])))) 39 4 0
    (fun w => (one 1 (zero 1 w))) (cert (some (false,false,10),q) 4 f0 (window 9 (zero 2 (one 1 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))))) false 39) rfl) (by decide) (fun _ => rfl)

theorem case0LOX (q : Slot) : Outcome (some (false,false,14),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 6 (zero 1 (one 8 (zero 1 w)))))) (zero 5 []) 41 2 0
    (fun w => w) (cert (some (false,false,14),q) 0 f0 (window 9 (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) false 41) rfl) (by decide) (fun _ => rfl)

theorem case0LPX (q : Slot) : Outcome (some (false,false,15),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 6 (zero 1 (one 8 (zero 1 w)))))) (zero 5 []) 41 4 0
    (fun w => w) (cert (some (false,false,15),q) 0 f0 (window 9 (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) false 41) rfl) (by decide) (fun _ => rfl)

theorem case0LQ0LD : Outcome (some (false,false,16),some (false,false,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 6 (zero 1 (one 8 (zero 1 w)))))) (zero 5 []) 41 4 0
    (fun w => w) (cert (some (false,false,16),some (false,false,3)) 0 f0 (window 9 (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) false 41) rfl) (by decide) (fun _ => rfl)

theorem case0LQ0LI : Outcome (some (false,false,16),some (false,false,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 1 w)) (one 6 (zero 1 (one 8 (zero 6 [])))) 42 7 1
    (fun w => (one 2 (zero 1 w))) (cert (some (false,false,16),some (false,false,8)) 1 f0 (window 16 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) false 42) rfl) (by decide) (fun _ => rfl)

theorem case0LQ0RA : Outcome (some (false,false,16),some (false,true,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 42 6 1
    (fun w => (zero 1 (one 2 (zero 1 w)))) (cert (some (false,false,16),some (false,true,0)) 1 f0 (window 16 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) false 42) rfl) (by decide) (fun _ => rfl)

theorem case0LQ0RD : Outcome (some (false,false,16),some (false,true,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 42 4 1
    (fun w => (zero 2 w)) (cert (some (false,false,16),some (false,true,3)) 1 f0 (window 16 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) false 42) rfl) (by decide) (fun _ => rfl)

theorem case0LQ0RI : Outcome (some (false,false,16),some (false,true,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 42 7 1
    (fun w => (zero 1 (one 2 (zero 2 w)))) (cert (some (false,false,16),some (false,true,8)) 1 f0 (window 16 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) false 42) rfl) (by decide) (fun _ => rfl)

theorem case0LQ0RJ : Outcome (some (false,false,16),some (false,true,9)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 6 (zero 1 (one 8 (zero 1 w)))))) (zero 5 []) 41 2 0
    (fun w => w) (cert (some (false,false,16),some (false,true,9)) 0 f0 (window 9 (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) false 41) rfl) (by decide) (fun _ => rfl)

theorem case0LQ0RK : Outcome (some (false,false,16),some (false,true,10)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 42 5 1
    (fun w => (zero 1 (one 1 (zero 1 w)))) (cert (some (false,false,16),some (false,true,10)) 1 f0 (window 16 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) false 42) rfl) (by decide) (fun _ => rfl)

theorem case0LQ0RO : Outcome (some (false,false,16),some (false,true,14)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 1 w)) (one 6 (zero 1 (one 8 (zero 6 [])))) 42 3 1
    (fun w => (zero 1 w)) (cert (some (false,false,16),some (false,true,14)) 1 f0 (window 16 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) false 42) rfl) (by decide) (fun _ => rfl)

theorem case0LQ0RP : Outcome (some (false,false,16),some (false,true,15)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 1 w)) (one 6 (zero 1 (one 8 (zero 6 [])))) 42 5 1
    (fun w => (zero 1 w)) (cert (some (false,false,16),some (false,true,15)) 1 f0 (window 16 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) false 42) rfl) (by decide) (fun _ => rfl)

theorem case0LQ0RQ : Outcome (some (false,false,16),some (false,true,16)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 42 1 0
    (fun w => (zero 1 w)) (cert (some (false,false,16),some (false,true,16)) 1 f0 (window 16 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) false 42) rfl) (by decide) (fun _ => rfl)

theorem case0LQ1LI : Outcome (some (false,false,16),some (true,false,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 1 (one 3 (zero 1 w)))) (one 6 (zero 1 (one 8 (zero 6 [])))) 38 8 1
    (fun w => (one 3 (zero 1 w))) (cert (some (false,false,16),some (true,false,8)) 9 f0 (window 16 (zero 1 (one 3 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))))) false 38) rfl) (by decide) (fun _ => rfl)

theorem case0LQ1RA : Outcome (some (false,false,16),some (true,true,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 1 (one 3 (zero 1 w)))) (one 6 (zero 1 (one 8 (zero 6 [])))) 38 6 1
    (fun w => (one 3 (zero 1 w))) (cert (some (false,false,16),some (true,true,0)) 7 f0 (window 16 (zero 1 (one 3 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))))) false 38) rfl) (by decide) (fun _ => rfl)

theorem case0LQ1RD : Outcome (some (false,false,16),some (true,true,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 1 w)) (one 6 (zero 1 (one 8 (zero 6 [])))) 42 4 1
    (fun w => (one 1 (zero 1 w))) (cert (some (false,false,16),some (true,true,3)) 1 f0 (window 16 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) false 42) rfl) (by decide) (fun _ => rfl)

theorem case0LQ1RH : Outcome (some (false,false,16),some (true,true,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 1 (one 4 (zero 1 w)))) (one 6 (zero 1 (one 8 (zero 6 [])))) 37 11 1
    (fun w => (one 4 (zero 1 w))) (cert (some (false,false,16),some (true,true,7)) 12 f0 (window 16 (zero 1 (one 4 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))))) false 37) rfl) (by decide) (fun _ => rfl)

theorem case0LQ1RI : Outcome (some (false,false,16),some (true,true,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 42 7 1
    (fun w => (zero 1 (one 2 (zero 1 (one 1 w))))) (cert (some (false,false,16),some (true,true,8)) 1 f0 (window 16 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) false 42) rfl) (by decide) (fun _ => rfl)

theorem case0LQ1RK : Outcome (some (false,false,16),some (true,true,10)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 1 w)) (one 6 (zero 1 (one 8 (zero 6 [])))) 42 5 1
    (fun w => (one 2 (zero 1 w))) (cert (some (false,false,16),some (true,true,10)) 1 f0 (window 16 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) false 42) rfl) (by decide) (fun _ => rfl)

theorem case0LQ1RL : Outcome (some (false,false,16),some (true,true,11)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 1 (one 3 (zero 1 w)))) (one 6 (zero 1 (one 8 (zero 6 [])))) 38 16 1
    (fun w => (one 3 (zero 1 w))) (cert (some (false,false,16),some (true,true,11)) 17 f0 (window 16 (zero 1 (one 3 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))))) false 38) rfl) (by decide) (fun _ => rfl)

theorem case0LQ1RO : Outcome (some (false,false,16),some (true,true,14)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 42 3 1
    (fun w => (one 1 w)) (cert (some (false,false,16),some (true,true,14)) 1 f0 (window 16 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) false 42) rfl) (by decide) (fun _ => rfl)

theorem case0LQ1RQ : Outcome (some (false,false,16),some (true,true,16)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 42 1 0
    (fun w => (one 1 w)) (cert (some (false,false,16),some (true,true,16)) 1 f0 (window 16 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) false 42) rfl) (by decide) (fun _ => rfl)

theorem case0RAX (q : Slot) : Outcome (some (false,true,0),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 2 (zero 1 w)))) (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) 36 5 0
    (fun w => (zero 2 (one 2 (zero 1 w)))) (cert (some (false,true,0),q) 5 f0 (window 9 (zero 2 (one 2 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))))) false 36) rfl) (by decide) (fun _ => rfl)

theorem case0RDX (q : Slot) : Outcome (some (false,true,3),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 3 w)) (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) 38 3 0
    (fun w => (zero 3 w)) (cert (some (false,true,3),q) 3 f0 (window 9 (zero 5 (one 6 (zero 1 (one 8 (zero 6 []))))) false 38) rfl) (by decide) (fun _ => rfl)

theorem case0RIX (q : Slot) : Outcome (some (false,true,8),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 2 (zero 1 w)))) (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) 35 6 0
    (fun w => (zero 3 (one 2 (zero 1 w)))) (cert (some (false,true,8),q) 6 f0 (window 9 (zero 2 (one 2 (zero 4 (one 6 (zero 1 (one 8 (zero 6 []))))))) false 35) rfl) (by decide) (fun _ => rfl)

theorem case0RJX (q : Slot) : Outcome (some (false,true,9),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 3 w)) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 1 0
    (fun w => (zero 1 w)) (cert (some (false,true,9),q) 1 f0 (window 9 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RKX (q : Slot) : Outcome (some (false,true,10),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 1 (zero 1 w)))) (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) 37 4 0
    (fun w => (zero 2 (one 1 (zero 1 w)))) (cert (some (false,true,10),q) 4 f0 (window 9 (zero 2 (one 1 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))))) false 37) rfl) (by decide) (fun _ => rfl)

theorem case0ROX (q : Slot) : Outcome (some (false,true,14),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 3 w)) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 39 2 0
    (fun w => (zero 2 w)) (cert (some (false,true,14),q) 2 f0 (window 9 (zero 4 (one 6 (zero 1 (one 8 (zero 6 []))))) false 39) rfl) (by decide) (fun _ => rfl)

theorem case0RPX (q : Slot) : Outcome (some (false,true,15),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 3 w)) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 39 4 0
    (fun w => (zero 2 w)) (cert (some (false,true,15),q) 4 f0 (window 9 (zero 4 (one 6 (zero 1 (one 8 (zero 6 []))))) false 39) rfl) (by decide) (fun _ => rfl)

theorem case0RQ0LA : Outcome (some (false,true,16),some (false,false,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 2 w)) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 6 0
    (fun w => (zero 1 (one 2 (zero 1 w)))) (cert (some (false,true,16),some (false,false,0)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ0LD : Outcome (some (false,true,16),some (false,false,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 2 w)) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 4 0
    (fun w => (zero 2 w)) (cert (some (false,true,16),some (false,false,3)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ0LI : Outcome (some (false,true,16),some (false,false,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 1 w)) (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 7 0
    (fun w => (zero 2 (one 2 (zero 1 w)))) (cert (some (false,true,16),some (false,false,8)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ0LJ : Outcome (some (false,true,16),some (false,false,9)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 6 (zero 1 (one 8 (zero 1 w)))))) (zero 5 []) 41 2 1
    (fun w => w) (cert (some (false,true,16),some (false,false,9)) 0 f0 (window 9 (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) false 41) rfl) (by decide) (fun _ => rfl)

theorem case0RQ0LK : Outcome (some (false,true,16),some (false,false,10)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 2 w)) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 5 0
    (fun w => (zero 1 (one 1 (zero 1 w)))) (cert (some (false,true,16),some (false,false,10)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ0LO : Outcome (some (false,true,16),some (false,false,14)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 3 w)) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 3 0
    (fun w => (zero 1 w)) (cert (some (false,true,16),some (false,false,14)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ0LP : Outcome (some (false,true,16),some (false,false,15)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (zero 3 w)) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 5 0
    (fun w => (zero 1 w)) (cert (some (false,true,16),some (false,false,15)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ0RA : Outcome (some (false,true,16),some (false,true,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 6 0
    (fun w => (zero 3 (one 2 (zero 1 w)))) (cert (some (false,true,16),some (false,true,0)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case0RQ0RD : Outcome (some (false,true,16),some (false,true,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 4 0
    (fun w => (zero 4 w)) (cert (some (false,true,16),some (false,true,3)) 1 f0 (window 16 (zero 3 (one 6 (zero 1 (one 8 (zero 6 []))))) false 40) rfl) (by decide) (fun _ => rfl)
end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.case0RQ0RD
