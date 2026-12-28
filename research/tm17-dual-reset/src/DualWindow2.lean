import DualLoop
import DualCells
-- Generated certificates. All transitions are checked by the kernel.
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 12000000
namespace TM17.Dual.Reset

theorem case1LP0LJ : Outcome (some (true,false,15),some (false,false,9)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 w)) (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 2 0
    (fun w => w) (cert (some (true,false,15),some (false,false,9)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP0LP : Outcome (some (true,false,15),some (false,false,15)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 6 0
    (fun w => w) (cert (some (true,false,15),some (false,false,15)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP0RA : Outcome (some (true,false,15),some (false,true,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 10 0
    (fun w => (one 1 (zero 2 (one 2 (zero 1 w))))) (cert (some (true,false,15),some (false,true,0)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP0RD : Outcome (some (true,false,15),some (false,true,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 8 0
    (fun w => (one 1 (zero 3 w))) (cert (some (true,false,15),some (false,true,3)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP0RH : Outcome (some (true,false,15),some (false,true,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 17 0
    (fun w => (one 5 (zero 2 w))) (cert (some (true,false,15),some (false,true,7)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP0RI : Outcome (some (true,false,15),some (false,true,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 11 0
    (fun w => (one 1 (zero 2 (one 2 (zero 2 w))))) (cert (some (true,false,15),some (false,true,8)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP0RK : Outcome (some (true,false,15),some (false,true,10)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 9 0
    (fun w => (one 1 (zero 2 (one 1 (zero 1 w))))) (cert (some (true,false,15),some (false,true,10)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP0RL : Outcome (some (true,false,15),some (false,true,11)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 22 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,false,15),some (false,true,11)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP0RO : Outcome (some (true,false,15),some (false,true,14)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 7 0
    (fun w => (zero 1 (one 1 (zero 1 w)))) (cert (some (true,false,15),some (false,true,14)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP0RP : Outcome (some (true,false,15),some (false,true,15)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 9 0
    (fun w => (zero 1 (one 1 (zero 1 w)))) (cert (some (true,false,15),some (false,true,15)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP0RQ : Outcome (some (true,false,15),some (false,true,16)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 1 0
    (fun w => (zero 1 w)) (cert (some (true,false,15),some (false,true,16)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP1LA : Outcome (some (true,false,15),some (true,false,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 12 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,false,15),some (true,false,0)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP1LH : Outcome (some (true,false,15),some (true,false,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 14 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,false,15),some (true,false,7)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP1LI : Outcome (some (true,false,15),some (true,false,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 24 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,false,15),some (true,false,8)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP1RA : Outcome (some (true,false,15),some (true,true,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 10 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,false,15),some (true,true,0)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP1RD : Outcome (some (true,false,15),some (true,true,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 8 0
    (fun w => (zero 1 (one 2 (zero 1 w)))) (cert (some (true,false,15),some (true,true,3)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP1RE : Outcome (some (true,false,15),some (true,true,4)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 15 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,15),some (true,true,4)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP1RF : Outcome (some (true,false,15),some (true,true,5)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 19 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,15),some (true,true,5)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP1RG : Outcome (some (true,false,15),some (true,true,6)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 36 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,false,15),some (true,true,6)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP1RH : Outcome (some (true,false,15),some (true,true,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 29 0
    (fun w => (one 5 (zero 2 w))) (cert (some (true,false,15),some (true,true,7)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP1RI : Outcome (some (true,false,15),some (true,true,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 11 0
    (fun w => (one 1 (zero 2 (one 2 (zero 1 (one 1 w)))))) (cert (some (true,false,15),some (true,true,8)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP1RK : Outcome (some (true,false,15),some (true,true,10)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 9 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,15),some (true,true,10)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP1RL : Outcome (some (true,false,15),some (true,true,11)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 32 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,false,15),some (true,true,11)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP1RM : Outcome (some (true,false,15),some (true,true,12)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 15 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,15),some (true,true,12)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP1RN : Outcome (some (true,false,15),some (true,true,13)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 17 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,15),some (true,true,13)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LP1RQ : Outcome (some (true,false,15),some (true,true,16)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => w) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 40 1 0
    (fun w => (one 1 w)) (cert (some (true,false,15),some (true,true,16)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LQ0LD : Outcome (some (true,false,16),some (false,false,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 6 0
    (fun w => w) (cert (some (true,false,16),some (false,false,3)) 5 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1LQ0LI : Outcome (some (true,false,16),some (false,false,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 true (fun w => (zero 1 (one 3 (zero 1 w)))) (one 6 (zero 1 (one 8 (zero 6 [])))) 37 16 0
    (fun w => (one 3 (zero 1 w))) (cert (some (true,false,16),some (false,false,8)) 17 f0 (window 16 (zero 1 (one 3 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))))) true 37) rfl) (by decide) (fun _ => rfl)

theorem case1LQ0RA : Outcome (some (true,false,16),some (false,true,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 true (fun w => (zero 1 w)) (one 6 (zero 1 (one 8 (zero 6 [])))) 41 7 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,16),some (false,true,0)) 1 f0 (window 16 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) true 41) rfl) (by decide) (fun _ => rfl)

theorem case1LQ0RD : Outcome (some (true,false,16),some (false,true,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 true (fun w => (zero 1 w)) (one 6 (zero 1 (one 8 (zero 6 [])))) 41 10 0
    (fun w => (zero 1 (one 1 (zero 2 w)))) (cert (some (true,false,16),some (false,true,3)) 1 f0 (window 16 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) true 41) rfl) (by decide) (fun _ => rfl)

theorem case1LQ0RH : Outcome (some (true,false,16),some (false,true,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 true (fun w => (zero 1 w)) (one 6 (zero 1 (one 8 (zero 6 [])))) 41 9 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,16),some (false,true,7)) 1 f0 (window 16 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) true 41) rfl) (by decide) (fun _ => rfl)

theorem case1LQ0RI : Outcome (some (true,false,16),some (false,true,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 true (fun w => (zero 1 w)) (one 6 (zero 1 (one 8 (zero 6 [])))) 41 17 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,false,16),some (false,true,8)) 1 f0 (window 16 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) true 41) rfl) (by decide) (fun _ => rfl)

theorem case1LQ0RJ : Outcome (some (true,false,16),some (false,true,9)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 true (fun w => w) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 41 4 0
    (fun w => (one 1 (zero 1 w))) (cert (some (true,false,16),some (false,true,9)) 1 f0 (window 16 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) true 41) rfl) (by decide) (fun _ => rfl)

theorem case1LQ0RP : Outcome (some (true,false,16),some (false,true,15)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 true (fun w => (zero 1 w)) (one 6 (zero 1 (one 8 (zero 6 [])))) 41 11 0
    (fun w => (one 1 (zero 2 w))) (cert (some (true,false,16),some (false,true,15)) 1 f0 (window 16 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) true 41) rfl) (by decide) (fun _ => rfl)

theorem case1LQ1LI : Outcome (some (true,false,16),some (true,false,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 true (fun w => (zero 1 (one 4 (zero 1 w)))) (one 6 (zero 1 (one 8 (zero 6 [])))) 36 9 0
    (fun w => (one 4 (zero 1 w))) (cert (some (true,false,16),some (true,false,8)) 10 f0 (window 16 (zero 1 (one 4 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))))) true 36) rfl) (by decide) (fun _ => rfl)

theorem case1LQ1RA : Outcome (some (true,false,16),some (true,true,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 true (fun w => (zero 1 (one 4 (zero 1 w)))) (one 6 (zero 1 (one 8 (zero 6 [])))) 36 7 0
    (fun w => (one 4 (zero 1 w))) (cert (some (true,false,16),some (true,true,0)) 8 f0 (window 16 (zero 1 (one 4 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))))) true 36) rfl) (by decide) (fun _ => rfl)

theorem case1LQ1RG : Outcome (some (true,false,16),some (true,true,6)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 true (fun w => (zero 1 (one 3 (zero 1 w)))) (one 6 (zero 1 (one 8 (zero 6 [])))) 37 10 0
    (fun w => (one 3 (zero 1 w))) (cert (some (true,false,16),some (true,true,6)) 11 f0 (window 16 (zero 1 (one 3 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))))) true 37) rfl) (by decide) (fun _ => rfl)

theorem case1LQ1RH : Outcome (some (true,false,16),some (true,true,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 true (fun w => (zero 1 (one 4 (zero 1 w)))) (one 6 (zero 1 (one 8 (zero 6 [])))) 36 21 0
    (fun w => (one 4 (zero 1 w))) (cert (some (true,false,16),some (true,true,7)) 22 f0 (window 16 (zero 1 (one 4 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))))) true 36) rfl) (by decide) (fun _ => rfl)

theorem case1LQ1RI : Outcome (some (true,false,16),some (true,true,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 true (fun w => (zero 1 (one 4 (zero 1 w)))) (one 6 (zero 1 (one 8 (zero 6 [])))) 36 29 0
    (fun w => (one 4 (zero 1 w))) (cert (some (true,false,16),some (true,true,8)) 30 f0 (window 16 (zero 1 (one 4 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))))) true 36) rfl) (by decide) (fun _ => rfl)

theorem case1LQ1RK : Outcome (some (true,false,16),some (true,true,10)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 true (fun w => (zero 1 (one 3 (zero 1 w)))) (one 6 (zero 1 (one 8 (zero 6 [])))) 37 14 0
    (fun w => (one 3 (zero 1 w))) (cert (some (true,false,16),some (true,true,10)) 15 f0 (window 16 (zero 1 (one 3 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))))) true 37) rfl) (by decide) (fun _ => rfl)

theorem case1LQ1RL : Outcome (some (true,false,16),some (true,true,11)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 true (fun w => (zero 1 (one 4 (zero 1 w)))) (one 6 (zero 1 (one 8 (zero 6 [])))) 36 19 0
    (fun w => (one 4 (zero 1 w))) (cert (some (true,false,16),some (true,true,11)) 20 f0 (window 16 (zero 1 (one 4 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))))) true 36) rfl) (by decide) (fun _ => rfl)

theorem case1LQ1RO : Outcome (some (true,false,16),some (true,true,14)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 true (fun w => (zero 1 (one 3 (zero 1 w)))) (one 6 (zero 1 (one 8 (zero 6 [])))) 37 12 0
    (fun w => (one 3 (zero 1 w))) (cert (some (true,false,16),some (true,true,14)) 13 f0 (window 16 (zero 1 (one 3 (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))))) true 37) rfl) (by decide) (fun _ => rfl)

theorem case1RAX (q : Slot) : Outcome (some (true,true,0),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 3 (zero 2 w)))) (one 6 (zero 1 (one 8 (zero 6 [])))) 36 5 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,true,0),q) 5 f0 (window 9 (zero 2 (one 3 (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))))) false 36) rfl) (by decide) (fun _ => rfl)

theorem case1RDX (q : Slot) : Outcome (some (true,true,3),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 1 (zero 1 w)))) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 38 3 0
    (fun w => (zero 1 (one 1 (zero 1 w)))) (cert (some (true,true,3),q) 3 f0 (window 9 (zero 2 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))))) false 38) rfl) (by decide) (fun _ => rfl)

theorem case1RHX (q : Slot) : Outcome (some (true,true,7),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 4 (zero 2 w)))) (one 6 (zero 1 (one 8 (zero 6 [])))) 35 10 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,true,7),q) 10 f0 (window 9 (zero 2 (one 4 (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))))) false 35) rfl) (by decide) (fun _ => rfl)

theorem case1RIX (q : Slot) : Outcome (some (true,true,8),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 2 (zero 1 w)))) (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) 35 6 0
    (fun w => (one 1 (zero 2 (one 2 (zero 1 w))))) (cert (some (true,true,8),q) 6 f0 (window 9 (zero 2 (one 2 (zero 1 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))))))) false 35) rfl) (by decide) (fun _ => rfl)

theorem case1RJX (q : Slot) : Outcome (some (true,true,9),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (one 1 w)) (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 1 0
    (fun w => (one 1 w)) (cert (some (true,true,9),q) 1 f0 (window 9 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RKX (q : Slot) : Outcome (some (true,true,10),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 2 (zero 1 w)))) (zero 1 (one 6 (zero 1 (one 8 (zero 6 []))))) 37 4 0
    (fun w => (zero 1 (one 2 (zero 1 w)))) (cert (some (true,true,10),q) 4 f0 (window 9 (zero 2 (one 2 (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))))) false 37) rfl) (by decide) (fun _ => rfl)

theorem case1RLX (q : Slot) : Outcome (some (true,true,11),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 2 (one 3 (zero 2 w)))) (one 6 (zero 1 (one 8 (zero 6 [])))) 36 15 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,true,11),q) 15 f0 (window 9 (zero 2 (one 3 (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))))) false 36) rfl) (by decide) (fun _ => rfl)

theorem case1ROX (q : Slot) : Outcome (some (true,true,14),q) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 9 false (fun w => (zero 1 (one 1 w))) (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) 39 2 0
    (fun w => (zero 1 (one 1 w))) (cert (some (true,true,14),q) 2 f0 (window 9 (zero 1 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))))) false 39) rfl) (by decide) (fun _ => rfl)

theorem case1RP0LA : Outcome (some (true,true,15),some (false,false,0)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 13 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,true,15),some (false,false,0)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP0LD : Outcome (some (true,true,15),some (false,false,3)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 6 0
    (fun w => w) (cert (some (true,true,15),some (false,false,3)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP0LH : Outcome (some (true,true,15),some (false,false,7)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 15 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,true,15),some (false,false,7)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP0LI : Outcome (some (true,true,15),some (false,false,8)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 6 (zero 1 (one 8 (zero 6 [])))) 40 23 0
    (fun w => (one 3 (zero 2 w))) (cert (some (true,true,15),some (false,false,8)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)

theorem case1RP0LJ : Outcome (some (true,true,15),some (false,false,9)) none := by
  unfold Outcome
  rw [←firstView]
  exact pump 16 false (fun w => (one 1 w)) (zero 2 (one 6 (zero 1 (one 8 (zero 6 []))))) 40 2 0
    (fun w => w) (cert (some (true,true,15),some (false,false,9)) 7 f0 (window 16 (one 1 (zero 2 (one 6 (zero 1 (one 8 (zero 6 [])))))) false 40) rfl) (by decide) (fun _ => rfl)
end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.case1RP0LJ
