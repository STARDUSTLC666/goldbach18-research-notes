import WakeCore
/-! In 45 steps a fresh field grows by five cells and a full trial of 3
succeeds. Extra right context may follow the five fresh cells. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace TM17.Wake

def post (l r : Bits) := R (k:=17) 3 (false::l) (false::r)
def add (l : Bits) := Twig.frame 3 l
def memory : ℕ → Bits → Bits
  | 0,l => l
  | n+1,l => add (memory n l)

theorem primeStep (l r : Bits) :
    Go machine 15 (post l (zero 5 r)) (up (Twig.entry 3 l r)) := rfl

theorem trialStep (l r : Bits) :
    Go machine 30 (up (Twig.entry 3 l r)) (post (add l) r) :=
  sim (Twig.primeExit Nat.prime_three l r)

theorem cycle (l r : Bits) :
    Go machine 45 (post l (zero 5 r)) (post (add l) r) :=
  (primeStep l r).plus (trialStep l r)

theorem iterateCycle (k : ℕ) (l r : Bits) :
    Go machine (45*k) (post l (zero (5*k) r)) (post (memory k l) r) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,memory]
    unfold zero
    rw [←rep_add]
    exact (ih _).plus (cycle _ _)

theorem rightBlank (l : Bits) {r : Bits} (hr : AllZero r) :
    view (post l r)=view (post l []) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j => cases j with
    | zero => rfl
    | succ j => exact (hr j).trans (allZero_nil j).symm

theorem blankClock (k : ℕ) (l : Bits) :
    run machine (view (post l [])) (45*k)=some (view (post (memory k l) [])) := by
  rw [←rightBlank l (allZero_zero (5*k) allZero_nil)]
  exact iterate_sound (iterateCycle _ _ _)

theorem empty : view (post [] []) = blank 3 := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => exact allZero_cons allZero_nil j
  | ofNat j => cases j with
    | zero => rfl
    | succ j => exact allZero_nil j

theorem blankRun (k : ℕ) :
    run machine (blank 3) (45*k)=some (view (post (memory k []) [])) := by
  rw [←empty]
  exact blankClock _ []

theorem live (l : Bits) (t : ℕ) :
    run machine (view (post l [])) t≠none := by
  intro h
  have g := blankClock (t+1) l
  rw [show 45*(t+1)=t+(44*t+45) by omega,run_add,h] at g
  contradiction

theorem blankNever (t : ℕ) : run machine (blank 3) t≠none := by
  rw [←empty]
  exact live [] t

theorem sizes (k : ℕ) (l : Bits) :
    (memory k l).length=5*k+l.length ∧ (memory k l).count true=k+l.count true := by
  induction k with
  | zero => simp [memory]
  | succ k ih =>
    rw [memory]
    simp [add,Twig.frame,zero,rep]
    omega

theorem trial3 (k : ℕ) :
    run machine (blank 3) (45*k+15)=some (view (up (Twig.entry 3 (memory k []) []))) ∧
      Go machine 30 (up (Twig.entry 3 (memory k []) [])) (post (memory (k+1) []) []) := by
  refine ⟨?_,trialStep _ _⟩
  rw [run_add,blankRun,←rightBlank (memory k []) (allZero_zero 5 allZero_nil)]
  exact iterate_sound (primeStep (memory k []) [])

end TM17.Wake
#print axioms TM17.Wake.cycle
#print axioms TM17.Wake.blankRun
#print axioms TM17.Wake.blankNever
#print axioms TM17.Wake.trial3
