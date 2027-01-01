import CountCubic
/-! One real halting time suffices. The length of the last gap and
the decoding divisor depend on n alone by arithmetic formulas. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace TM17.Three.Count
open Split (sweepCost passCost trialCost mark testTime)
variable {n e t p q m : ℕ}

def updateBound (n : ℕ) := 4*n+11
def passBound (n : ℕ) := n+4+n*updateBound n+(2*n+5)
def testBound (n : ℕ) := (n+1)*passBound n
def localBound (n : ℕ) := 2*testBound n + 8*n+32
def totalBound (n : ℕ) := n+10+n*localBound n+1

theorem sweepUpper (he : e≤n) (ht : t≤n) : sweepCost e t ≤ t*updateBound n := by
  induction t with
  | zero => simp [sweepCost]
  | succ t ih =>
    have h := ih (by omega)
    rw [sweepCost,Nat.succ_mul t (updateBound n)]
    unfold updateBound at *
    split <;> omega

theorem passUpper (he : e≤n) (ht : t≤n) :
    passCost e t+(2*n+5)≤passBound n := by
  have h := (sweepUpper he ht).trans (Nat.mul_le_mul_right _ ht)
  unfold passBound passCost
  omega

theorem trialsUpper (h : e+t≤n) :
    trialCost e t ≤ (e+1)*passBound n := by
  induction e generalizing t with
  | zero =>
    have hi := passUpper (by omega : 0≤n) (by omega : t≤n)
    rw [trialCost,Nat.one_mul]
    omega
  | succ e ih =>
    have hi := passUpper (by omega : e+1≤n) (by omega : t≤n)
    have recBound := ih (t:=t+1) (by omega)
    rw [trialCost,Nat.succ_mul (e+1) (passBound n)]
    split <;> omega

theorem testUpper (hp : p≤n) : testTime p≤testBound n := by
  have h := trialsUpper (by omega : p-2+0≤n)
  exact h.trans (Nat.mul_le_mul_right _ (by omega : p-2+1≤n+1))

theorem localUpper (hp : p≤n) (hq : q≤n) : localTime p q≤localBound n := by
  have a := testUpper hp
  have b := testUpper hq
  unfold localTime localBound successCost issued returnTime crossTime rightCost
    leftCost probe restore shift
  split
  · split <;> omega
  omega

theorem baseUpper (h : m+1+q≤n) :
    baseTime m q ≤ m*localBound n := by
  induction m generalizing q with
  | zero => simp [baseTime]
  | succ m ih =>
    have first := localUpper (by omega : m+2≤n) (by omega : q≤n)
    have later := ih (q:=q+1) (by omega)
    rw [baseTime,Nat.succ_mul m (localBound n)]
    omega

theorem totalUpper (hn : 4≤n) : overhead n≤totalBound n := by
  have h := (baseUpper (by omega : n-3+1+2≤n)).trans
    (Nat.mul_le_mul_right _ (by omega : n-3≤n))
  unfold overhead totalBound
  omega

def scale (n : ℕ) := (n+1)^2
def longGap (n : ℕ) := 2*(scale n+1)
def divisor (n : ℕ) := cubic (scale n)/3

theorem large (n : ℕ) : 1≤scale n := by
  unfold scale
  rw [pow_two]
  exact Nat.mul_pos (by omega) (by omega)

theorem divisorExact (n : ℕ) : divisor n=extra (longGap n) := by
  unfold divisor longGap
  have h := evenExact (scale n)
  omega

theorem dominates (n : ℕ) : totalBound n<divisor n := by
  have h : cubic (scale n) = 3*totalBound n +
      (4*n^6 + 24*n^5 + 60*n^4 + 68*n^3 + 92*n^2 + 67*n + 99) := by
    unfold cubic scale totalBound localBound testBound passBound updateBound
    ring
  unfold divisor
  omega

theorem singleRun (hn : 4≤n) (a : At n (longGap n) t) :
    t/divisor n=(pairs n).length := by
  have ok := (exactTime hn (by unfold longGap;omega : 2≤longGap n)
    (composite _ (large n))).mp a
  rw [ok,duration,←divisorExact,Nat.add_mul_div_left _ _ (by have := dominates n;omega)]
  rw [Nat.div_eq_of_lt ((totalUpper hn).trans_lt (dominates n)),Nat.zero_add]
  rfl

theorem countSpec (hn : 4≤n) :
    ∃! t, At n (longGap n) t ∧ t/divisor n=(pairs n).length := by
  obtain ⟨u,h,e⟩ := existsTime hn (by unfold longGap;omega : 2≤longGap n)
    (composite _ (large n))
  exact ⟨u,⟨h,singleRun hn h⟩,fun t b => e t b.1⟩

theorem threshold (hn : 4≤n) (a : At n (longGap n) t) :
    divisor n≤t ↔ Has n := by
  have h := singleRun hn a
  have pos : 0<divisor n := Nat.lt_of_le_of_lt (Nat.zero_le _) (dominates n)
  rw [←positiveCount hn,count,←h]
  constructor
  · exact fun le => Nat.div_pos le pos
  intro high
  by_contra! low
  rw [Nat.div_eq_of_lt low] at high
  omega

end TM17.Three.Count
#print axioms TM17.Three.Count.totalUpper
#print axioms TM17.Three.Count.dominates
#print axioms TM17.Three.Count.singleRun
#print axioms TM17.Three.Count.countSpec
#print axioms TM17.Three.Count.threshold
