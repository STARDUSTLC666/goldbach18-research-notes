import TmGoldbach17BlankSearch
/-! A local certificate covering all even n between 4 and 1380. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace QuickStream.Patch
open ZeroStart

/-- A small factorial sieve. Up to 1380, a composite has a divisor
in 2..37. For inputs below 38 we use direct primality checks. -/
def pass (n : ℕ) : Bool :=
  if n ≤ 37 then decide n.Prime else decide (Nat.gcd n 13763753091226345046315979581580902400000000 = 1)

theorem sound {n : ℕ} (le : n ≤ 1380) (ok : pass n = true) : n.Prime := by
  unfold pass at ok
  split at ok
  · exact of_decide_eq_true ok
  · have g : Nat.gcd n (Nat.factorial 37) = 1 := by
      rw [show Nat.factorial 37 = 13763753091226345046315979581580902400000000 by decide +kernel]
      exact of_decide_eq_true ok
    by_contra bad
    have sq := Nat.minFac_sq_le_self (n:=n) (by omega) bad
    have hi : n.minFac ≤ 37 := by
      by_contra! h
      have h' := Nat.pow_le_pow_left (show 38 ≤ n.minFac by omega) 2
      omega
    have lo := (Nat.minFac_prime (n:=n) (by omega)).two_le
    have d := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial (by omega) hi)
    rw [g] at d
    have := Nat.le_of_dvd (by decide : 0 < 1) d
    omega

def Covers (t : ℕ) (w : List ℕ) :=
  ∀ j : Fin 53, let a := w.getD j 0
                let n := 4+2*(t+j.val)
                pass a = true ∧ pass (n-a) = true ∧ a≤n ∧ n≤1380

theorem useGroup (t : ℕ) (w : List ℕ) (c : Covers t w)
    {n : ℕ} (b : BadEven n) (L : 4+2*t ≤ n) (U : n < 4+2*(t+53)) : False := by
  obtain ⟨_,⟨i,hi⟩,no⟩ := b
  let j : Fin 53 := ⟨i-2-t,by omega⟩
  obtain ⟨hp,hq,le,big⟩ := c j
  have eq : n=4+2*(t+j.val) := by unfold j;simp;omega
  exact no _ _ (sound (by omega) hp) (sound (by omega) hq) (by omega)

def w0 : List ℕ := [2,3,3,3,5,3,3,5,3,3,5,3,5,7,3,3,5,7,3,5,3,3,5,3,5,7,3,5,7,3,3,5,7,3,5,3,3,5,7,3,5,3,5,7,3,5,7,19,3,5,3,3,5]
theorem c0 : Covers 0 w0 := by unfold Covers;decide +kernel

def w1 : List ℕ := [3,3,5,3,5,7,13,11,13,19,3,5,3,5,7,3,3,5,7,11,11,3,3,5,7,3,5,7,3,5,3,5,7,3,5,7,3,3,5,7,11,11,3,3,5,3,3,5,7,11,11,13,3]
theorem c1 : Covers 53 w1 := by unfold Covers;decide +kernel

def w2 : List ℕ := [5,7,23,11,13,3,5,3,3,5,3,5,7,3,3,5,7,11,11,3,5,7,3,5,7,3,5,7,3,3,5,7,3,5,3,3,5,7,11,11,3,5,7,19,11,13,31,3,5,3,3,5,3]
theorem c2 : Covers 106 w2 := by unfold Covers;decide +kernel

def w3 : List ℕ := [5,7,13,11,13,19,3,5,7,3,5,7,29,11,3,3,5,3,5,7,3,5,7,19,3,5,7,3,5,7,3,5,3,5,7,3,5,7,19,3,5,3,5,7,13,3,5,7,17,11,3,3,5]
theorem c3 : Covers 159 w3 := by unfold Covers;decide +kernel

def w4 : List ℕ := [7,11,11,3,3,5,7,3,5,3,5,7,3,5,7,19,3,5,3,3,5,3,5,7,13,11,13,3,5,7,31,3,5,3,5,7,13,3,5,3,5,7,3,5,7,19,11,13,3,3,5,7,11]
theorem c4 : Covers 212 w4 := by unfold Covers;decide +kernel

def w5 : List ℕ := [11,13,17,17,19,3,5,7,3,5,7,47,11,3,5,7,3,5,7,3,3,5,7,3,5,7,17,11,3,5,7,3,5,7,3,3,5,7,3,5,7,3,5,3,3,5,7,11,11,13,3,5,7]
theorem c5 : Covers 265 w5 := by unfold Covers;decide +kernel

def w6 : List ℕ := [23,11,3,3,5,3,5,7,3,5,7,3,3,5,7,11,11,13,3,5,3,5,7,3,5,7,19,3,5,7,17,11,3,5,7,19,3,5,7,17,11,3,5,7,19,3,5,7,3,5,7,3,5]
theorem c6 : Covers 318 w6 := by unfold Covers;decide +kernel

def w7 : List ℕ := [3,5,7,13,3,5,7,3,5,3,5,7,13,3,5,3,5,7,13,11,13,19,3,5,7,23,11,3,5,7,19,11,13,3,3,5,7,11,11,3,3,5,3,3,5,7,11,11,3,5,7,19,11]
theorem c7 : Covers 371 w7 := by unfold Covers;decide +kernel

def w8 : List ℕ := [13,31,3,5,3,3,5,3,5,7,13,11,13,19,3,5,3,3,5,3,5,7,13,11,13,19,17,19,31,3,5,3,5,7,13,3,5,7,17,11,3,5,7,19,3,5,3,5,7,3,5,7,3]
theorem c8 : Covers 424 w8 := by unfold Covers;decide +kernel

def w9 : List ℕ := [5,7,43,11,13,31,3,5,3,5,7,3,5,7,3,5,7,73,3,5,7,3,5,7,23,11,13,3,5,3,5,7,3,3,5,7,11,11,3,3,5,7,3,5,7,17,11,3,3,5,7,11,11]
theorem c9 : Covers 477 w9 := by unfold Covers;decide +kernel

def w10 : List ℕ := [3,3,5,7,3,5,7,17,11,13,23,17,19,3,5,3,3,5,3,5,7,3,5,7,3,5,7,31,3,5,7,3,5,7,3,5,7,29,11,13,41,17,19,41,23,3,3,5,7,11,11,3,5]
theorem c10 : Covers 530 w10 := by unfold Covers;decide +kernel

def w11 : List ℕ := [7,19,3,5,7,17,11,3,5,7,3,5,7,3,5,7,31,3,5,7,17,11,13,3,5,3,5,7,3,5,7,3,3,5,7,3,5,7,17,11,13,3,5,7,29,11,3,5,7,19,11,13,37]
theorem c11 : Covers 583 w11 := by unfold Covers;decide +kernel

def w12 : List ℕ := [17,19,3,3,5,3,5,7,3,3,5,7,3,5,3,3,5,3,5,7,13,11,13,3,3,5,7,3,5,7,17,11,13,23,17,19,29,23,31,47,29,31,41,41,3,5,7,3,5,7,3,5,7]
theorem c12 : Covers 636 w12 := by unfold Covers;decide +kernel

theorem lower {n : ℕ} (b : BadEven n) : 1380 < n := by
  have lo := b.1
  by_cases h0 : n < 110
  · exact False.elim (useGroup 0 _ c0 b (by omega) h0)
  by_cases h1 : n < 216
  · exact False.elim (useGroup 53 _ c1 b (by omega) h1)
  by_cases h2 : n < 322
  · exact False.elim (useGroup 106 _ c2 b (by omega) h2)
  by_cases h3 : n < 428
  · exact False.elim (useGroup 159 _ c3 b (by omega) h3)
  by_cases h4 : n < 534
  · exact False.elim (useGroup 212 _ c4 b (by omega) h4)
  by_cases h5 : n < 640
  · exact False.elim (useGroup 265 _ c5 b (by omega) h5)
  by_cases h6 : n < 746
  · exact False.elim (useGroup 318 _ c6 b (by omega) h6)
  by_cases h7 : n < 852
  · exact False.elim (useGroup 371 _ c7 b (by omega) h7)
  by_cases h8 : n < 958
  · exact False.elim (useGroup 424 _ c8 b (by omega) h8)
  by_cases h9 : n < 1064
  · exact False.elim (useGroup 477 _ c9 b (by omega) h9)
  by_cases h10 : n < 1170
  · exact False.elim (useGroup 530 _ c10 b (by omega) h10)
  by_cases h11 : n < 1276
  · exact False.elim (useGroup 583 _ c11 b (by omega) h11)
  by_cases h12 : n < 1382
  · exact False.elim (useGroup 636 _ c12 b (by omega) h12)
  omega
end QuickStream.Patch
#print axioms QuickStream.Patch.lower
