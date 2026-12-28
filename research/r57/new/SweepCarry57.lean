import SweepGrid57
/-! A binary counter. Each pass keeps one mark in k. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Goldbach18.Sweep57.Counter
variable {k m : ℕ}

def bit (k i a : ℕ) : Bool := decide (i / k^a < (i+1) / k^a)
def digit (h : 0 < k) (i a : ℕ) : Fin k := ⟨(i / k^a) % k, Nat.mod_lt _ h⟩
def digits (m : ℕ) (h : 0 < k) (i : ℕ) : Cut k m := fun a => digit h i a.val

lemma plus (h : 0 < k) (i a : ℕ) :
    i / k^a + (bit k i a).toNat = (i+1) / k^a := by
  have d : 0 < k^a := pow_pos h _
  have lo : i / k^a ≤ (i+1) / k^a := Nat.div_le_div_right (by omega)
  have hi : (i+1) / k^a ≤ i / k^a + 1 := by
    rw [← Nat.add_div_right i d]
    exact Nat.div_le_div_right (by omega)
  unfold bit
  by_cases e : i / k^a < (i+1) / k^a
  · simp only [decide_eq_true e, Bool.toNat_true]
    omega
  simp only [decide_eq_false e, Bool.toNat_false]
  omega

def update (x y : Fin k) (b c : Bool) : Prop :=
  x.val + b.toNat = y.val + k * c.toNat

theorem advance (h : 0 < k) (i a : ℕ) :
    update (digit h i a) (digit h (i+1) a) (bit k i a) (bit k i (a+1)) := by
  have e := plus h i (a+1)
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at e
  have w := congrArg (fun x => k*x) e
  rw [Nat.mul_add] at w
  have f := plus h i a
  have x := Nat.mod_add_div (i / k^a) k
  have y := Nat.mod_add_div ((i+1) / k^a) k
  unfold update digit
  dsimp only
  omega

lemma unique {x y z : Fin k} {b c d : Bool} (u : update x y b c) (v : update x z b d) :
    y = z ∧ c = d := by
  unfold update at *
  have hy := y.isLt
  have hz := z.isLt
  have eq := u.symm.trans v
  cases c <;> cases d <;> simp only [Bool.toNat_false, Bool.toNat_true,
    Nat.mul_one, Nat.mul_zero] at eq <;> constructor <;> first | rfl | omega

lemma injective (h : 0 < k) {i j : ℕ} (a : i < k^m) (b : j < k^m)
    (e : digits m h i = digits m h j) : i = j := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero] at a b
    omega
  | succ m ih =>
    have le : i / k < k^m := (Nat.div_lt_iff_lt_mul h).mpr (by rwa [← pow_succ])
    have lt : j / k < k^m := (Nat.div_lt_iff_lt_mul h).mpr (by rwa [← pow_succ])
    have leading := congrArg Fin.val (congrFun e 0)
    simp only [digits,digit,Fin.val_zero,pow_zero,Nat.div_one] at leading
    have rest : i/k = j/k := by
      apply ih le lt
      funext v
      have t := congrFun e v.succ
      simp only [digits, digit, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul] at t ⊢
      exact t
    have x := Nat.mod_add_div i k
    have y := Nat.mod_add_div j k
    rw [leading, rest] at x
    omega

end Goldbach18.Sweep57.Counter
#print axioms Goldbach18.Sweep57.Counter.advance
#print axioms Goldbach18.Sweep57.Counter.injective
