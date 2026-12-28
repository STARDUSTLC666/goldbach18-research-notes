import SeedProgress57
/-! Count offsets in a full period that have no factor up through
a given cutoff. Adding up the cutoffs costs at most the log of minFac. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Goldbach18.Seed58
open Finset
variable {k m i n j J : ℕ}

def test (W x : ℕ) := if W.Coprime x then (1:ℕ) else 0

lemma period (W t : ℕ) :
    (∑ i ∈ range (W*t), test W i) = W.totient*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih,Nat.mul_succ]
    congr 1
    simp only [test,Nat.coprime_mul_left_add_right]
    rw [←Finset.sum_filter]
    simp [Nat.totient_eq_card_coprime]

lemma test_sum (W t : ℕ) :
    (∑ i ∈ range (W*t), test W (W*t+i)) = W.totient*t := by
  simpa only [test,Nat.coprime_mul_left_add_right] using period W t

def level (k j x : ℕ) := test (k^(j+1)).factorial x

def mass (k m : ℕ) := ∑ i ∈ range m, Nat.log k (m+i).minFac

lemma levels_le (hk : 2 ≤ k) (hm : 2 ≤ m) (i J : ℕ) :
    (∑ j ∈ range J, level k j (m+i)) ≤ Nat.log k (m+i).minFac := by
  let S := (range J).filter fun j => (k^(j+1)).factorial.Coprime (m+i)
  have sub : S ⊆ range (Nat.log k (m+i).minFac) := by
    intro j hj
    have cp := (mem_filter.mp hj).2
    have hi := Seed57.rough (by omega) cp.symm
    exact mem_range.mpr (Nat.le_log_of_pow_le hk hi.le)
  have le := card_le_card sub
  rw [card_range] at le
  simp only [level,test]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact le

theorem level_count (hk : 2 ≤ k) (hm : 2 ≤ m) (J : ℕ) :
    (∑ j ∈ range J, ∑ i ∈ range m, level k j (m+i)) ≤ mass k m := by
  rw [Finset.sum_comm]
  exact sum_le_sum (fun i _ => levels_le hk hm i J)

end Goldbach18.Seed58
#print axioms Goldbach18.Seed58.test_sum
#print axioms Goldbach18.Seed58.level_count

