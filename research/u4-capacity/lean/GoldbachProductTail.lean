import GoldbachProductWindow
import GoldbachProductException

/-!
# The same exceptional set pays for every coprime product sieve in a row
-/

namespace ProductTail
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows PrimeFamilies ProductWeights ProductWindow ProductTransfer ProductException
  LocalTransfer DivisorMoments RowRare

theorem error {x m L : ℝ} (hm : 0 < m) (hl : 2 ≤ L) :
    x/L^113/m * (2*x*L^75/m) ≤ (x/L^4/m)^2 := by
  have hp : 0 < L := by linarith
  calc
    _ = (x/L^4/m)^2 * (2/L^30) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) ((div_le_one (pow_pos hp _)).mpr
      (hl.trans (le_self_pow₀ (by linarith) (by decide))))

theorem tail {C : ℝ} {N m d z : ℕ} {D A P : Finset ℕ} {R : Table} (hs : Shape N D A)
    (hd : d < N) (hgood : d ∉ exceptional C N A)
    (hn : 1 ≤ N) (hl : 2 ≤ log N) (hm : 1 ≤ m)
    (hx : m ≤ level N ^ 2) (ht : tau m ≤ (log N)^22) (hz : z^2 ≤ level N)
    (h : valid P R) (hc : m.Coprime (value P)) (hμ : mass P R ≤ 5 * log (log N)) :
    (∑ n ∈ outside C N A, weight P R z m (d % m) n) ≤ SliceTail.err N / m := by
  let T := outside C N A
  let F := weight P R z m (d % m)
  have h₀ : 1 ≤ log N := by linarith
  have h₁ := ProductException.few hs hd hgood h₀ hm hx ht
  have h₂ := ProductWindow.fourth (z:=z) h hm (Nat.mod_lt d hm) hc h₀ hμ
    (by exact_mod_cast hx) (by exact_mod_cast hz) hn
  have hi : slice m d T ⊆ range N := fun n he =>
    mem_range.mpr (hs.2.1 n (mem_sdiff.mp (mem_filter.mp he).1).1).2.1
  have he : ∑ n ∈ T, F n = ∑ n ∈ slice m d T, F n := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro n h h'
    exact ite_eq_right (fun hn => h' (mem_filter.mpr ⟨h,hn⟩))
  have h₃ := sum_mul_sq_le_sq_mul_sq (slice m d T) (fun _ => (1:ℝ)) F
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,← he] at h₃
  have h₄ := (sum_le_sum_of_subset_of_nonneg (f:=fun n => (F n)^2) hi
    (fun _ _ _ => sq_nonneg _)).trans h₂
  unfold SliceTail.err
  have := zero_lt_one.trans_le h₀
  apply le_of_sq_le_sq _ (by positivity)
  exact h₃.trans ((mul_le_mul h₁ h₄ (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)).trans (error (Nat.cast_pos.mpr hm) hl))

end
end ProductTail
