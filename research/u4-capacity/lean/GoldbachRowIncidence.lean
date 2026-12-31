import GoldbachFreeRemaining

/-!
# Second moment for an arbitrary choice of one residue at each small modulus
-/

namespace RowIncidence
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DivisorMoments

def mods (N : ℕ) := Icc 1 (level N ^ 2)

def times (I : Finset ℕ) (r : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ m ∈ I, if n % m = r m then 1 else 0

theorem range_bound {N : ℕ} (hn : 1 ≤ N) : level N ^ 2 ≤ N ∧ level N ^ 4 ≤ N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hx : (1:ℝ) ≤ level N := by
    rw [← Nat.cast_one (R:=ℝ),Nat.cast_le]
    exact Nat.le_floor (by
      rw [Nat.cast_one]
      exact one_le_exp_iff.mpr (div_nonneg (Real.log_natCast_nonneg _) (by norm_num)))
  have h := (level_power hn).trans
    (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ hN (by decide)⟩)
  exact ⟨by exact_mod_cast (pow_le_pow_right₀ hx (by decide : 2 ≤ 8)).trans h,
    by exact_mod_cast (pow_le_pow_right₀ hx (by decide : 4 ≤ 8)).trans h⟩

theorem in_range {N m d : ℕ} (hn : 1 ≤ N) (hm : m ∈ mods N) (hd : d ∈ mods N) :
    m.lcm d ∈ Icc 1 N := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hm
  obtain ⟨hc,he⟩ := mem_Icc.mp hd
  refine mem_Icc.mpr ⟨Nat.lcm_pos ha hc,(Nat.lcm_le_mul ha hc).trans
    ((Nat.mul_le_mul hb he).trans ?_)⟩
  rw [← sq,← pow_mul]
  exact (range_bound hn).2

theorem two_rows {N m d : ℕ} (r : ℕ → ℕ) (hv : m.lcm d ∈ Icc 1 N) :
    (∑ n ∈ range N, (if n % m = r m then (1:ℝ) else 0) *
      (if n % d = r d then (1:ℝ) else 0)) ≤ 2*N / (m.lcm d:ℝ) := by
  let S := (range N).filter (fun n => n % m = r m ∧ n % d = r d)
  have he : (∑ n ∈ range N, (if n % m = r m then (1:ℝ) else 0) *
      (if n % d = r d then (1:ℝ) else 0)) = (S.card:ℝ) := by
    rw [show (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) by simp]
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    split_ifs <;> simp_all only [one_mul,zero_mul] <;> tauto
  rw [he]
  obtain ⟨h₀,h₁⟩ := mem_Icc.mp hv
  have hp : (0:ℝ) < m.lcm d := by exact_mod_cast (show 0 < m.lcm d from h₀)
  rcases eq_empty_or_nonempty S with h|⟨a,ha⟩
  · rw [h,card_empty,Nat.cast_zero]; positivity
  have hs : S ⊆ UniformSieve.cell N (m.lcm d) (a % m.lcm d) := by
    intro n h
    obtain ⟨h,h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨_,ha₁,ha₂⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h,Nat.modEq_and_modEq_iff_modEq_lcm.mp
      ⟨h₁.trans ha₁.symm,h₂.trans ha₂.symm⟩⟩
  refine ((Nat.cast_le.mpr (card_le_card hs)).trans
    (UniformSieve.cell_bounds (Nat.mod_lt a h₀)).2).trans ?_
  have h : (1:ℝ) ≤ N / (m.lcm d:ℝ) := (one_le_div hp).mpr (Nat.cast_le.mpr h₁)
  rw [mul_div_assoc]
  linarith

def joint (v : ℕ × ℕ) := v.1.lcm v.2

theorem group {N : ℕ} (hn : 1 ≤ N) {I : Finset ℕ} (hi : I ⊆ mods N) :
    (∑ v ∈ I ×ˢ I, 2*(N:ℝ) / joint v) ≤ 2*(N:ℝ)*(1+log N)^4 := by
  have h (v : ℕ × ℕ) (hv : v ∈ I ×ˢ I) : joint v ∈ Icc 1 N :=
    in_range hn (hi (mem_product.mp hv).1) (hi (mem_product.mp hv).2)
  rw [← sum_fiberwise_of_maps_to h]
  have hh (k : ℕ) (_hk : k ∈ Icc 1 N) :
      (∑ v ∈ I ×ˢ I with joint v = k, 2*(N:ℝ) / joint v) ≤ 2*N*(tau k^2/k) := by
    let T := (I ×ˢ I).filter (fun v => joint v = k)
    have ht : T ⊆ k.divisors ×ˢ k.divisors := by
      intro v hv
      rw [← (mem_filter.mp hv).2]
      have hj := Nat.ne_of_gt (mem_Icc.mp (h v (mem_filter.mp hv).1)).1
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left _ _,hj⟩,
        Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_right _ _,hj⟩⟩
    have hc : (T.card:ℝ) ≤ tau k^2 := by
      unfold tau
      rw [sq]
      exact_mod_cast (card_le_card ht).trans_eq (card_product _ _)
    rw [sum_congr (s₁:=T) rfl (g:=fun _ => 2*(N:ℝ)/k)
      (fun v hv => by rw [(mem_filter.mp hv).2]),sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (harmonic_bound 2 N) (by positivity)

theorem square {N : ℕ} (hn : 1 ≤ N) {I : Finset ℕ} (hi : I ⊆ mods N) (r : ℕ → ℕ) :
    ∑ n ∈ range N, times I r n ^ 2 ≤ 2*N*(1+log N)^4 := by
  unfold times
  simp only [sq,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine le_trans ?_ (group hn hi)
  rw [sum_product]
  refine sum_le_sum fun m hm => ?_
  rw [sum_comm]
  exact sum_le_sum fun d hd => two_rows r (in_range hn (hi hm) (hi hd))

end
end RowIncidence
