import GoldbachBalancePolynomial

/-!
# Length and period bounds for powers of additive tests
-/

namespace BalanceShort
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open ProductSeries PrimeFamilies BalanceSignal BalancePolynomial

theorem mul {P B Q D R : ℕ} {f g : ℕ → ℝ} (hf : series P B Q f) (hg : series P D R g) :
    series P (B*D) (Q*R) (fun n => f n * g n) := by
  obtain ⟨ι,I,u,hi,hu,ha⟩ := hf
  obtain ⟨κ,J,v,hj,hv,hb⟩ := hg
  refine ⟨ι × κ,I ×ˢ J,fun i n => u i.1 n * v i.2 n,?_,?_,?_⟩
  · rw [card_product]
    exact Nat.mul_le_mul hi hj
  · intro n
    dsimp only
    rw [hu,hv,sum_product,sum_mul]
    simp_rw [mul_sum]
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  obtain ⟨h₁,a,ha',ha₁,ha₂,ha₃⟩ := ha i hi
  obtain ⟨h₂,b,hb',hb₁,hb₂,hb₃⟩ := hb j hj
  refine ⟨fun n => ?_,a.lcm b,Nat.lcm_pos ha' hb',
    (Nat.lcm_le_mul ha' hb').trans (Nat.mul_le_mul ha₁ hb₁),Nat.lcm_dvd ha₂ hb₂,?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h₂ _)).trans (h₁ _)
  exact fun _ _ e => congrArg₂ (· * ·) (ha₃ _ _ (e.of_dvd (Nat.dvd_lcm_left _ _)))
    (hb₃ _ _ (e.of_dvd (Nat.dvd_lcm_right _ _)))

theorem pow {P B Q : ℕ} {f : ℕ → ℝ} (hf : series P B Q f) (k : ℕ) :
    series P (B^k) (Q^k) (fun n => (f n)^k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact ⟨ℕ,{1},fun _ _ => 1,by simp,fun n => by simp,
      fun _ _ => ⟨fun _ => by norm_num,1,by decide,le_rfl,one_dvd _,fun _ _ _ => rfl⟩⟩
  | succ k ih =>
    simp only [pow_succ]
    exact mul ih hf

theorem widen {P B Q D R : ℕ} {f : ℕ → ℝ} (hf : series P B Q f) (hb : B ≤ D) (hq : Q ≤ R) :
    series P D R f := by
  obtain ⟨ι,I,u,hi,hu,ha⟩ := hf
  refine ⟨ι,I,u,hi.trans hb,hu,?_⟩
  intro i h
  obtain ⟨hh,q,h₁,h₂,h₃,h₄⟩ := ha i h
  exact ⟨hh,q,h₁,h₂.trans hq,h₃,h₄⟩

theorem affine {P B : Finset ℕ} {y k : ℕ} {a : ℝ}
    (hg : good P) (hi : B ⊆ P) (hy : 1 ≤ y) (hb : ∀ p ∈ B, p ≤ y)
    (hk : 0 < k) (ha : |a| ≤ 1/2) (U : Finset ℕ) :
    series (value P) y y (fun n => 1 + a * statistic B U n / k) := by
  have h₁ : 1 ∉ B := fun h => (hg 1 (hi h)).ne_one rfl
  have h₂ : insert 1 B ⊆ Icc 1 y := by
    refine insert_subset (mem_Icc.mpr ⟨le_rfl,hy⟩) fun p hp => ?_
    exact mem_Icc.mpr ⟨(hg p (hi hp)).pos,hb p hp⟩
  let g := fun p n => if p = 1 then (1:ℝ) else a * signal U p n / k
  refine ⟨ℕ,insert 1 B,g,by simpa using card_le_card h₂,?_,?_⟩
  · intro n
    dsimp only
    rw [sum_insert h₁,statistic,mul_sum,sum_div]
    rw [show g 1 n = 1 by simp only [g,ite_true]]
    refine congrArg (fun x : ℝ => 1+x) (sum_congr rfl fun p hp => ?_)
    simp only [g,ite_eq_right ((hg p (hi hp)).ne_one)]
  intro p hp
  rcases mem_insert.mp hp with hp|hp
  · subst p
    simp only [g,ite_true]
    exact ⟨fun _ => by norm_num,1,by decide,hy,one_dvd _,fun _ _ _ => rfl⟩
  have hpr := hg p (hi hp)
  have he : g p = fun n => a * signal U p n / k := funext fun _ => ite_eq_right hpr.ne_one
  rw [he]
  refine ⟨fun n => ?_,p,hpr.pos,hb p hp,dvd_prod_of_mem id (hi hp),?_⟩
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_div,abs_mul,abs_of_pos (zero_lt_one.trans_le hk'),div_le_one (zero_lt_one.trans_le hk')]
    exact (mul_le_mul ha (bounded hpr U n) (abs_nonneg _) (by norm_num)).trans (by linarith)
  intro x z e
  exact congrArg (fun t : ℝ => a*t/k) (BalanceSignal.periodic U p x z e)

end
end BalanceShort
