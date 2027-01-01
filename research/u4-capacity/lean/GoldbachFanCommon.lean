import GoldbachFanWitness

/-!
# Bound all partner counts in a long interval by one set of ordered pairs
-/

namespace FanCommon
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanPool FanSupply FanAvoid

theorem count (I U : Finset ℕ) :
    ∑ N ∈ I, ((FanAvoid.paired N U).card:ℝ) ≤ (U.card:ℝ)^2 := by
  suffices ∑ N ∈ I, (FanAvoid.paired N U).card ≤ U.card^2 by exact_mod_cast this
  simp only [FanAvoid.paired,card_filter]
  rw [sum_comm,sq,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun x _ => ?_
  rw [← card_filter]
  apply card_le_card_of_injOn (fun n => n-x)
  · intro n hn
    exact (mem_filter.mp hn).2.2
  · intro n hn m hm he
    have hu := (mem_filter.mp hn).2.1
    have hv := (mem_filter.mp hm).2.1
    change n-x = m-x at he
    omega

theorem box {N X : ℕ} {a δ : ℝ} (ha : 0 ≤ a)
    (hn : 0 < N) (hl : 1 ≤ log N) (hu : N ≤ X) (hv : δ*X ≤ N) (hd : 1 ≤ δ*log X) :
    hits a N ⊆ FanAvoid.paired N (candidates (a+1) X) ∧ δ*J X ≤ J N := by
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have hu' := Nat.cast_le (α:=ℝ) |>.mpr hu
  have h := log_le_log hn' hu'
  have hs := hl.trans h
  have hy := zero_lt_one.trans_le hs
  have ht : sqrt X ≤ sqrt N * log X := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt hn'.le]
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ (X:ℝ) * (δ*log X) := le_mul_of_one_le_right (by positivity) hd
      _ = δ*X * log X := by ring
      _ ≤ N * log X := mul_le_mul_of_nonneg_right hv hy.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hn'.le
  have hm := rpow_le_rpow (log_natCast_nonneg _) h ha
  have h₁ : low (a+1) X ≤ low a N := by
    rw [(basic hs).1,(basic hl).1,rpow_add_one hy.ne',div_le_div_iff₀
      (by positivity) (by positivity)]
    calc
      _ ≤ (sqrt N * log X)*(log X)^a := mul_le_mul ht hm (by positivity) (by positivity)
      _ = _ := by ring
  have h₂ : high a N ≤ high (a+1) X := by
    rw [(basic hl).2,(basic hs).2]
    apply mul_le_mul (sqrt_le_sqrt hu') (hm.trans (rpow_le_rpow_of_exponent_le hs
      (by linarith))) (by positivity) (by positivity)
  have h₃ : candidates a N ⊆ candidates (a+1) X := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨hx,hp⟩ := Nat.mem_primesLE.mp hx
      exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨hx.trans hu,hp⟩)
    obtain ⟨hx,hn'',_,p,q,hp,hq,hpq,he,hx',hy'⟩ := props hx
    exact mem_union_right _ (mem_core.mpr ⟨mem_Icc.mpr ⟨hx,hn''.trans hu⟩,
      p,q,hp,hq,hpq,he,h₁.trans_lt hx',hy'.trans_le h₂⟩)
  constructor
  · intro x hx
    obtain ⟨hx,hb,hc⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h₃ hx,hb,h₃ hc⟩
  · rw [J,J,← mul_div_assoc]
    exact (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left hn'.le (by positivity)
        (pow_le_pow_left₀ (log_natCast_nonneg _) h 2))

end
end FanCommon
