import GoldbachFanDensity

/-!
# On a density-one set of even integers the principal-only coefficient is sharp
-/

namespace FanSharp
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanVolume FanPacking FanDensity FanWitness FanFactor TileBlock TilePartition TileSize TilePrimes

theorem even_indices {P : ℕ → Prop} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop, ((failures P X).card:ℝ) ≤ 2*δ*X) :
    ∀ᶠ X : ℕ in atTop, ((failures (fun i => P (2*i)) X).card:ℝ) ≤ ε*X := by
  have ht := (show Tendsto (fun x : ℕ => x) atTop atTop from tendsto_id).const_mul_atTop' (by decide : 0 < (2:ℕ))
  filter_upwards [ht.eventually (h (ε/4) (by positivity))] with X hx
  change ((failures P (2*X)).card:ℝ) ≤ 2*(ε/4)*(↑(2*X):ℝ) at hx
  have hi : (failures (fun i => P (2*i)) X).card ≤ (failures P (2*X)).card := by
    apply card_le_card_of_injOn (fun i => 2*i)
    · intro i hh
      obtain ⟨hh,he⟩ := mem_filter.mp hh
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hh
      change 2*i ∈ failures P (2*X)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,he⟩
    · intro i _ j _ he
      change 2*i = 2*j at he
      omega
  push_cast at hx
  exact (Nat.cast_le.mpr hi).trans (by linarith only [hx])

theorem sharp {C H ε : ℝ} (hc : 0 ≤ C) (hh : H < factor C) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      ((failures (fun i => attained C H (2*i)) X).card:ℝ) ≤ ε*X := by
  obtain ⟨_,ha,h⟩ := construction hc hh
  exact even_indices hε fun _ hδ => few ha h hδ

def excess (C B : ℝ) (N : ℕ) : Prop :=
  ∃ T, full C N T ∧ B*scale N < (T.card:ℝ)*volume C N

theorem obstruction {C ε : ℝ} (hc : 0 ≤ C) (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      ((failures (fun i => excess C B (2*i)) X).card:ℝ) ≤ ε*X := by
  have hf : 0 < factor C := by have := width_pos hc; unfold factor; positivity
  obtain ⟨a,ha,h⟩ := construction hc (show factor C/2 < factor C by linarith)
  apply even_indices hε
  intro δ hδ
  refine few ha (a:=a) (P:=excess C B) ?_ hδ
  intro M
  have hb : FanPrime.slack 2 := ⟨by norm_num,le_rfl⟩
  filter_upwards [h M,rounded hc hb,ProfileSquares.asymptotics,
    TwistLevels.logpower 1 (B/(C+1)+1)] with N hh hu hn hl
  intro he
  obtain ⟨T,hT,ht⟩ := hh he
  obtain ⟨hg,_,hw⟩ := FanVolume.identity hc hn.1 hn.2.1 hn.2.2.1
  have hv : 0 < V N := mul_pos (zero_lt_one.trans_le hn.2.2.1) (positive hn.1 hn.2.1)
  have hy := zero_lt_one.trans_le hn.2.1
  have hp : 0 < C+1 := by positivity
  have hd : B*FanBudget.rate N < C+1 := by
    rw [pow_one] at hl
    change (B/(C+1)+1)*log (log N) ≤ log N at hl
    have h₁ : B/(C+1)*log (log N) < log N := by linarith only [hl,hn.2.2.1]
    rw [div_mul_eq_mul_div,div_lt_iff₀ hp] at h₁
    rw [FanBudget.rate,← mul_div_assoc,div_lt_iff₀ hy,mul_comm (C+1)]
    exact h₁
  refine ⟨T,hT,?_⟩
  rw [← FanBudget.scaled hn.2.1,← mul_assoc]
  refine (mul_lt_mul_of_pos_right hd hv).trans_le ?_
  rw [← hw]
  unfold factor at ht
  linarith only [mul_le_mul_of_nonneg_right ht hg.le,
    mul_le_mul_of_nonneg_left hu.1 (Nat.cast_nonneg (α:=ℝ) T.card)]

end
end FanSharp
