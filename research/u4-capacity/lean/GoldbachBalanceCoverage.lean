import GoldbachBalanceFrequency

/-!
# A common prime set of density tending to one, with a uniform error tending to zero
-/

namespace BalanceCoverage
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitMean BalanceLevels BalanceFrequency BalanceAlternative BalanceEvents
  PrimeWindow PeelLoss PeelLoop PairedAsymptotic

def near (N p : ℕ) (R U : Finset ℕ) : Prop :=
  |mass U p R - R.card / ((p:ℝ)-1)| < 3 / log N

def widespread (N b : ℕ) (X : State) : Prop :=
  ∃ F ⊆ (top N).primesLE, (F.card:ℝ) ≤ 256 * (log N)^5 ∧
    (∀ z : ℕ, (log N)^8 ≤ z → z ≤ top N → F.card * log N < (z.primesLE.card:ℝ)) ∧
    ∀ p ∈ (top N).primesLE, p ∉ F → ∀ R ⊆ BalanceLocal.units p, ∀ i j,
      near N p R (run N b i X).1 ∧ near N p R (run N b j X).2

theorem intervals : ∀ᶠ N : ℕ in atTop, (log N)^8 ≤ top N ∧
    ∀ b X, BalancePair.shared N b X → widespread N b X := by
  obtain ⟨z₀,hz⟩ := eventually_atTop.1 theta_bounds
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ready,long,hg.eventually (eventually_ge_atTop (z₀:ℝ))]
    with N h ht hg'
  have hl := zero_lt_one.trans_le h.hl
  refine ⟨ht,?_⟩
  intro b X hs
  obtain ⟨F,_,hf,hF⟩ := hs (1/log N) (by positivity)
  let G := F ∩ (top N).primesLE
  have he : (G.card:ℝ) ≤ 256 * (log N)^5 :=
    (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (cardinal h hf)
  refine ⟨G,inter_subset_right,he,?_,?_⟩
  · intro z hz' hz''
    have hi : z₀ ≤ z := Nat.cast_le (α:=ℝ) |>.mp
      ((show (z₀:ℝ) ≤ log N from hg').trans ((le_self_pow₀ h.hl (by decide)).trans hz'))
    exact fraction h hz'' hz' (hz z hi).1 he
  intro p hp he' R hr i j
  have h₁ := hF p (mem_inter.mp (DeficitMean.subset h.hll le_rfl hp)).1
    (fun h' => he' (mem_inter.mpr ⟨h',hp⟩)) R hr i j
  unfold BalancePair.close at h₁
  rw [show 2 * (1/log N) + 1 / log N = 3 / log N by ring] at h₁
  exact h₁

theorem coverage {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, (log N)^8 ≤ top N ∧
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A → ∀ S ⊆ D, ∀ b,
        bound C b * scale N < S.card → widespread N b (start C N S A) := by
  filter_upwards [intervals,rounds hc] with N h hh
  exact ⟨h.1,fun D A hs ht S hS b h₀ => h.2 b _ (hh D A hs ht S hS b h₀).2⟩

end
end BalanceCoverage
