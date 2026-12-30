import GoldbachSmoothPool
import GoldbachFineRound

/-!
# Budget for a positive real test exponent
-/

namespace SmoothTransfer
open Finset Filter Real TwistLevels TwistMask RoundApply RoundTests
  RestrictedStock FineScale PairedBound CharacterTransfer ResidueSwap SmoothStock
  SwapAveraging SemiprimeReduction ShortStock LocalWeight TwistBoost
open scoped Classical
noncomputable section

def target (N : ℕ) (ε : ℝ) := root N * L N^slack ε

theorem enough {ε : ℝ} (hε : 0 < ε) (K M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℕ, (4:ℝ)^t ≤ M*ell N →
      cost t * (2*SmoothStock.budget N K) ≤ target N ε := by
  have hs : 0 < slack ε / 2 := half_pos (room hε).1
  filter_upwards [boost_price hs M,slow hs (2*(2048+K^2)),grow.eventually (eventually_gt_atTop 1)]
    with N hc he hl
  intro t ht
  have hl' : 0 < L N := by linarith
  have hh : 0 < ell N := log_pos hl
  have hp : 0 ≤ root N := by unfold root; positivity
  have h := mul_le_mul (hc t ht) he (by positivity) (by positivity)
  rw [← Real.rpow_add hl',add_halves] at h
  unfold SmoothStock.budget SmoothStock.rate target
  linarith only [mul_le_mul_of_nonneg_left h hp]


theorem conditions : ∀ᶠ N : ℕ in atTop, 100000*L N ≤ root N ∧ 320000000000*ell N ≤ L N := by
  filter_upwards [power 1 100000,logpower 1 320000000000] with N h h'
  simpa only [pow_one] using And.intro h h'

theorem rules {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, root N/100 ≤ target N ε ∧ 21*target N ε ≤ tolerance ε N ∧
      target N ε ≤ allowance N 0 ε ∧ root N ≤ target N ε := by
  obtain ⟨hs,_,ht⟩ := room hε
  filter_upwards [slow hs 21,grow₂.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop 1)] with N hh he hl
  have hp : 0 < L N := by linarith
  have hr : 0 ≤ root N := Real.sqrt_nonneg _
  have hv : root N ≤ target N ε := le_mul_of_one_le_right hr (one_le_rpow hl hs.le)
  refine ⟨by linarith,?_,?_,hv⟩
  · have ha : 21*L N^slack ε ≤ L N^ε :=
      (mul_le_mul_of_nonneg_right (show 21 ≤ L N^slack ε by linarith)
        (by positivity : 0 ≤ L N^slack ε)).trans ((rpow_add hp _ _).symm.le.trans
          (rpow_le_rpow_of_exponent_le hl ht))
    change 21*(root N*L N^slack ε) ≤ root N*L N^ε
    linarith only [mul_le_mul_of_nonneg_left ha hr]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hr (one_le_pow₀ hl)) (by positivity)

theorem background {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, 0 ≤ SmoothStock.budget N K ∧
      2*SmoothStock.budget N K ≤ target N ε ∧ 0 ≤ target N ε ∧
      6*8589934592*target N ε ≤ MaskCapacity.base N ∧ 8192*L N^2*target N ε ≤ volume N ∧
      6*8589934592*target N ε*L N^2 ≤ volume N := by
  filter_upwards [enough hε K 1,rules hε,FineScale.background 0 hε K,negligible 0 hε,
    grow₂.eventually (eventually_ge_atTop 1)] with N ha hb hc hd he
  have hr : 0 ≤ root N := Real.sqrt_nonneg _
  have hv := ha 0 (by simpa using he)
  rw [show cost 0 = 1 by norm_num [cost],one_mul] at hv
  refine ⟨?_,hv,hr.trans hb.2.2.2,?_,?_,?_⟩
  · have ht : 0 < ell N := by linarith
    unfold SmoothStock.budget SmoothStock.rate
    positivity
  · linarith only [hc.2.2.2.1,hb.2.2.1]
  · exact (mul_le_mul_of_nonneg_left hb.2.2.1 (by positivity)).trans hc.2.2.2.2
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.2.2.1 (by norm_num))
    (sq_nonneg (L N))).trans hd

theorem flexible {N : ℕ} {C H E : ℝ} {U : ℕ → Prop} {A D : Finset ℕ}
    {g : ℕ → Prop} {u : ℕ → ℝ} {v : ℝ}
    (hn : 1 ≤ (N:ℝ)) (hl : 2 ≤ L N)
    (hg : 100000*L N ≤ root N) (hsmall : 320000000000*ell N ≤ L N)
    (hcap : A.card*L N^2 ≤ 16*ell N*N)
    (h : Supply N U E A D) (ha' : ∀ n ∈ A, productBox N n)
    (hd' : ∀ n ∈ D, primeBox N n)
    (hu : ∀ n, u n ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hsupp : ∀ n : ℕ, 2*n ≤ N → u n ≠ 0 → ¬(N-n).Prime ∧ g n)
    (hclose : close (root N) (H) A D u (fun n => u n*v))
    (hr : ((representations N).card:ℝ) ≤ H)
    (hm : 6*H ≤ mass A u)
    (he : root N/100 ≤ H)
    (ht : 21*H ≤ tolerance C N) :
    ∃ S T, Shape N S T ∧ Tests C N S T ∧ placed N g S T ∧
      mass A u / 2 ≤ (S.card:ℝ) := by
  have hv' (n : ℕ) : u n*v ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hu n).1 hv.1,(mul_le_of_le_one_right (hu n).1 hv.2).trans (hu n).2⟩
  have hsafe (n : ℕ) (h' : n ∈ A) (h₀ : u n ≠ 0) : RoundRepair.safe N n := by
    obtain ⟨h₁,h₂,h₃⟩ := h.products n h'
    exact ⟨h₁,h₂,h₃,(hsupp n h₂.le h₀).1⟩
  obtain ⟨S,T,hs,hS,hR,hT,hy,hh⟩ := SmallRound.supported hn hl hg hsmall
    hcap h.primes hu hv' hsafe he hr hm hclose
  refine ⟨S,T,hs,fun q _ χ hq => (hh q χ hq).trans ht,⟨hR,?_,?_⟩,hy⟩
  · intro n h'
    rcases mem_union.mp (hS h') with h'|h'
    · obtain ⟨hD,hw⟩ := mem_filter.mp h'
      exact Or.inr ⟨hd' n hD,hsupp n (hd' n hD).2 (left_ne_zero_of_mul hw)⟩
    exact Or.inl h'
  · intro n h'
    obtain ⟨hA,hw⟩ := mem_filter.mp (hT h')
    exact ⟨ha' n hA,hsupp n (h.products n hA).2.1.le hw⟩

end
end SmoothTransfer
