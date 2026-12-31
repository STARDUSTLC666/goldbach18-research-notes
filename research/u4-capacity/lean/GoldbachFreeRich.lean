import GoldbachFreeComplete

/-!
# Many primes with a quantitative lower bound in every reduced class
-/

namespace FreeRich
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open FreeCoverage FreeThreshold FreeComplete MaskCapacity FactorLoss PairedAsymptotic

def population (S : Finset ℕ) (p y : ℕ) := S.filter (fun n => n ≡ y [MOD p])

def abundant (w : ℕ → ℝ) (S : Finset ℕ) (p : ℕ) : Prop :=
  ∀ y : ℕ, ¬p ∣ y → w p < ((population S p y).card:ℝ)

def demand (N p : ℕ) :=
  base N * ((p:ℝ)-1)⁻¹ + scale N / log N * (log p / p)

theorem budget :
    ∀ᶠ N : ℕ in atTop, (∀ p ∈ N.primesLE, 0 ≤ demand N p) ∧
      (∑ p ∈ N.primesLE, demand N p) ≤ 5*scale N := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [PrimeCount.harmonic,ProfileSquares.asymptotics,
    (Real.tendsto_log_atTop.comp hl).eventually (eventually_ge_atTop (log 32 + 1)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually logsum_le] with N hh h hl' hw
  change log 32 + 1 ≤ log (log N) at hl'
  change W (PrimeBand.primes N) ≤ 3 * log N at hw
  rw [PrimeBand.primes,Nat.floor_natCast] at hw
  have hb := base_nonneg h.2.1
  have hf := MarkedUniform.scale_nonneg N
  have hx := zero_lt_one.trans_le h.2.1
  constructor
  · intro p hp
    have hp' : 1 < (p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    have := Real.log_natCast_nonneg p
    unfold demand
    positivity
  · simp only [demand,sum_add_distrib,← mul_sum]
    have h₁ := mul_le_mul_of_nonneg_left (hh.trans
      (show PrimeCount.ell N + (log 32 + 1) ≤ 2*log (log N) by
        unfold PrimeCount.ell; linarith only [hl'])) hb
    have h₂ := mul_le_mul_of_nonneg_left hw (div_nonneg hf hx.le)
    refine (add_le_add h₁ h₂).trans_eq ?_
    rw [show scale N / log N * (3 * log N) = 3 * scale N by field_simp,← base_scale]
    ring

theorem prune (N : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ N.primesLE, 0 ≤ w p) :
    ∃ T ⊆ S, (S.card:ℝ) ≤ T.card + ∑ p ∈ N.primesLE, w p ∧
      ∀ p ∈ N.primesLE, full T p → abundant w S p := by
  have hex (p : ℕ) : ∃ B : Finset ℕ, p ∈ N.primesLE →
      (B.card:ℝ) ≤ w p ∧ (¬abundant w S p → ¬full (S \ B) p) := by
    by_cases h : abundant w S p
    · exact ⟨∅,fun hp => ⟨by simpa using hw p hp,fun h' => False.elim (h' h)⟩⟩
    unfold abundant at h
    push Not at h
    obtain ⟨y,hy,hc⟩ := h
    refine ⟨population S p y,fun _ => ⟨hc,fun _ hf => ?_⟩⟩
    obtain ⟨n,hn,he⟩ := hf y hy
    exact (mem_sdiff.mp hn).2 (mem_filter.mpr ⟨(mem_sdiff.mp hn).1,he⟩)
  choose B hb using hex
  let V := N.primesLE.biUnion B
  let T := S \ V
  have hsub : T ⊆ S := sdiff_subset
  refine ⟨T,hsub,?_,?_⟩
  · have hv : S ⊆ T ∪ V := by
      intro n hn
      by_cases h : n ∈ V
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hn,h⟩)
    have h := (card_le_card hv).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le (s:=N.primesLE) (t:=B)) _))
    refine le_trans ?_ (add_le_add (le_refl (T.card:ℝ)) (sum_le_sum fun p hp => (hb p hp).1))
    exact_mod_cast h
  · intro p hp hf
    by_contra h
    apply (hb p hp).2 h
    intro y hy
    obtain ⟨n,hn,he⟩ := hf y hy
    obtain ⟨hn,hn'⟩ := mem_sdiff.mp hn
    exact ⟨n,mem_sdiff.mpr ⟨hn,fun h' => hn' (mem_biUnion.mpr ⟨p,hp,h'⟩)⟩,he⟩

def rich (N k : ℕ) (S : Finset ℕ) := window N k (abundant (demand N) S)

def bound (C : ℝ) (k : ℕ) := FreeThreshold.constant C (priceK k) + 5

theorem bound_pos {C : ℝ} (hc : 0 ≤ C) (k : ℕ) : 0 < bound C k :=
  by
    unfold bound
    linarith only [constant_pos hc (priceK_pos k).le]

theorem few {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ k : ℕ, ((rich N k S).card:ℝ) ≤ (log N)^k →
      (S.card:ℝ) ≤ bound C k * scale N := by
  filter_upwards [budget,low_cost,sharp hc,eventually_ge_atTop 1] with N hb hl hs hn
  intro he D A hd ht S hS k hk
  obtain ⟨T,hT,h₁,h₂⟩ := prune N S (demand N) hb.1
  have hu : window N k (full T) ⊆ rich N k S := by
    intro p hp
    obtain ⟨hp,hp',hnd,hf⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,hp',hnd,h₂ p (PrimeWindow.nested (cutoff_le hn) hp) hf⟩
  have hv := hl he k T ((Nat.cast_le.mpr (card_le_card hu)).trans hk)
  rw [bound,add_mul]
  exact h₁.trans (add_le_add (hs D A hd ht T (hT.trans hS) _ hv) hb.2)

theorem many {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ k : ℕ, bound C k * scale N < S.card →
      (log N)^k < ((rich N k S).card:ℝ) := by
  filter_upwards [few hc] with N h
  intro he D A hd ht S hS k hk
  exact lt_of_not_ge fun h' => hk.not_ge (h he D A hd ht S hS k h')

end
end FreeRich
