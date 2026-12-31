import GoldbachDeficitCertificate

/-!
# All residue classes of a base modulus, including nonunits at the full allowed level
-/

namespace DeficitNonunit
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitRow DeficitRate DeficitMoment

theorem single {C : ℝ} {N m r : ℕ} {D A U : Finset ℕ}
    (hs : Shape N D A) (ht : Tests C N D A) (hU : U ⊆ D ∨ U ⊆ A)
    (hm : 1 ≤ m) (hx : (m:ℝ) ≤ sqrt N) (hr : ¬m.Coprime r) :
    ((fiber m r U).card:ℝ) ≤ tolerance C N + 1 := by
  obtain ⟨p,hp,hpm,hpr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hr
  have hle : (p:ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_of_dvd hm hpm)
  have hsub := nonunit_subset hpr hpm U
  rcases hU with hU|hU
  · have hd : fiber m r U ⊆ {p} := by
      intro d hd
      obtain ⟨h₁,h₂⟩ := mem_filter.mp (hsub hd)
      exact mem_singleton.mpr (((hs.1 d (hU h₁)).1.eq_one_or_self_of_dvd _ h₂).resolve_left
        hp.ne_one).symm
    have : NeZero p := ⟨hp.ne_zero⟩
    have hB := (norm_nonneg _).trans (ht p 1 (hle.trans hx))
    have hu : ((fiber m r U).card:ℝ) ≤ 1 := by
      exact_mod_cast (card_le_card hd).trans_eq (card_singleton _)
    linarith
  exact (Nat.cast_le.mpr (card_le_card (hsub.trans (filter_subset_filter _ hU)))).trans
    (prime_fiber hp (hle.trans hx) (fun d hd => (hs.1 d hd).1) hs.2.2.1 (pass ht))

theorem budget {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ m, permitted N m →
      (m:ℝ) ≤ sqrt N ∧ m * (tolerance C N + 1) ≤ 2 * SliceTail.err N := by
  filter_upwards [ClassParameters.levels,ProfileSquares.asymptotics,SliceTail.overhead hc]
    with N h hv ho
  intro m hm
  have h₀ : (1:ℝ) ≤ level N := by exact_mod_cast (one_le_pow₀ h.1).trans h.2.1
  have hx : (m:ℝ) ≤ (level N:ℝ)^2 := by exact_mod_cast hm.2.1
  have hp := zero_lt_one.trans_le hv.2.1
  have h₁ : 0 ≤ tolerance C N + 1 := by unfold tolerance; positivity
  exact ⟨(hx.trans (pow_le_pow_right₀ h₀ (by decide : 2 ≤ 8))).trans (level_power hv.1),
    (mul_le_mul_of_nonneg_right (hx.trans (pow_le_pow_right₀ h₀ (by decide : 2 ≤ 6))) h₁).trans ho⟩

def units (m : ℕ) := (range m).filter fun r => m.Coprime r

theorem total {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → ∀ m, permitted N m →
      ∑ r ∈ range m \ units m, ((fiber m r U).card:ℝ) * score N m (fiber m r U) ≤
        2 * log N * SliceTail.err N := by
  filter_upwards [budget hc,ProfileSquares.asymptotics] with N hh h
  intro D A hs ht U hU m hm
  obtain ⟨hx,hy⟩ := hh m hm
  have hl := zero_lt_one.trans_le h.2.1
  have hp : 0 ≤ tolerance C N + 1 := by unfold tolerance; positivity
  have hi : range m \ units m ⊆ range m := sdiff_subset
  have hk (r : ℕ) (hr : r ∈ range m \ units m) : ¬m.Coprime r :=
    fun he => (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨hi hr,he⟩)
  refine (sum_le_sum fun r hr => mul_le_mul (single hs ht hU hm.1 hx (hk r hr))
    (bounds h.2.1 m (fiber m r U)).2 (exp_pos _).le hp).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  have h₁ := (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hi).trans_eq (card_range m))) hp).trans hy
  exact (mul_le_mul_of_nonneg_right h₁ hl.le).trans_eq (by ring)

end
end DeficitNonunit
