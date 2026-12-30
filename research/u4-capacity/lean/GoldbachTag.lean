import GoldbachDivisor
import GoldbachInverse

/-!
# Uniform price of one prime in the interval (log N, 32 log N]

The exact first and second powers use the divided sieve. The remaining
multiples of the cube are already sparse among all integers.
-/

namespace TagBound
open Finset Filter Real SemiprimeReduction SwapAveraging CharacterTransfer
  ClassBand ClassParameters ClassCapacity MarkedUniform MaskCapacity ProfileDivisors
  ProfileTransfer ReflectedCounts PairedAsymptotic SingleDivisor TwistLevels
open scoped Classical
noncomputable section

def bucket (C : ℝ) (N m : ℕ) (A : Finset ℕ) :=
  ClassBand.group C N (levelZ N) m N.primesLE A

theorem enter {C : ℝ} {N a p i : ℕ} {A : Finset ℕ}
    (ha : a ∈ balanced C N A) (han : a < N) (hp : p.Prime)
    (h₁ : 1 ≤ levelZ N) (h₂ : levelZ N^2 ≤ level N) (h₃ : (level N:ℝ) ≤ lower (C+1) N)
    (hd : p^i ∣ N-a) (hne : ¬ p^(i+1) ∣ N-a) :
    a ∈ bucket C N (p^i) A := by
  obtain ⟨u,hu⟩ := hd
  have hv (l : ℕ) (hl : l ∈ (levelZ N).primesLE) : ¬l ∣ a := by
    obtain ⟨hm,hpr⟩ := Nat.mem_primesLE.mp hl
    exact ClassProfile.avoids h₃ ha hpr ((hm.trans (le_self_pow₀ h₁ (by decide : 2 ≠ 0))).trans h₂)
  refine mem_filter.mpr ⟨ha,hv,u,by omega,?_⟩
  intro l hl hdu
  have hpr := (Nat.mem_primesLE.mp hl).2
  have hlu := Nat.le_of_dvd (show 0 < u by
    by_contra! he
    rw [show u=0 by omega,mul_zero] at hu
    omega) hdu
  have hut : u ≤ N-a := Nat.le_of_dvd (Nat.sub_pos_of_lt han) (hu.symm ▸ dvd_mul_left u (p^i))
  refine ⟨Nat.mem_primesLE.mpr ⟨hlu.trans (hut.trans (Nat.sub_le _ _)),hpr⟩,?_⟩
  intro hd
  have he := (hp.eq_one_or_self_of_dvd _ (hpr.dvd_of_dvd_pow hd)).resolve_left hpr.ne_one
  subst l
  exact hne (by rw [hu,pow_succ]; exact Nat.mul_dvd_mul_left _ hdu)

theorem partition {C : ℝ} {N p : ℕ} {A : Finset ℕ} (ha : ∀ a ∈ A, a < N)
    (hp : p.Prime) (h₁ : 1 ≤ levelZ N) (h₂ : levelZ N^2 ≤ level N)
    (h₃ : (level N:ℝ) ≤ lower (C+1) N) :
    atMod N p (balanced C N A) ⊆ bucket C N p A ∪ bucket C N (p^2) A ∪
      UniformSieve.cell N (p^3) (N % (p^3)) := by
  intro a h
  have hb := (mem_filter.mp h).1
  have hn := ha _ (mem_core.mp hb).1
  have hd := ((mem_at hn.le).mp h).2
  by_cases h₄ : p^2 ∣ N-a
  · by_cases h₅ : p^3 ∣ N-a
    · exact mem_union_right _ (UniformSieve.mem_cell.mpr ⟨hn,(Nat.modEq_iff_dvd' hn.le).mpr h₅⟩)
    exact mem_union_left _ (mem_union_right _ (enter hb hn hp h₁ h₂ h₃ h₄ h₅))
  have h' := enter (i:=1) hb hn hp h₁ h₂ h₃ (by simpa) h₄
  rw [pow_one] at h'
  exact mem_union_left _ (mem_union_left _ h')

theorem cost {C : ℝ} {N m : ℕ} {A : Finset ℕ} (hc : 0 ≤ C)
    (hl : 1 ≤ log N) (hm : log N ≤ m)
    (hh : ((bucket C N m A).card:ℝ) ≤ coeff C * base N * (32*log N) / m) :
    ((bucket C N m A).card:ℝ) ≤ 32*coeff C * base N := by
  have hv := base_nonneg hl
  have hp := coeff_pos hc
  refine hh.trans ((div_le_iff₀ (by linarith : (0:ℝ) < m)).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 32*coeff C*base N)]

theorem cube {N p : ℕ} (hp : p.Prime) (hl : 1 ≤ log N) (he : 1 ≤ log (log N))
    (hv : log N ≤ p) (hn : (log N)^3 ≤ (N:ℝ)) :
    ((UniformSieve.cell N (p^3) (N % (p^3))).card:ℝ) ≤ 2*base N := by
  have h := (UniformSieve.cell_bounds (N:=N) (Nat.mod_lt N (pow_pos hp.pos 3))).2
  rw [Nat.cast_pow] at h
  have hp' : 0 < log N := by linarith
  have hu := div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity : 0 < log N^3)
    (pow_le_pow_left₀ hp'.le hv 3)
  have hg : 1 ≤ (N:ℝ)/log N^3 := (one_le_div (by positivity)).mpr hn
  have hh : (N:ℝ)/log N^3 ≤ base N :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) he) (by positivity)
  linarith

def priceTag (C : ℝ) := 64*coeff C + 6

theorem positive {C : ℝ} (hc : 0 ≤ C) : 0 < priceTag C := by
  have := coeff_pos hc
  unfold priceTag
  positivity

theorem rates {N : ℕ} (hl : 1 ≤ log N) (he : 1 ≤ log (log N)) :
    unitError N ≤ base N := by
  have hp := zero_lt_one.trans_le hl
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg N)
    (by positivity : 0 < log N^3) (pow_le_pow_right₀ hl (by decide : 3 ≤ 5))).trans
      (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) he) (by positivity))

theorem limited {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ p : ℕ, p.Prime → L N < p → (p:ℝ) ≤ 32*L N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
        size N p D ≤ priceTag C*base N ∧ size N p A ≤ priceTag C*base N := by
  filter_upwards [exact_count hc,ClassParameters.levels,range_bound hc,ProfileSquares.asymptotics,payment hc,
    grow.eventually (eventually_ge_atTop 1024)] with N hv hx hr hn hpay hlarge
  intro he p hp hlo hup D A hs ht
  have hl := hn.2.1
  have hell := hn.2.2.1
  have hh := zero_lt_one.trans_le hl
  change 1024 ≤ log N at hlarge
  change (p:ℝ) ≤ 32*log N at hup
  change log N < p at hlo
  have hpm : p^2 ≤ level N := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_pow]
    refine ((pow_le_pow_left₀ (Nat.cast_nonneg p) hup 2).trans ?_).trans hx.2.2.1
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (show (32:ℝ)^2 ≤ log N by linarith)
      (sq_nonneg _)).trans (by rw [← pow_succ']; exact pow_le_pow_right₀ hl (by decide))
  have hpl := (le_self_pow₀ hp.pos (by decide : 2 ≠ 0)).trans hpm
  have hN : √N ≤ (N:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity,
    le_self_pow₀ (by exact_mod_cast hn.1) (by decide)⟩
  have hn' : (log N)^3 ≤ (N:ℝ) := (pow_le_pow_right₀ hl (by decide : 3 ≤ 5)).trans
    (hx.2.2.1.trans (hr.2.1.trans hN))
  have ha : ∀ a ∈ A, a < N := fun a h => (hs.2.1 a h).2.1
  have hb := partition ha hp hx.1 hx.2.1 hr.1
  have h₁ := cost hc hl hlo.le (hv he p hp.pos hpl A ha)
  have h₂ := cost hc hl (hlo.le.trans (Nat.cast_le.mpr (le_self_pow₀ hp.pos (by decide : 2 ≠ 0))))
    (hv he (p^2) (pow_pos hp.pos 2) hpm A ha)
  have h₃ := cube hp hl hell hlo.le hn'
  have h₄ : atMod N p A ⊆ atMod N p (balanced C N A) ∪ (A \ balanced C N A) := by
    intro a ha'
    obtain ⟨ham,heq⟩ := mem_filter.mp ha'
    by_cases hh' : a ∈ balanced C N A
    · exact mem_union_left _ (mem_filter.mpr ⟨hh',heq⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨ham,hh'⟩)
  have h₅ : size N p A ≤ size N p (balanced C N A) + ((A \ balanced C N A).card:ℝ) := by
    unfold size
    exact_mod_cast (card_le_card h₄).trans (card_union_le _ _)
  have h₆ : size N p (balanced C N A) ≤ ((bucket C N p A).card:ℝ) +
      ((bucket C N (p^2) A).card:ℝ) + (UniformSieve.cell N (p^3) (N % (p^3))).card := by
    unfold size
    exact_mod_cast (card_le_card hb).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have h₇ : size N p D - size N p A ≤ 2*unitError N := by
    have hg := discrepancy hs ht hp.pos ((Nat.cast_le.mpr hpl).trans hr.2.1) (Nat.mod_lt N hp.pos)
    have hx' : 1 ≤ (level N:ℝ) := by exact_mod_cast (show 1 ≤ level N from hp.pos.trans_le hpl)
    have ht' : 0 ≤ tolerance C N + 1 := by unfold tolerance; positivity
    exact (abs_le.mp hg).2.trans ((le_mul_of_one_le_left ht' (one_le_pow₀ hx')).trans hpay.1)
  have hu := rates hl hell
  have hy := hpay.2 D A hs ht
  unfold priceTag
  constructor <;> linarith only [h₁,h₂,h₃,h₅,h₆,h₇,hu,hy,base_nonneg hl]

end
end TagBound
