import GoldbachEchoClean

/-!
# A uniform upper bound at the popular even sums
-/

namespace EchoSieve
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FreeTarget FreeMain PrimeFamilies ClassParameters FactorLoss MaskCapacity
  EchoShape EchoOffsets EchoSpread EchoClean
open MarkedUniform (levelZ)
open PrismScale

def rule {y : ℕ} (he : Even y) : Rule :=
  ⟨fun _ => 0,fun _ => y,(Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp he)).symm⟩

def limit (C : ℝ) := 48*FreeMain.coeff C + 37

variable {C : ℝ} {N y : ℕ} {D A : Finset ℕ}

theorem euler_bound :
    ∀ᶠ N : ℕ in atTop, ∀ y : ℕ, 1 ≤ y → y < 2*N → ∀ he : Even y,
      (rule he).cost N ≤ 48*log (log N) := by
  filter_upwards [TwistLevels.grow.eventually logsum_le,ProfileSquares.asymptotics,
    eventually_ge_atTop 2] with N hw h hn
  intro y hy hy' he
  have hb : (rule he).cost N ≤ P y := by
    apply ClassParameters.mono (PrimeFamilies.good.factors y)
    intro p hp
    obtain ⟨hp,hh⟩ := mem_filter.mp hp
    have ht : 0 ≡ y [MOD p] := hh
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hp).2,
      Nat.modEq_zero_iff_dvd.mp ht.symm,by omega⟩
  have hl := zero_lt_one.trans_le h.2.1
  have ht : (y:ℝ) ≤ (N:ℝ)^2 := by
    exact_mod_cast hy'.le.trans (show 2*N ≤ N^2 by nlinarith)
  have hu := Real.log_le_log (Nat.cast_pos.mpr hy) ht
  rw [Real.log_pow,Nat.cast_ofNat] at hu
  have hh := (div_le_iff₀ hl).mpr hu
  change W (primes (log N)) ≤ 3*log (log N) at hw
  refine hb.trans ?_
  unfold P
  linarith only [LogWindow.euler (PrimeFamilies.good.factors y),split_bound hy hl,hw,hh,h.2.2.1]

theorem compare (h : PrismScale.Ready C N) (hz : levelZ N ≤ PrismScale.cutoff N)
    (he : Even y) :
    (retained C N D A y).card ≤
      (FreeSieve.kept N 1 A (range 1) (fun _ => rule he)).card := by
  apply card_le_card_of_injOn (fun z : ℕ × ℕ => z.1)
  · intro z hz'
    obtain ⟨hz',ha,hx⟩ := mem_filter.mp hz'
    obtain ⟨hz',hy⟩ := mem_filter.mp hz'
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz'
    refine mem_filter.mpr ⟨h₁,by simp [Nat.mod_one],?_⟩
    rw [Nat.div_one]
    intro p hp
    obtain ⟨hp',hpr⟩ := Nat.mem_primesLE.mp hp
    have hu := clean h (D:=D) (mem_union_right _ h₁) ha p hpr (hp'.trans hz)
    have hv := clean h h₂ hx p hpr (hp'.trans hz)
    refine ⟨fun hh => hu (Nat.modEq_zero_iff_dvd.mp hh),?_⟩
    intro hh
    change z.1 ≡ y [MOD p] at hh
    rw [← hy] at hh
    exact hv (by simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right z.1 z.2)).mp hh)
  intro z hz w hw he'
  change z.1 = w.1 at he'
  have ha := (mem_filter.mp (mem_filter.mp hz).1).2.trans
    (mem_filter.mp (mem_filter.mp hw).1).2.symm
  rw [he'] at ha
  exact Prod.ext he' (Nat.add_left_cancel ha)

theorem survives (h : PrismScale.Ready C N) (hb : EchoBand.Ready N)
    (hk : 4096 * scale N < D.card) (hy : y ∈ popular N D A)
    (ho : ((omitSet C N A).card:ℝ) ≤ 13*tail N) :
    (retained C N D A y).Nonempty := by
  have hc := (witness hb hy).2.2.1
  have hm : tail N * log N ≤ scale N := by
    have hn := h.nat
    have hl := zero_lt_one.trans_le h.log1
    unfold tail scale
    field_simp
    exact one_le_pow₀ h.twice
  by_contra hn
  have hh := EchoClean.loss C N D A y
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero] at hh
  have hw : count N D A y ≤ 26*tail N := by linarith only [hh,ho]
  linarith only [mul_le_mul_of_nonneg_left hw hb.hl.le,hc,hm,hk,h.signs.2.2]

theorem uniform (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A, Shape N D A → Tests C N D A →
      4096*scale N < D.card → ∀ y ∈ popular N D A,
      1 ≤ y ∧ Even y ∧ count N D A y ≤ limit C * scale N := by
  filter_upwards [FreeSieve.capacity hc,PrismScale.ready hc,EchoBand.ready,ClassParameters.levels,
    euler_bound,EchoClean.size hc] with N hcap h hb hz he hu
  intro D A hs ht hk y hy
  have hl := zero_lt_one.trans_le h.log1
  have hL := le_self_pow₀ h.log1 (by decide : (5:ℕ) ≠ 0)
  have hp : 2 ≤ ProfileDivisors.level N :=
    Nat.cast_le (α:=ℝ) |>.mp (by push_cast;linarith only [h.big,hL,hz.2.2.1])
  have hx := le_self_pow₀ h.pos (by decide : (4:ℕ) ≠ 0)
  have hq : levelZ N ≤ PrismScale.cutoff N :=
    ((le_self_pow₀ hz.1 (by decide : (2:ℕ) ≠ 0)).trans hz.2.1).trans hx
  have ho := hu D A hs ht
  have hv := survives h hb hk hy ho
  have hy' : 1 ≤ y := by
    obtain ⟨z,hz⟩ := hv
    obtain ⟨hm,hy⟩ := mem_filter.mp (mem_filter.mp hz).1
    have h₁ := (hs.2.1 _ (mem_product.mp hm).1).1
    omega
  have hye := EchoClean.even h (hp.trans hx) hv
  refine ⟨hy',hye,?_⟩
  have ha := hcap 1 le_rfl (one_le_pow₀ h.pos) D A hs ht A
    (Or.inr (Subset.refl _)) (range 1) (Subset.refl _) (fun _ => rule hye)
  rw [sum_range_one,charge,Nat.cast_one,div_one] at ha
  have hd := (Nat.cast_le (α:=ℝ) |>.mpr (compare (D:=D) (A:=A) h hq hye)).trans ha
  have hw := mul_le_mul_of_nonneg_left (he y hy' (witness hb hy).1 hye)
    (mul_nonneg (FreeMain.coeff_pos hc).le (base_nonneg h.log1))
  have hloss : FreeMain.loss N = 11 * tail N := by unfold FreeMain.loss tail;ring
  have hs' : tail N ≤ scale N := by linarith only [h.cancel.2,h.signs.1]
  have heq : FreeMain.coeff C * base N * (48*log (log N)) =
      48*FreeMain.coeff C * scale N := by rw [← base_scale]; ring
  rw [heq] at hw
  unfold limit
  linarith only [hd,hw,hloss,hs',ho,EchoClean.loss C N D A y]

end
end EchoSieve
