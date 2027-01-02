import GoldbachPrismLift

/-!
# The centered coordinates are products of nonprincipal local characters
-/

namespace PrismSpectrum
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open OAI.Ostmann.Supply OAI.Ostmann.Supply.CompletionCounting

open PrismMass PrismLift

def menu (p : ℕ) : Finset (DirichletCharacter ℂ p) :=
  if h : p = 0 then ∅ else
    letI : NeZero p := ⟨h⟩
    univ.erase 1

abbrev Words (t : ℕ) := ∀ p : t.primeFactors, ↥(menu p.val)

def phase {t : ℕ} (w : Words t) (a : ℕ) := ∏ p : t.primeFactors, (w p).val (a:ZMod p.val)
def block (U : Finset ℕ) (t : ℕ) :=
  ∑ w : Words t, ‖∑ a ∈ U, phase (t:=t) w a‖ ^ 2
def power (U : Finset ℕ) (R : ℕ) := ∑ t ∈ levels R, block U t

variable {R Q t p a b : ℕ} {U : Finset ℕ}

theorem channel (hp : p.Prime) (ha : ¬p ∣ a) (hb : ¬p ∣ b) :
    (∑ χ : ↥(menu p), conj (χ.val (a:ZMod p)) * χ.val (b:ZMod p)) =
      ((p-1:ℕ):ℂ)*centeredInner unitSet p a b := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h₁ := (hp.coprime_iff_not_dvd.mpr ha).symm
  have h₂ := (hp.coprime_iff_not_dvd.mpr hb).symm
  have ha' := (ZMod.isUnit_iff_coprime a p).mpr h₁
  have hb' := (ZMod.isUnit_iff_coprime b p).mpr h₂
  let g := fun χ : DirichletCharacter ℂ p => conj (χ (a:ZMod p)) * χ (b:ZMod p)
  have he : (∑ χ : ↥(menu p), g χ.val) + g 1 = ∑ χ, g χ := by
    rw [sum_coe_sort,menu,dite_eq_right hp.ne_zero]
    exact sum_erase_add _ _ (mem_univ _)
  have hsum : ∑ χ, g χ = if (a:ZMod p) = (b:ZMod p) then ((p-1:ℕ):ℂ) else 0 := by
    unfold g
    simp_rw [TraceReflection.inverse _ h₁]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha',Nat.totient_prime hp]
  have hunit : g 1 = 1 := by simp [g,MulChar.one_apply ha',MulChar.one_apply hb']
  rw [hsum,hunit] at he
  have ha'' : (a:ZMod p) ∈ unitSet p := (PrismMass.mem _).mpr
    (by rwa [Ne,ZMod.natCast_eq_zero_iff])
  have hb'' : (b:ZMod p) ∈ unitSet p := (PrismMass.mem _).mpr
    (by rwa [Ne,ZMod.natCast_eq_zero_iff])
  have hcard : (unitSet p).card = p-1 := by simp [unitSet,hp.ne_zero,card_erase_of_mem,ZMod.card]
  have hn : ((p-1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt hp.one_lt)
  rw [centeredInner_eq,centeredProjection_gram _ _ _ ha'' hb'',hcard,mul_sub,mul_inv_cancel₀ hn]
  change (∑ χ : ↥(menu p), g χ.val) = _
  rw [eq_sub_iff_add_eq,he]
  split <;> simp

theorem product (ht : Squarefree t) (ha : ∀ p ∈ t.primeFactors, ¬p ∣ a)
    (hb : ∀ p ∈ t.primeFactors, ¬p ∣ b) :
    (∑ w : Words t, conj (phase (t:=t) w a) * phase (t:=t) w b) =
      (t.totient:ℂ) * ∏ p ∈ t.primeFactors, centeredInner unitSet p a b := by
  have he := Nat.totient_mul_prod_primeFactors t
  rw [Nat.prod_primeFactors_of_squarefree ht,mul_comm t.totient] at he
  have hf := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ht.ne_zero) he
  simp only [phase,map_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun p : t.primeFactors => fun χ : ↥(menu p.val) =>
    conj (χ.val (a:ZMod p.val)) * χ.val (b:ZMod p.val))]
  rw [hf,Nat.cast_prod,← prod_mul_distrib,← prod_coe_sort t.primeFactors]
  exact prod_congr rfl (fun p _ => channel (Nat.prime_of_mem_primeFactors p.property)
    (ha _ p.property) (hb _ p.property))

theorem coordinate (ht : t ∈ levels R) (hr : R ≤ Q) (hu : clean Q U) :
    block U t = (U.card:ℝ)^2 * ((t.totient:ℝ) * centeredEnergy U unitSet t) := by
  obtain ⟨h,hs⟩ := mem_filter.mp ht
  have ha (a : ℕ) (h₁ : a ∈ U) (p : ℕ) (hp : p ∈ t.primeFactors) : ¬p ∣ a :=
    hu a h₁ p (Nat.prime_of_mem_primeFactors hp)
      ((Nat.le_of_dvd (mem_Icc.mp h).1 (Nat.mem_primeFactors.mp hp).2.1).trans
        ((mem_Icc.mp h).2.trans hr))
  rcases U.eq_empty_or_nonempty with hv|hv
  · simp [hv,block]
  have hx : (U.card:ℂ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hv
  apply Complex.ofReal_injective
  rw [block,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_natCast,centeredEnergy_eq_gram]
  have he (w : Words t) : ((‖∑ a ∈ U, phase (t:=t) w a‖^2:ℝ):ℂ) =
      ∑ a ∈ U, ∑ b ∈ U, conj (phase (t:=t) w a) * phase (t:=t) w b := by
    rw [Complex.ofReal_pow,← Complex.conj_mul',map_sum,sum_mul]
    simp only [mul_sum]
  have hc : (U.card:ℂ)^2 * ((t.totient:ℂ) * ((U.card:ℂ)⁻¹ ^ 2 *
      ∑ a ∈ U, ∑ b ∈ U, ∏ p ∈ t.primeFactors, centeredInner unitSet p a b)) =
      (t.totient:ℂ) * ∑ a ∈ U, ∑ b ∈ U, ∏ p ∈ t.primeFactors, centeredInner unitSet p a b := by
    field_simp
  rw [hc]
  simp_rw [he]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun a h₁ => ?_
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun b h₂ => product hs (ha _ h₁) (ha _ h₂)

theorem energy (hr : R ≤ Q) (hu : clean Q U) :
    power U R = (U.card:ℝ)^2 * PrismLift.load U R := by
  rw [power,PrismLift.load,mul_sum]
  exact sum_congr rfl fun _ ht => coordinate ht hr hu

end
end PrismSpectrum
