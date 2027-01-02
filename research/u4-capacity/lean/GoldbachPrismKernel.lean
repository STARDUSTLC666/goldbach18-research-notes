import GoldbachPrismMoment

/-!
# What the sum over all divisors measures

Expanding a local product gives ordinary collisions at a squarefree modulus.
This makes the estimate applicable to arbitrary unions of residue classes.
-/

namespace PrismKernel
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open OAI.Ostmann.Supply OAI.Ostmann.Supply.CompletionCounting

open PrismSpectrum PrismLift PrismMass PrimeFamilies

def atom (p a b : ℕ) : ℝ :=
  (if a ≡ b [MOD p] then ((p-1:ℕ):ℝ) else 0) - 1

def ram (d a b : ℕ) := ∏ p ∈ d.primeFactors, atom p a b
def collisions (U : Finset ℕ) (t : ℕ) : ℝ :=
  ∑ a ∈ U, ∑ b ∈ U, if a ≡ b [MOD t] then (1:ℝ) else 0
def excess (U : Finset ℕ) (t : ℕ) := ∑ d ∈ t.divisors.erase 1, block U d

variable {a b p t d Q : ℕ} {U : Finset ℕ}

theorem tot (ht : Squarefree t) : t.totient = ∏ p ∈ t.primeFactors, (p-1) := by
  have he := Nat.totient_mul_prod_primeFactors t
  rw [Nat.prod_primeFactors_of_squarefree ht,mul_comm t.totient] at he
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ht.ne_zero) he

theorem one_factor (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    (atom p a b:ℂ) = ((p-1:ℕ):ℂ)*centeredInner unitSet p a b := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hx : (a:ZMod p) ∈ unitSet p := (PrismMass.mem _).mpr
    (by rwa [Ne,ZMod.natCast_eq_zero_iff])
  have hy : (b:ZMod p) ∈ unitSet p := (PrismMass.mem _).mpr
    (by rwa [Ne,ZMod.natCast_eq_zero_iff])
  have hcard : (unitSet p).card = p-1 := by simp [unitSet,hp.ne_zero,card_erase_of_mem,ZMod.card]
  have hn : ((p-1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt hp.one_lt)
  rw [centeredInner_eq,centeredProjection_gram _ _ _ hx hy,hcard,mul_sub,mul_inv_cancel₀ hn]
  by_cases h : a ≡ b [MOD p] <;> simp [atom,ZMod.natCast_eq_natCast_iff,h]

theorem gram (hd : Squarefree d) (hq : d ≤ Q) (hu : clean Q U) :
    block U d = ∑ a ∈ U, ∑ b ∈ U, ram d a b := by
  have ha (a : ℕ) (h₁ : a ∈ U) (p : ℕ) (hp : p ∈ d.primeFactors) : ¬p ∣ a :=
    hu a h₁ p (Nat.prime_of_mem_primeFactors hp)
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) (Nat.mem_primeFactors.mp hp).2.1).trans hq)
  apply Complex.ofReal_injective
  have he (w : Words d) : ((‖∑ a ∈ U, phase (t:=d) w a‖^2:ℝ):ℂ) =
      ∑ a ∈ U, ∑ b ∈ U, conj (phase (t:=d) w a) * phase (t:=d) w b := by
    rw [Complex.ofReal_pow,← Complex.conj_mul',map_sum,sum_mul]
    simp only [mul_sum]
  rw [block,Complex.ofReal_sum,Complex.ofReal_sum]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun a h₁ => ?_
  rw [sum_comm,Complex.ofReal_sum]
  refine sum_congr rfl fun b h₂ => ?_
  rw [PrismSpectrum.product hd (ha a h₁) (ha b h₂),tot hd,Nat.cast_prod,← prod_mul_distrib,
    ram,Complex.ofReal_prod]
  exact prod_congr rfl fun p hp =>
    (one_factor (Nat.prime_of_mem_primeFactors hp) (ha a h₁ p hp) (ha b h₂ p hp)).symm

theorem recover_le (ht : Squarefree t) (hab : a ≤ b)
    (h : ∀ p ∈ t.primeFactors, a ≡ b [MOD p]) : a ≡ b [MOD t] := by
  rcases hab.eq_or_lt with he|he
  · rw [he]
  rw [Nat.modEq_iff_dvd' hab,PrimeFamilies.dvd_value ht (Nat.sub_pos_of_lt he).ne']
  exact fun p hp => Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
    (Nat.modEq_iff_dvd' hab).mp (h p hp),(Nat.sub_pos_of_lt he).ne'⟩

theorem kernel (ht : Squarefree t) (a b : ℕ) :
    ∑ d ∈ t.divisors, ram d a b = if a ≡ b [MOD t] then (t.totient:ℝ) else 0 := by
  have he : ∑ d ∈ t.divisors, ram d a b =
      ∏ p ∈ t.primeFactors, (1+atom p a b) := by
    rw [sum_divisors_eq_powerset ht,prod_one_add]
    refine sum_congr rfl fun s hs => ?_
    have hg := (good.factors t).sub (mem_powerset.mp hs)
    change ram (value s) a b = _
    rw [ram,hg.pf]
  rw [he]
  split
  · rename_i h
    rw [tot ht,Nat.cast_prod]
    refine prod_congr rfl fun p hp => ?_
    have hh := h.of_dvd (Nat.dvd_of_mem_primeFactors hp)
    rw [atom,ite_eq_left hh]
    ring
  rename_i h
  obtain ⟨p,hp,hn⟩ : ∃ p ∈ t.primeFactors, ¬ a ≡ b [MOD p] := by
    by_contra! hf
    apply h
    rcases le_total a b with hl|hl
    · exact recover_le ht hl hf
    exact (recover_le ht hl (fun p hp => (hf p hp).symm)).symm
  exact prod_eq_zero hp (by simp [atom,hn])

theorem variance (ht : Squarefree t) (hq : t ≤ Q) (hu : clean Q U) :
    excess U t + (U.card:ℝ)^2 = (t.totient:ℝ) * collisions U t := by
  have h₁ : block U 1 = (U.card:ℝ)^2 := by
    rw [gram squarefree_one ((Nat.pos_of_ne_zero ht.ne_zero).trans_le hq) hu]
    simp [ram,sq]
  rw [excess,← h₁,sum_erase_add _ _ (Nat.mem_divisors.mpr ⟨one_dvd t,ht.ne_zero⟩)]
  rw [sum_congr rfl (fun d hd => gram (ht.squarefree_of_dvd (Nat.mem_divisors.mp hd).1)
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero ht.ne_zero) (Nat.mem_divisors.mp hd).1).trans hq) hu)]
  rw [sum_comm,collisions,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun b _ => by rw [kernel ht];split <;> simp

end
end PrismKernel
