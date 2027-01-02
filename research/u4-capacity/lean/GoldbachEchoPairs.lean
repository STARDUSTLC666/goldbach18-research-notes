import GoldbachEchoFractions
import GoldbachEchoSelect

/-!
# A shifted convolution and its primitive additive frequencies
-/

namespace EchoPairs
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open EchoFractions EchoSelect PrismRows OAI.Ostmann

def sums (U V : Finset ℕ) (t a : ℕ) :=
  (U ×ˢ V).filter fun z => z.1 + z.2 ≡ a [MOD t]

def scaled (U V : Finset ℕ) (t a : ℕ) : ℝ := t * ((sums U V t a).card:ℝ)

def fourier (U : Finset ℕ) (q h : ℕ) := ∑ x ∈ U, phase q h x
def part (U V : Finset ℕ) (q a : ℕ) := ∑ h ∈ reducedNumerators q,
  fourier U q h * fourier V q h * conj (phase q h a)

def mass (U : Finset ℕ) (m t : ℕ) := ∑ d ∈ rest m t, energy U d

variable {t q : ℕ}

theorem base (U V : Finset ℕ) (a : ℕ) :
    scaled U V 1 a = (U.card:ℝ)*V.card := by
  have hh : sums U V 1 a = U ×ˢ V := by
    exact filter_eq_self.mpr fun _ _ => by simp only [Nat.ModEq,Nat.mod_one]
  rw [scaled,hh,card_product,Nat.cast_one,one_mul,Nat.cast_mul]

theorem formula (U : Finset ℕ) (hq : 0 < q) :
    energy U q = ∑ h ∈ reducedNumerators q, ‖fourier U q h‖^2 := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [PrismRows.formula]
  refine sum_bij (fun u _ => (u:ZMod q).val) ?_ ?_ ?_ ?_
  · intro u _
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),?_⟩
    rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    exact u.isUnit
  · exact fun _ _ _ _ he => Units.ext (ZMod.val_injective q he)
  · intro h hh
    obtain ⟨hl,hc⟩ := mem_filter.mp hh
    exact ⟨ZMod.unitOfCoprime h hc,mem_univ _,by
      rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hl)]⟩
  intro u _
  simp only [fourier,phase_eq (ZMod.val_lt (u:ZMod q)),ZMod.natCast_zmod_val,freq]

theorem product (U V : Finset ℕ) (q a : ℕ) :
    part U V q a = ∑ z ∈ U ×ˢ V, kernel q z.1 z.2 a := by
  rw [sum_product]
  unfold part fourier kernel
  have he (h : ℕ) : (∑ x ∈ U, phase q h x) * (∑ y ∈ V, phase q h y) * conj (phase q h a) =
      ∑ x ∈ U, ∑ y ∈ V, phase q h x * phase q h y * conj (phase q h a) := by
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun _ _ => ?_
    rw [mul_sum,sum_mul]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]

theorem expansion (U V : Finset ℕ) (ht : 0 < t) (a : ℕ) :
    (scaled U V t a:ℂ) = ∑ q ∈ t.divisors, part U V q a := by
  simp_rw [product U V]
  rw [sum_comm]
  simp only [full ht,← sum_filter,sum_const,nsmul_eq_mul]
  unfold scaled sums
  push_cast
  ring

theorem single (U V : Finset ℕ) (hq : 0 < q) (a : ℕ) :
    ‖part U V q a‖ ^ 2 ≤ energy U q * energy V q := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [formula U hq,formula V hq,part]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => sq_nonneg _)
    (fun _ _ => sq_nonneg _)
  intro h hh
  rw [norm_mul,norm_mul,RCLike.norm_conj,phase_eq (mem_range.mp (mem_filter.mp hh).1),
    WaveFourier.modulus,mul_one,mul_pow]

theorem split (ht : 0 < t) (m : ℕ) :
    t.divisors.filter (fun d => d ∣ m) = (t.gcd m).divisors := by
  have hg := Nat.gcd_pos_of_pos_left m ht
  ext d
  simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,hg.ne'⟩,fun h => ⟨⟨h.1.1,ht.ne'⟩,h.1.2⟩⟩

theorem difference (U V : Finset ℕ) (ht : 0 < t) (m a : ℕ) :
    ((scaled U V t a - scaled U V (t.gcd m) a:ℝ):ℂ) =
      ∑ d ∈ rest m t, part U V d a := by
  rw [Complex.ofReal_sub,expansion U V ht,expansion U V (Nat.gcd_pos_of_pos_left m ht),
    ← split ht m,sub_eq_iff_eq_add,add_comm]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem bound (U V : Finset ℕ) (ht : 0 < t) (m a : ℕ) :
    (scaled U V t a - scaled U V (t.gcd m) a)^2 ≤ mass U m t * mass V m t := by
  rw [← sq_abs,← Real.norm_eq_abs,← Complex.norm_real,difference U V ht m a]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => PrismRows.nonneg _ _)
    (fun _ _ => PrismRows.nonneg _ _) fun _ hd =>
      single U V (Nat.pos_of_mem_divisors (mem_filter.mp hd).1) a

end
end EchoPairs
