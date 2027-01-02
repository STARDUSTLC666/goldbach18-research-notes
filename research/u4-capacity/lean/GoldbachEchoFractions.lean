import GoldbachPrismCover

/-!
# Reduced denominators in a complete additive Fourier sum
-/

namespace EchoFractions
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open OAI.Ostmann OAI.Ostmann.Supply

def phase (q h x : ℕ) := sieveAdditivePhase q h x

def index (t : ℕ) := t.divisors.sigma reducedNumerators

def slot (t : ℕ) (i : Σ _ : ℕ, ℕ) : ℕ := i.2*(t/i.1)

variable {t q h : ℕ}

theorem size (t : ℕ) : (index t).card = t := by
  rw [index,card_sigma]
  exact (sum_congr rfl (fun q _ => PrismEvents.size q)).trans (Nat.sum_totient _)

theorem below (ht : 0 < t) (hq : q ∈ t.divisors) (hh : h ∈ reducedNumerators q) :
    h*(t/q) < t := by
  have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hq).1
  have hp : 0 < t/q := Nat.div_pos (Nat.le_of_dvd ht (Nat.mem_divisors.mp hq).1)
    (Nat.pos_of_mem_divisors hq)
  exact (Nat.mul_lt_mul_of_pos_right (mem_range.mp (mem_filter.mp hh).1) hp).trans_eq he

theorem inject (ht : 0 < t) : Set.InjOn (slot t) ↑(index t) := by
  rintro ⟨q,h⟩ hu ⟨r,k⟩ hv he
  obtain ⟨hq,hh⟩ := mem_sigma.mp hu
  obtain ⟨hr,hk⟩ := mem_sigma.mp hv
  change h*(t/q) = k*(t/r) at he
  have hx : h*r = k*q := by
    apply Nat.eq_of_mul_eq_mul_right ht
    calc
      h*r*t = h*r*(q*(t/q)) := by rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hq).1]
      _ = h*(t/q)*(q*r) := by ring
      _ = k*(t/r)*(q*r) := by rw [he]
      _ = k*q*(r*(t/r)) := by ring
      _ = k*q*t := by rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hr).1]
  obtain ⟨rfl,rfl⟩ := reduced_fraction_cross_injective q r h k
    (Nat.pos_of_mem_divisors hq) (Nat.pos_of_mem_divisors hr)
    (mem_filter.mp hh).2 (mem_filter.mp hk).2 hx
  rfl

theorem slots (ht : 0 < t) : (index t).image (slot t) = Finset.range t := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
  · rintro ⟨q,h⟩ hh
    obtain ⟨hq,hh⟩ := mem_sigma.mp hh
    exact mem_range.mpr (below ht hq hh)
  rw [card_image_of_injOn (inject ht),size,card_range]

theorem phase_eq [NeZero t] (hh : h < t) (x : ℕ) :
    phase t h x = ZMod.stdAddChar ((h:ZMod t)*(x:ZMod t)) := by
  rw [stdAddChar_mul_nat_eq_exp,ZMod.val_natCast,Nat.mod_eq_of_lt hh,phase,sieveAdditivePhase]
  congr 1
  push_cast
  ring

theorem lift [NeZero t] (hq : q ∈ t.divisors) (hh : h ∈ reducedNumerators q) (x : ℕ) :
    phase q h x = ZMod.stdAddChar (((h*(t/q):ℕ):ZMod t)*(x:ZMod t)) := by
  have ht := NeZero.pos t
  have hp := Nat.pos_of_mem_divisors hq
  have he : (q:ℂ)*((t/q:ℕ):ℂ) = (t:ℂ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hq).1
  rw [← phase_eq (below ht hq hh),phase,phase,sieveAdditivePhase,sieveAdditivePhase]
  congr 1
  push_cast
  have hq0 : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have ht0 : (t:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hh' : (x:ℂ)*h/q = (x:ℂ)*(h*((t/q:ℕ):ℂ))/t := by
    rw [div_eq_div_iff hq0 ht0]
    linear_combination -(x:ℂ)*h*he
  rw [hh']

def kernel (q x y a : ℕ) : ℂ := ∑ h ∈ reducedNumerators q,
  phase q h x * phase q h y * conj (phase q h a)

theorem full (ht : 0 < t) (x y a : ℕ) :
    ∑ q ∈ t.divisors, kernel q x y a =
      if x+y ≡ a [MOD t] then (t:ℂ) else 0 := by
  have : NeZero t := ⟨ht.ne'⟩
  let f := fun k : ZMod t => ZMod.stdAddChar (((x:ZMod t)+(y:ZMod t)-(a:ZMod t))*k)
  have hsum : (∑ q ∈ t.divisors, kernel q x y a) = ∑ k : ZMod t, f k := by
    have hr : (∑ k : ZMod t, f k) = ∑ n ∈ Finset.range t, f n := by
      apply sum_bij (fun k _ => k.val)
      · intro k _
        exact mem_range.mpr (ZMod.val_lt k)
      · exact fun _ _ _ _ he => ZMod.val_injective t he
      · intro n hn
        exact ⟨n,mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hn)]⟩
      · intro k _
        rw [ZMod.natCast_zmod_val]
    rw [hr,← slots ht,sum_image (inject ht),index,sum_sigma]
    refine sum_congr rfl fun q hq => sum_congr rfl fun h hh => ?_
    simp only [slot,f,lift hq hh,← WaveFourier.negative,← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hsum,show (∑ k, f k) = _ from WaveFourier.orthogonal ((x:ZMod t)+(y:ZMod t)-(a:ZMod t))]
  simp only [sub_eq_zero,← Nat.cast_add,ZMod.natCast_eq_natCast_iff]

end
end EchoFractions
