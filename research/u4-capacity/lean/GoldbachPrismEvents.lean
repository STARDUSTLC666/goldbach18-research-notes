import GoldbachPrismKernel

/-!
# Tables of arbitrary reduced residues at many moduli

The divisors greater than one are counted only once in a pairwise
coprime family. The same bound applies to every choice of residue sets.
-/

namespace PrismEvents
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open OAI.Ostmann.Supply OAI.Ostmann.Supply.CompletionCounting

open PrismKernel PrismSpectrum PrismLift

def units (t : ℕ) := (range t).filter (fun r => r.Coprime t)
def count (S : Finset ℕ) (t : ℕ) (B : Finset ℕ) : ℝ :=
  (S.filter fun x => x % t ∈ B).card
def delta (S : Finset ℕ) (t : ℕ) (B : Finset ℕ) :=
  count S t B - S.card * ((B.card:ℝ)/t.totient)
def bins (S : Finset ℕ) (t r : ℕ) : ℝ := (fiber t r S).card

variable {t Q R : ℕ} {S U B P : Finset ℕ}

theorem size (t : ℕ) : (units t).card = t.totient := by
  rw [units,Nat.totient_eq_card_coprime]
  congr 1
  ext i
  simp only [mem_filter,Nat.coprime_comm]

theorem maps (ht : Squarefree t) (hq : t ≤ Q) (hu : clean Q U) :
    ∀ a ∈ U, a % t ∈ units t := by
  intro a ha
  have hv : a.Coprime t := by
    by_contra hn
    obtain ⟨p,hp,hd,h⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact hu a ha p hp ((Nat.le_of_dvd (Nat.pos_of_ne_zero ht.ne_zero) h).trans hq) hd
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero ht.ne_zero)),?_⟩
  change (a % t).gcd t = 1
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact hv

theorem bin_sum (U : Finset ℕ) (t : ℕ) (B : Finset ℕ) :
    ∑ r ∈ B, bins U t r = count U t B := by
  let S := U.filter fun x => x % t ∈ B
  have hm : ∀ x ∈ S, x % t ∈ B := fun _ hx => (mem_filter.mp hx).2
  have hh := sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ))
  have he (r : ℕ) (hr : r ∈ B) :
      (∑ _x ∈ S.filter (fun n => n % t = r), (1:ℝ)) = bins U t r := by
    have h : S.filter (fun n => n % t = r) = fiber t r U := by
      ext n
      simp only [S,fiber,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hr⟩,h.2⟩⟩
    rw [h,sum_const,nsmul_eq_mul,mul_one];rfl
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh

theorem collision_sum (ht : Squarefree t) (hq : t ≤ Q) (hu : clean Q U) :
    collisions U t = ∑ r ∈ units t, bins U t r ^ 2 := by
  rw [collisions,← sum_fiberwise_of_maps_to (maps ht hq hu)]
  refine sum_congr rfl fun r _ => ?_
  have he (a : ℕ) (ha : a ∈ U.filter (fun n => n % t = r)) :
      (∑ b ∈ U, if a ≡ b [MOD t] then (1:ℝ) else 0) = bins U t r := by
    rw [← sum_filter]
    have hh : U.filter (fun b => a ≡ b [MOD t]) = fiber t r U := by
      ext b
      simp only [fiber,mem_filter,Nat.ModEq,(mem_filter.mp ha).2,eq_comm (a:=r)]
    rw [hh,sum_const,nsmul_eq_mul,mul_one];rfl
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,sq];rfl

theorem identity (ht : Squarefree t) (hq : t ≤ Q) (hu : clean Q U) :
    t.totient * (∑ r ∈ units t, (bins U t r - (U.card:ℝ)/t.totient)^2) = excess U t := by
  have he := PrismKernel.variance ht hq hu
  rw [collision_sum ht hq hu] at he
  have ha : ∑ r ∈ units t, bins U t r = (U.card:ℝ) := by
    rw [bin_sum,count,filter_true_of_mem (maps ht hq hu)]
  have hp : (0:ℝ) < t.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero ht.ne_zero)
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,ha,sum_const,
    nsmul_eq_mul,size]
  rw [eq_sub_iff_add_eq.mpr he]
  field_simp
  ring

theorem event (ht : Squarefree t) (hq : t ≤ Q) (hu : clean Q U) (hb : B ⊆ units t) :
    delta U t B ^ 2 ≤ excess U t := by
  let g := fun r => bins U t r - (U.card:ℝ)/t.totient
  have he : delta U t B = ∑ r ∈ B, g r := by
    rw [delta,← bin_sum]
    simp only [g,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  have hv := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) g
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hv
  rw [he,← identity ht hq hu]
  refine hv.trans (mul_le_mul (Nat.cast_le.mpr ((card_le_card hb).trans_eq (size _)))
    (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => sq_nonneg _))
    (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))

theorem disjoint (hp : P ⊆ levels R)
    (hc : ∀ t ∈ P, ∀ u ∈ P, t ≠ u → t.Coprime u) (U : Finset ℕ) :
    ∑ t ∈ P, excess U t ≤ PrismSpectrum.power U R := by
  rw [PrismSpectrum.power]
  unfold excess
  rw [sum_sigma' P (fun t => t.divisors.erase 1)]
  refine sum_le_sum_of_injOn (fun x : Σ _ : ℕ, ℕ => x.2) ?_
    (image_subset_iff.mpr ?_) (fun _ _ => le_rfl) (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  · rintro ⟨t,d⟩ ht ⟨u,e⟩ hu he
    change d=e at he
    subst e
    obtain ⟨ht,hd⟩ := mem_sigma.mp ht
    obtain ⟨hu,he⟩ := mem_sigma.mp hu
    obtain ⟨hne,hd⟩ := mem_erase.mp hd
    have hh : t=u := by
      by_contra hn
      have hv := Nat.dvd_gcd (Nat.mem_divisors.mp hd).1
        (Nat.mem_divisors.mp (mem_erase.mp he).2).1
      rw [(hc _ ht _ hu hn).gcd_eq_one] at hv
      exact hne (Nat.eq_one_of_dvd_one hv)
    rw [hh]
  rintro ⟨t,d⟩ h
  obtain ⟨ht,hd⟩ := mem_sigma.mp h
  obtain ⟨hm,hs⟩ := mem_filter.mp (hp ht)
  have he := (Nat.mem_divisors.mp (mem_erase.mp hd).2).1
  have hf := hs.squarefree_of_dvd he
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hf.ne_zero,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) he).trans (mem_Icc.mp hm).2⟩,hf⟩


theorem change (hu : U ⊆ S) (hb : B ⊆ units t) (ht : 0 < t) :
    |delta S t B| ≤ |delta U t B| + ((S \ U).card:ℝ) := by
  let d := (B.card:ℝ)/t.totient
  have hp : 0 < (t.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr ht
  have hd : 0 ≤ d := by unfold d;positivity
  have hv : d ≤ 1 := (div_le_one hp).mpr (Nat.cast_le.mpr ((card_le_card hb).trans_eq (size _)))
  have he : delta S t B = delta U t B + delta (S \ U) t B := by
    have hh : count (S \ U) t B + count U t B = count S t B := by
      simp only [count,← Nat.cast_add]
      congr 1
      have he : (S \ U).filter (fun x => x % t ∈ B) =
          S.filter (fun x => x % t ∈ B) \ U.filter (fun x => x % t ∈ B) := by
        ext i
        simp only [mem_filter,Finset.mem_sdiff]
        tauto
      rw [he]
      exact card_sdiff_add_card_eq_card (filter_subset_filter _ hu)
    have hc : ((S \ U).card:ℝ) + U.card = S.card := by exact_mod_cast card_sdiff_add_card_eq_card hu
    unfold delta
    rw [← hh,← hc]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  have hh : 0 ≤ count (S \ U) t B := Nat.cast_nonneg _
  have hm : count (S \ U) t B ≤ (↑(S \ U).card:ℝ) := Nat.cast_le.mpr (card_filter_le _ _)
  exact abs_le.mpr ⟨by
      have hm' := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (S \ U).card) hv
      change -_ ≤ count (S \ U) t B - (S \ U).card*d
      linarith only [hh,hm'],
    sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hd) |>.trans hm⟩

end
end PrismEvents
