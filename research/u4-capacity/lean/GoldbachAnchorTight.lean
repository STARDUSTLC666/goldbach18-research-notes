import GoldbachAnchorFinal

/-!
# Fixed entries for any sharp finite weighted certificate
-/

namespace AnchorTight
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows CensusWeighted EchoCap FanFactor WholeEnergy

def cleanPart (Q A : Finset ℕ) := A.filter (fun x => ∀ q ∈ Q, x.Coprime q)

variable {C : ℝ} {N b x p : ℕ} {A D Q : Finset ℕ} {w : ℕ → ℕ}

theorem tally (hw : covers Q w b) (A : Finset ℕ) :
    b*A.card ≤ b*(cleanPart Q A).card + ∑ q ∈ Q, w q*(badSet q A).card := by
  let good := fun x : ℕ => ∀ q ∈ Q, x.Coprime q
  have hx (x : ℕ) (_ : x ∈ A) : b ≤ (if good x then b else 0) +
      ∑ q ∈ Q, if x.Coprime q then 0 else w q := by
    split
    · exact Nat.le_add_right _ _
    next he =>
      unfold good at he
      push Not at he
      exact (hw _ he).trans (Nat.le_add_left _ _)
  have hv (q : ℕ) (_ : q ∈ Q) :
      (∑ x ∈ A, if x.Coprime q then 0 else w q) = w q*(badSet q A).card := by
    have he (x : ℕ) : (if x.Coprime q then 0 else w q) =
        (if ¬x.Coprime q then w q else 0) := by by_cases h : x.Coprime q <;> simp [h]
    simp_rw [he]
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    rfl
  have hh := sum_le_sum hx
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,
    mul_comm (A.filter good).card,sum_comm,sum_congr rfl hv] at hh
  exact hh

theorem injection (hs : Shape N D A) (Q : Finset ℕ) :
    (cleanPart Q A).image (key N) ⊆ slots N Q ∧
    ((cleanPart Q A).image (key N)).card = (cleanPart Q A).card := by
  refine ⟨image_subset_image ?_,card_image_of_injOn ((EchoCap.injection hs).mono
    (fun _ h => (mem_filter.mp h).1))⟩
  intro x hx
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  obtain ⟨hv,hp⟩ := mem_filter.mp (CensusRows.subset hs hx)
  exact mem_filter.mpr ⟨hv,hp,hs.2.2.2 x (mem_union_right _ hx) x (mem_union_right _ hx),hh⟩

theorem tight (hs : Shape N D A) (ht : Principal C N D A)
    (hq : allowed N Q) (hw : covers Q w b)
    (he : cost C N Q w b < b*(D.card+1)) :
    (cleanPart Q A).image (key N) = slots N Q := by
  obtain ⟨hi,hc⟩ := injection hs Q
  refine eq_of_subset_of_card_le hi ?_
  rw [hc]
  by_contra! hh
  have hv := sum_le_sum (s:=Q) (fun q h => Nat.mul_le_mul_left (w q)
    (CensusWeighted.one hs ht (hq q h).1 (hq q h).2))
  have hu := Nat.mul_le_mul_left b (show (cleanPart Q A).card+1 ≤ (slots N Q).card from hh)
  have hr := tally hw A
  rw [cost,hs.2.2.1,mul_add,mul_one] at he
  rw [mul_add,mul_one] at hu
  omega

theorem compulsory (hs : Shape N D A) (ht : Principal C N D A)
    (hq : allowed N Q) (hw : covers Q w b) (he : cost C N Q w b < b*(D.card+1))
    (hx : x ∈ candidates N Q) (hy : N-x ∉ candidates N Q) : x ∈ A := by
  have hi := tight hs ht hq hw he
  have hm : key N x ∈ slots N Q := mem_image.mpr ⟨x,hx,rfl⟩
  rw [← hi] at hm
  obtain ⟨y,hm,hk⟩ := mem_image.mp hm
  obtain ⟨ha,hg⟩ := mem_filter.mp hm
  obtain ⟨hv,hp⟩ := mem_filter.mp (CensusRows.subset hs ha)
  rcases (AnchorCount.key_same (mem_Ioo.mp hv).2 (mem_Ioo.mp (mem_filter.mp hx).1).2).mp hk
      with hh|hh
  · exact hh ▸ ha
  exfalso
  apply hy
  rw [show N-x=y by omega]
  exact mem_filter.mpr ⟨hv,hp,hs.2.2.2 y (mem_union_right _ ha) y (mem_union_right _ ha),hg⟩

theorem must_delete (hs : Shape N D A) (ht : Principal C N D A)
    (hq : allowed N Q) (hw : covers Q w b) (he : cost C N Q w b < b*(D.card+1))
    (hp : p.Prime) (hd : ∃ q ∈ Q, p ∣ q) : p ∈ D := by
  by_contra hn
  have hu := hw p (by
    obtain ⟨q,h,h'⟩ := hd
    exact ⟨q,h,fun hc => hp.coprime_iff_not_dvd.mp hc h'⟩)
  have hv (q : ℕ) (h : q ∈ Q) :
      w q*(badSet q A).card + (if p.Coprime q then 0 else w q) ≤ w q*charge C N q := by
    obtain ⟨h₁,h₂⟩ := hq q h
    by_cases hc : p.Coprime q
    · rw [ite_eq_left hc,add_zero]
      exact Nat.mul_le_mul_left _ (CensusWeighted.one hs ht h₁ h₂)
    rw [ite_eq_right hc,← Nat.mul_succ]
    apply Nat.mul_le_mul_left
    have hi : insert p (SignalLift.losses q D) ⊆ q.primeFactors := by
      intro d hd
      rcases mem_insert.mp hd with hx|hx
      · rw [hx]
        exact Nat.mem_primeFactors.mpr ⟨hp,of_not_not (mt hp.coprime_iff_not_dvd.mpr hc),h₁.ne'⟩
      obtain ⟨hx,hd⟩ := mem_filter.mp hx
      have hpr := (hs.1 _ hx).1
      exact Nat.mem_primeFactors.mpr ⟨hpr,of_not_not (mt hpr.coprime_iff_not_dvd.mpr hd),h₁.ne'⟩
    have hg := card_le_card hi
    rw [card_insert_of_notMem (show p ∉ SignalLift.losses q D from
      fun h => hn (mem_filter.mp h).1)] at hg
    have h₃ := ht q h₁ h₂
    rw [gap_formula q hs.2.2.1,abs_le] at h₃
    have hf : tolerance C N < (cap C N:ℝ)+1 := Nat.lt_floor_add_one _
    have hh := Nat.cast_le (α:=ℝ) |>.mpr hg
    change (SignalLift.losses q A).card + 1 ≤ q.primeFactors.card + cap C N
    apply Nat.lt_succ_iff.mp
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast at hh ⊢
    linarith only [hh,hf,h₃.1]
  have hs' := sum_le_sum hv
  rw [sum_add_distrib] at hs'
  obtain ⟨hi,hc⟩ := injection hs Q
  have hh := Nat.mul_le_mul_left b (hc.symm.trans_le (card_le_card hi))
  have hx := tally hw A
  rw [cost,hs.2.2.1,mul_add,mul_one] at he
  omega

end
end AnchorTight
