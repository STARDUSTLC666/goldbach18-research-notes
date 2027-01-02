import GoldbachCensusFinal

/-!
# An integer certificate for arbitrary nonnegative rational screen weights
-/

namespace CensusWeighted
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows CensusScreen CensusReserve EchoMaximum RelayPower FanFactor
open WholeEnergy EchoCap

def charge (C : ℝ) (N q : ℕ) := q.primeFactors.card + cap C N
def covers (Q : Finset ℕ) (w : ℕ → ℕ) (b : ℕ) :=
  ∀ x : ℕ, (∃ q ∈ Q, ¬ x.Coprime q) →
    b ≤ ∑ q ∈ Q, if x.Coprime q then 0 else w q

def cost (C : ℝ) (N : ℕ) (Q : Finset ℕ) (w : ℕ → ℕ) (b : ℕ) :=
  b * (slots N Q).card + ∑ q ∈ Q, w q * charge C N q

variable {N b : ℕ} {C : ℝ} {Q D A : Finset ℕ} {w : ℕ → ℕ}

theorem one (hs : Shape N D A) (ht : Principal C N D A)
    {q : ℕ} (hp : 0 < q) (hr : (q:ℝ) ≤ sqrt N) :
    (badSet q A).card ≤ charge C N q := by
  have ht' := ht q hp hr
  rw [gap_formula q hs.2.2.1,abs_le] at ht'
  have hu : SignalLift.losses q D ⊆ q.primeFactors := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have hv := (hs.1 x hx).1
    exact Nat.mem_primeFactors.mpr ⟨hv,of_not_not (mt hv.coprime_iff_not_dvd.mpr he),hp.ne'⟩
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hu)
  have hf : tolerance C N < (cap C N:ℝ)+1 := Nat.lt_floor_add_one _
  change (SignalLift.losses q A).card ≤ q.primeFactors.card + cap C N
  apply Nat.lt_succ_iff.mp
  apply Nat.cast_lt (α:=ℝ) |>.mp
  push_cast
  linarith only [hh,hf,ht'.1]

theorem capacity (hs : Shape N D A) (ht : Principal C N D A)
    (hq : allowed N Q) (hw : covers Q w b) : b*D.card ≤ cost C N Q w b := by
  let good := fun x : ℕ => ∀ q ∈ Q, x.Coprime q
  have hg : (A.filter good).card ≤ (slots N Q).card := by
    apply card_le_card_of_injOn (key N)
    · intro x hx
      obtain ⟨hx,hh⟩ := mem_filter.mp hx
      obtain ⟨hv,hp⟩ := mem_filter.mp (CensusRows.subset hs hx)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hv,hp,
        hs.2.2.2 x (mem_union_right _ hx) x (mem_union_right _ hx),hh⟩,rfl⟩
    exact (injection hs).mono (show (A.filter good : Set ℕ) ⊆ A from
      fun _ h => (mem_filter.mp h).1)
  have hx (x : ℕ) (_ : x ∈ A) : b ≤ (if good x then b else 0) +
      ∑ q ∈ Q, if x.Coprime q then 0 else w q := by
    split
    · exact Nat.le_add_right _ _
    next he =>
      unfold good at he
      push Not at he
      exact (hw _ he).trans (Nat.le_add_left _ _)
  have hv (q : ℕ) (h : q ∈ Q) :
      (∑ x ∈ A, if x.Coprime q then 0 else w q) ≤ w q*charge C N q := by
    have he (x : ℕ) : (if x.Coprime q then 0 else w q) =
        (if ¬x.Coprime q then w q else 0) := by by_cases h : x.Coprime q <;> simp [h]
    simp_rw [he]
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (one hs ht (hq q h).1 (hq q h).2)
  have hh := sum_le_sum hx
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,
    mul_comm (A.filter good).card,sum_comm] at hh
  rw [hs.2.2.1]
  exact hh.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hg) (sum_le_sum hv))

theorem exact_maximum (hq : allowed N Q) (hw : covers Q w b) (hs : Shape N D A)
    (hk : cost 0 N Q w b < b*(D.card+1)) (hc : CensusMaximum.checks N D A) :
    IsGreatest (attainable N 0) D.card ∧ IsGreatest {k | possible 0 N k} D.card := by
  have ht := CensusMaximum.test hc
  have hu : IsGreatest {k | possible 0 N k} D.card := by
    refine ⟨⟨D,A,hs,CensusMaximum.implies ht,rfl⟩,?_⟩
    rintro k ⟨U,V,hU,hV,rfl⟩
    by_contra! hn
    exact hk.not_ge ((Nat.mul_le_mul_left b hn).trans (capacity hU hV hq hw))
  refine ⟨⟨⟨D,A,hs,ht,rfl⟩,?_⟩,hu⟩
  rintro k ⟨U,V,hU,hV,rfl⟩
  exact hu.2 ⟨U,V,hU,CensusMaximum.implies hV,rfl⟩

end
end CensusWeighted
