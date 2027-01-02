import GoldbachEchoCritical

/-!
# From reflected congruence counts to actual sums different from the forbidden target
-/

namespace EchoOffsets
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open EchoPairs EchoShape EchoBand EchoCritical

def exactPairs (N : ℕ) (D A : Finset ℕ) (y : ℕ) :=
  (A ×ˢ after N D A).filter fun z => z.1 + z.2 = y

def count (N : ℕ) (D A : Finset ℕ) (y : ℕ) : ℝ := (exactPairs N D A y).card

def line (N p : ℕ) := (range (2*N)).filter fun y => y ≡ N [MOD p] ∧ y ≠ N

def threshold (N : ℕ) (D : Finset ℕ) : ℝ := D.card * volume N / (12*N)
def rich (N : ℕ) (D A : Finset ℕ) (p : ℕ) :=
  (line N p).filter fun y => threshold N D ≤ count N D A y

variable {N p : ℕ} {D A : Finset ℕ}

theorem exact_zero (hs : Shape N D A) : count N D A N = 0 := by
  have h : exactPairs N D A N = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨ha,hx⟩ := mem_product.mp hz
    exact avoids hs ha hx he
  simp [count,h]

theorem upper (hs : Shape N D A) (y : ℕ) : count N D A y ≤ (D.card:ℝ) := by
  rw [count,hs.2.2.1,Nat.cast_le]
  apply card_le_card_of_injOn (fun z : ℕ × ℕ => z.1)
  · exact fun _ hz => (mem_product.mp (mem_filter.mp hz).1).1
  intro z hz w hw he
  have h := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
  change z.1 = w.1 at he
  rw [he] at h
  exact Prod.ext he (Nat.add_left_cancel h)

theorem line_size (hp : p ≤ N) : (p:ℝ) * (line N p).card ≤ 3*N := by
  have hh : (line N p).card ≤ 2*N/p+1 := by
    rw [← card_range (2*N/p+1)]
    apply card_le_card_of_injOn (fun y => y/p)
    · intro y hy
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hy).1).le))
    intro y hy w hw he
    exact ArcFiber.equal he ((mem_filter.mp hy).2.1.trans (mem_filter.mp hw).2.1.symm)
  have hw : p*(line N p).card ≤ 3*N := by
    refine (Nat.mul_le_mul_left p hh).trans ?_
    rw [mul_add,mul_one]
    have := Nat.mul_div_le (2*N) p
    omega
  exact_mod_cast hw

theorem regroup (hs : Shape N D A) (p : ℕ) :
    scaled A (after N D A) p N = p * ∑ y ∈ line N p, count N D A y := by
  have hh : sums A (after N D A) p N =
      (A ×ˢ after N D A).filter fun z => z.1+z.2 ∈ line N p := by
    ext z
    simp only [sums,line,mem_filter,mem_range,mem_product]
    refine and_congr_right fun hz => ?_
    have ha := mem_range.mp (added hs hz.1)
    have hx := mem_range.mp (inclusion hs hz.2)
    exact ⟨fun h => ⟨by omega,h,avoids hs hz.1 hz.2⟩,fun h => h.2.1⟩
  rw [scaled,hh,← sum_card_fiberwise_eq_card_filter,Nat.cast_sum]
  rfl

theorem split (hs : Shape N D A) (p : ℕ) :
    (∑ y ∈ line N p, count N D A y) ≤
      (rich N D A p).card * (D.card:ℝ) + (line N p).card * threshold N D := by
  have ht : 0 ≤ threshold N D := by unfold threshold volume; positivity
  have he (y : ℕ) (_ : y ∈ line N p) : count N D A y ≤
      (if threshold N D ≤ count N D A y then (D.card:ℝ) else 0) + threshold N D := by
    split
    · exact (upper hs y).trans (le_add_of_nonneg_right ht)
    next h => rw [zero_add];exact le_of_not_ge h
  have hv := sum_le_sum he
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hv
  exact hv

theorem main (h : Ready N) (hs : Shape N D A) (hk : 0 < (D.card:ℝ))
    (hp : p ∈ good N D A) :
    volume N ≤ 4*p*(rich N D A p).card := by
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  have hd := (abs_lt.mp (he N)).1
  have hw := h.mem hp
  have ht : p ≤ N := Nat.cast_le.mp (hw.2.2.2.trans h.short)
  have h₁ : 3*N*threshold N D = D.card * volume N / 4 := by
    have hn := h.nat
    unfold threshold
    field_simp
    ring
  have h₂ := mul_le_mul_of_nonneg_right (line_size ht)
    (show 0 ≤ threshold N D by unfold threshold volume;positivity)
  have h₃ := mul_le_mul_of_nonneg_left (split hs p) (Nat.cast_nonneg (α:=ℝ) p)
  rw [← regroup hs] at h₃
  apply le_of_mul_le_mul_left _ hk
  linarith only [h₁,h₂,h₃,hd]

end
end EchoOffsets
