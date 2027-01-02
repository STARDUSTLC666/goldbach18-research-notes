import GoldbachQuotaResult

/-!
# Deduct every reversed pair of large prime factors from the old row allowance
-/

namespace QuotaTriangle
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanLoad FanRows FanPrime FanGlobal PrimeWindow

def earlier (P : Finset ℕ) (p : ℕ) := P.filter fun q => q < p

def triangle (P : Finset ℕ) := ∑ p ∈ P, ((earlier P p).card:ℝ)

theorem exact_count (P : Finset ℕ) :
    triangle P = (P.card:ℝ) * (P.card - 1 : ℝ) / 2 := by
  let f := fun p q : ℕ => if q < p then (1:ℝ) else 0
  have he : triangle P = ∑ p ∈ P, ∑ q ∈ P, f p q := by
    simp only [triangle,earlier,f,sum_boole]
  have ht (p : ℕ) (hp : p ∈ P) :
      (∑ q ∈ P, f p q) + (∑ q ∈ P, f q p) = (P.card:ℝ) - 1 := by
    have h (q : ℕ) (_ : q ∈ P) : f p q + f q p = 1 - (if q=p then 1 else 0) := by
      unfold f
      rcases lt_trichotomy q p with h|h|h
      · simp [h,h.not_gt,h.ne]
      · simp [h]
      · simp [h,h.not_gt,h.ne']
    rw [← sum_add_distrib,sum_congr rfl h,sum_sub_distrib]
    simp [hp]
  have h := sum_congr rfl ht
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have hc : (∑ p ∈ P, ∑ q ∈ P, f q p) = triangle P := by rw [sum_comm,he]
  linarith only [h,hc,he]

variable {C : ℝ} {N p : ℕ} {D A U P : Finset ℕ}

theorem deduct (hs : Shape N D A) (hu : U ⊆ A) (hr : Ready (C+1) N)
    (hP : P ⊆ window (C+1) N) (hp : p ∈ P) :
    load U p + (earlier P p).card ≤ FanLoad.room N p := by
  obtain ⟨hc,hl,hpr⟩ := (mem_band hr.1 (sqrt_nonneg _)).mp (hP hp)
  let V := U.filter (fun x => x.minFac = p)
  let Q := primes ((N:ℝ)/p)
  have h (x : ℕ) (hx : x ∈ V) :
      x / p ∈ Q ∧ p ≤ x / p ∧ p ∣ x := by
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨ha,hb,hn⟩ := hs.2.1 _ (hu hx)
    rw [← he] at hc
    obtain ⟨i,j,hi,hj,hij,heq,_,_⟩ := central_of_large_minFac ha hb hn hr.2.1 hc
    have h₀ : i = p := (least hi hj hij).symm.trans (by rwa [heq])
    subst i
    rw [← Nat.eq_div_of_mul_eq_right hpr.ne_zero heq]
    refine ⟨(mem_primes (by positivity)).mpr ⟨?_,hj⟩,hij,⟨j,heq.symm⟩⟩
    rw [le_div_iff₀ (Nat.cast_pos.mpr hpr.pos),mul_comm]
    exact_mod_cast (heq.trans_lt hb).le
  have hi : V.card ≤ (Q \ earlier P p).card := by
    apply card_le_card_of_injOn (fun x => x / p)
    · intro x hx
      exact mem_sdiff.mpr ⟨(h x hx).1,fun he => (h x hx).2.1.not_gt (mem_filter.mp he).2⟩
    intro x hx y hy he
    exact (Nat.div_mul_cancel (h x hx).2.2).symm.trans
      ((congrArg (· * p) he).trans (Nat.div_mul_cancel (h y hy).2.2))
  have hj : earlier P p ⊆ Q := by
    intro q hq
    obtain ⟨_,hh,hq'⟩ := (mem_band hr.1 (sqrt_nonneg _)).mp (hP (mem_filter.mp hq).1)
    refine (mem_primes (by positivity)).mpr ⟨?_,hq'⟩
    rw [le_div_iff₀ (Nat.cast_pos.mpr hpr.pos)]
    exact (mul_le_mul hh hl (Nat.cast_nonneg _) (sqrt_nonneg _)).trans_eq
      (mul_self_sqrt (Nat.cast_nonneg _))
  change (V.card:ℝ) + (earlier P p).card ≤ (Q.card:ℝ)
  exact_mod_cast (show V.card + (earlier P p).card ≤ Q.card from
    (Nat.add_le_add hi le_rfl).trans_eq (card_sdiff_add_card_eq_card hj))

end
end QuotaTriangle
