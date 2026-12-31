import GoldbachCharacterEnergy

/-!
# Control the nonunit classes together by the principal character
-/

namespace WholeEnergy
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open CharacterEnergy

def badSet (q : ℕ) (U : Finset ℕ) := U.filter fun n => ¬n.Coprime q

theorem principal {q : ℕ} (U : Finset ℕ) :
    test (1 : DirichletCharacter ℂ q) U = (U.card:ℂ) - (badSet q U).card := by
  have h (n : ℕ) : (1 : DirichletCharacter ℂ q) (n : ZMod q) =
      (1:ℂ) - (if ¬n.Coprime q then 1 else 0) := by
    by_cases hc : n.Coprime q
    · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hc),
        ite_eq_right (not_not.mpr hc),sub_zero]
    · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n q).mp hc),
        ite_eq_left hc,sub_self]
  unfold test badSet
  simp only [h,sum_sub_distrib,sum_boole,sum_const,nsmul_eq_mul,mul_one]

theorem off {C : ℝ} {q N : ℕ} {D A : Finset ℕ} (hq : 0 < q)
    (hQ : (q:ℝ) ≤ sqrt N) (hs : Shape N D A) (ht : Tests C N D A) :
    ((badSet q D).card:ℝ) + (badSet q A).card ≤ tolerance C N + 2*q := by
  have : NeZero q := ⟨hq.ne'⟩
  have hs' : badSet q D ⊆ Icc 1 q := by
    intro d hd
    obtain ⟨h,hc⟩ := mem_filter.mp hd
    have hp := (hs.1 d h).1
    exact mem_Icc.mpr ⟨hp.pos,Nat.le_of_dvd hq
      (Classical.byContradiction fun h => hc (hp.coprime_iff_not_dvd.mpr h))⟩
  have hl : ((badSet q D).card:ℝ) ≤ q := by
    exact_mod_cast (card_le_card hs').trans_eq (by simp)
  have h := ht q 1 hQ
  rw [principal,principal,hs.2.2.1,sub_sub_sub_cancel_left] at h
  have he : ‖((badSet q D).card:ℂ) - (badSet q A).card‖ =
      |((badSet q D).card:ℝ) - (badSet q A).card| := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    push_cast
    rfl
  rw [he,abs_le] at h
  linarith only [h.1,hl]

theorem count {q : ℕ} (hq : 0 < q) (U : Finset ℕ) :
    (∑ r ∈ range q with ¬r.Coprime q, ((fiber q r U).card:ℝ)) = (badSet q U).card := by
  let w (n : ℕ) : ℝ := if ¬n.Coprime q then 1 else 0
  have hp : PeriodicAt q w := by
    intro n m h
    have e : n.Coprime q ↔ m.Coprime q := by
      change n.gcd q = 1 ↔ m.gcd q = 1
      rw [Nat.gcd_comm n,Nat.gcd_comm m,Nat.gcd_rec q n,Nat.gcd_rec q m,
        show n % q = m % q from h]
    simp only [w,e]
  have hu := by_class hq hp U
  unfold w at hu
  simp only [sum_boole,mul_ite,mul_one,mul_zero,← sum_filter] at hu
  exact hu.symm

theorem squared {C : ℝ} {q N : ℕ} {D A : Finset ℕ} (hq : 0 < q)
    (hQ : (q:ℝ) ≤ sqrt N) (hs : Shape N D A) (ht : Tests C N D A) :
    ∑ r ∈ range q, (gapAt q D A r)^2 ≤ (tolerance C N)^2 + (tolerance C N + 2*q)^2 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hu := units (fun χ => ht q χ hQ)
  rw [← sum_filter_add_sum_filter_not (range q) (fun r => r.Coprime q)]
  refine add_le_add hu ?_
  have hm : (∑ r ∈ range q with ¬r.Coprime q, |gapAt q D A r|) ≤ tolerance C N + 2*q := by
    have h (r : ℕ) (_ : r ∈ (range q).filter fun r => ¬r.Coprime q) :
        |gapAt q D A r| ≤ ((fiber q r D).card:ℝ) + (fiber q r A).card := by
      unfold gapAt
      exact abs_sub_le_iff.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (fiber q r A).card],
        by linarith [Nat.cast_nonneg (α:=ℝ) (fiber q r D).card]⟩
    refine (sum_le_sum h).trans ?_
    rw [sum_add_distrib,count hq,count hq]
    exact off hq hQ hs ht
  have ht' := (sum_sq_le_sq_sum_of_nonneg (fun r (_ : r ∈
    (range q).filter fun r => ¬r.Coprime q) => abs_nonneg (gapAt q D A r))).trans
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hm 2)
  simpa only [sq_abs] using ht'

end
end WholeEnergy
