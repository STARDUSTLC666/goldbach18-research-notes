import GoldbachRareCoeff

/-!
# Expansion of the square with support bounded by the square of the sieve level
-/

namespace RareExpansion
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open PrimeFamilies ProductWeights RareKernel RareCoeff

def part (P I : Finset ℕ) (x y : ℕ) :=
  ∏ p ∈ P, atom p (decide (p ∈ I)) x y
def linear (P : Finset ℕ) (z x y : ℕ) := ∑ I ∈ cuts P z, part P I x y
def fourier (P : Finset ℕ) (z : ℕ) (B : Finset ℕ) :=
  ∑ I ∈ cuts P z, ∑ J ∈ cuts P z, coefficient P B I J

theorem terms {P : Finset ℕ} (hg : good P) (I J : Finset ℕ) (x y : ℕ) :
    part P I x y * part P J x y =
      ∑ B ∈ P.powerset, coefficient P B I J * kernel B x y := by
  let h := fun p => high p (decide (p ∈ I)) (decide (p ∈ J))
  let l := fun p => low p (decide (p ∈ I)) (decide (p ∈ J))
  rw [part,part,← prod_mul_distrib]
  have he (p : ℕ) (hp : p ∈ P) :
      atom p (decide (p ∈ I)) x y * atom p (decide (p ∈ J)) x y =
      h p * wave p x y + l p := local_expansion (hg p hp) _ _ _ _
  rw [prod_congr rfl he,prod_add]
  refine sum_congr rfl fun B hB => ?_
  have he' : coefficient P B I J = mix P B h l := rfl
  rw [he',mix,prod_ite,show P.filter (fun p => p ∈ B) = B by
    ext p; exact mem_filter.trans ⟨And.right,fun h => ⟨mem_powerset.mp hB h,h⟩⟩,
    show P.filter (fun p => p ∉ B) = P \ B by ext; simp,prod_mul_distrib,kernel,mul_right_comm]

theorem square {P : Finset ℕ} (hg : good P) (z x y : ℕ) :
    (linear P z x y)^2 = ∑ B ∈ P.powerset, fourier P z B * kernel B x y := by
  rw [sq,linear,sum_mul]
  simp_rw [mul_sum,terms hg]
  simp_rw [show ∀ I, ∑ J ∈ cuts P z, ∑ B ∈ P.powerset, coefficient P B I J * kernel B x y =
      ∑ B ∈ P.powerset, ∑ J ∈ cuts P z, coefficient P B I J * kernel B x y by
        intro; exact sum_comm]
  rw [sum_comm]
  simp only [fourier,sum_mul]

theorem support {P : Finset ℕ} (hg : good P) (z : ℕ) {B : Finset ℕ}
    (hb : B ⊆ P) (hh : z^2 < value B) : fourier P z B = 0 := by
  refine sum_eq_zero fun I hi => sum_eq_zero fun J hj => ?_
  obtain ⟨hi,h₁⟩ := mem_filter.mp hi
  obtain ⟨hj,h₂⟩ := mem_filter.mp hj
  have hI := hg.sub (mem_powerset.mp hi)
  have hJ := hg.sub (mem_powerset.mp hj)
  have hn : ¬ B ⊆ I ∪ J := by
    intro h
    have h₀ := Nat.le_of_dvd (hI.union hJ).pos (value_dvd h)
    have he := lcm_value hI.sq hJ.sq
    rw [hI.pf,hJ.pf] at he
    rw [← he] at h₀
    exact hh.not_ge (h₀.trans ((Nat.lcm_le_mul hI.pos hJ.pos).trans
      ((Nat.mul_le_mul h₁ h₂).trans_eq (sq _).symm)))
  obtain ⟨p,hp,he⟩ := not_subset.mp hn
  rw [mem_union,not_or] at he
  exact prod_eq_zero (hb hp) (by simp [localCost,hp,he.1,he.2,high])

theorem bounded {P : Finset ℕ} (hg : good P) (z : ℕ) (B : Finset ℕ) :
    |fourier P z B| ≤ ∏ p ∈ P, budget B p := by
  have hi : cuts P z ⊆ P.powerset := filter_subset _ _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (full hg B)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity))
  exact sum_le_sum fun _ _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => abs_nonneg _))

end
end RareExpansion
