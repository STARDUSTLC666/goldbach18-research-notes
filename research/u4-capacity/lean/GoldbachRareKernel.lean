import GoldbachBalanceCoverage

/-!
# Primitive period projections as products of centered congruence indicators
-/

namespace RareKernel
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open PrimeFamilies PeriodAverage PeriodBlocks

def wave (p x y : ℕ) := (if x % p = y % p then (p:ℝ) else 0) - 1
def kernel (B : Finset ℕ) (x y : ℕ) := ∏ p ∈ B, wave p x y

theorem complete {P : Finset ℕ} (hg : good P) (x y : ℕ) :
    ∏ p ∈ P, (wave p x y + 1) =
      if x % value P = y % value P then (value P:ℝ) else 0 := by
  induction P using Finset.induction_on with
  | empty => simp [value,Nat.mod_one]
  | @insert p P hn ih =>
    have hpr := hg p (mem_insert_self _ _)
    have hP := hg.sub (subset_insert p P)
    have hc : p.Coprime (value P) := Nat.Coprime.prod_right (fun q hq =>
      (Nat.coprime_primes hpr (hP q hq)).mpr fun he => hn (he.symm ▸ hq))
    have hh : x % (p * value P) = y % (p * value P) ↔
        x % p = y % p ∧ x % value P = y % value P :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).symm
    rw [prod_insert hn,ih hP,show value (insert p P) = p * value P by simp [value,hn],
      Nat.cast_mul,wave,sub_add_cancel]
    by_cases h : x % p = y % p <;> by_cases h' : x % value P = y % value P <;> simp [hh,h,h']

theorem unique {P : Finset ℕ} (hg : good P) : Set.InjOn value P.powerset := by
  intro s hs t ht he
  exact (hg.sub (mem_powerset.mp hs)).pf.symm.trans ((congrArg Nat.primeFactors he).trans
    (hg.sub (mem_powerset.mp ht)).pf)

theorem divisors {P : Finset ℕ} (hg : good P) :
    (value P).divisors = P.powerset.image value := by
  ext d
  constructor
  · intro hd
    have h := (Nat.mem_divisors.mp hd).1
    have hi := Nat.primeFactors_mono h hg.pos.ne'
    rw [hg.pf] at hi
    exact mem_image.mpr ⟨_,mem_powerset.mpr hi,value_pf (hg.sq.squarefree_of_dvd h)⟩
  intro hd
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
  exact Nat.mem_divisors.mpr ⟨value_dvd (mem_powerset.mp hs),hg.pos.ne'⟩

theorem project_sum {B : Finset ℕ} (hg : good B) (N : ℕ) (f : ℕ → ℝ) (y : ℕ) :
    ∑ x ∈ range N, f x * kernel B x y = block N f (value B) y := by
  induction B using Finset.strongInductionOn
  rename_i B ih
  ·
    have h₁ : ∑ J ∈ B.powerset, ∑ x ∈ range N, f x * kernel J x y =
        raw N f (value B) y := by
      rw [sum_comm,raw,mul_sum]
      refine sum_congr rfl fun x _ => ?_
      have he : ∑ J ∈ B.powerset, kernel J x y = ∏ p ∈ B, (wave p x y+1) := by
        rw [prod_add]
        simp [kernel]
      rw [← mul_sum,he,complete hg]
      split <;> ring
    have h₂ := sum_block N f hg.pos y
    rw [divisors hg,sum_image (unique hg)] at h₂
    have hb : B ∈ B.powerset := mem_powerset.mpr (Subset.refl _)
    rw [← add_sum_erase _ _ hb] at h₁ h₂
    have he : ∑ J ∈ B.powerset.erase B, ∑ x ∈ range N, f x * kernel J x y =
        ∑ J ∈ B.powerset.erase B, block N f (value J) y := by
      refine sum_congr rfl fun J hj => ?_
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      have hi := mem_powerset.mp hj
      exact ih J (Finset.ssubset_iff_subset_ne.mpr ⟨hi,hne⟩) (hg.sub hi)
    rw [he] at h₁
    exact add_right_cancel (h₁.trans h₂.symm)

theorem quadratic {B : Finset ℕ} (hg : good B) (N : ℕ) (f : ℕ → ℝ) :
    ∑ y ∈ range N, ∑ x ∈ range N, f y * f x * kernel B x y = energy N f (value B) := by
  rw [exact_energy hg.pos]
  refine sum_congr rfl fun y _ => ?_
  rw [← project_sum hg,mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _)

end
end RareKernel
