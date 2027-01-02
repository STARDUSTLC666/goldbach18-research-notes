import GoldbachAnchorScale

/-!
# A uniform upper sieve for prime partners with rough complements
-/

namespace AnchorSieve
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorScale FreeTarget EulerBounds MarkedUniform

variable {N r p z s : ℕ}

theorem solvable (hp : p.Prime) (hr : ¬ p ∣ r) (N : ℕ) :
    ∃ u : ℕ, r*u ≡ N [MOD p] := by
  let g := fun n => r*n % p
  have hi : Set.InjOn g (range p : Set ℕ) := by
    intro i hi j hj h
    have h' := Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hr)
      (show r*i ≡ r*j [MOD p] from h)
    exact (Nat.mod_eq_of_lt (mem_range.mp hi)).symm.trans
      (Eq.trans h' (Nat.mod_eq_of_lt (mem_range.mp hj)))
  have he : (range p).image g = range p := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp.pos)))
    (card_image_of_injOn hi).ge
  obtain ⟨i,_,hh⟩ := mem_image.mp (show N % p ∈ (range p).image g by
    rw [he];exact mem_range.mpr (Nat.mod_lt _ hp.pos))
  exact ⟨i,hh⟩

def root (N r p : ℕ) : ℕ :=
  if h : p.Prime ∧ ¬p ∣ r then (solvable h.1 h.2 N).choose else 0

theorem root_eq (hp : p.Prime) (hd : ¬p ∣ r) : r*root N r p ≡ N [MOD p] := by
  unfold root
  split
  · exact (solvable hp hd N).choose_spec
  next h => exact (h ⟨hp,hd⟩).elim

def rule (he : Even N) (r : ℕ) : Rule where
  u := fun _ => 0
  v := root N r
  parity := by
    by_cases h : 2 ∣ r
    · simp [root,h,Nat.ModEq]
    apply Nat.ModEq.cancel_left_of_coprime (Nat.prime_two.coprime_iff_not_dvd.mpr h)
    rw [Nat.mul_zero]
    exact (Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp he)).symm.trans
      (root_eq Nat.prime_two h).symm

theorem loss (he : Even N) (hn : 1 ≤ N) (hr : r.Prime) :
    (rule he r).cost N ≤ E N.primeFactors * 2 := by
  have ht : good {r} := by intro p hp; rwa [mem_singleton.mp hp]
  have hu : (rule he r).bad (ExplicitCertificates.cutoff N) ⊆ N.primeFactors ∪ {r} := by
    intro p hp
    obtain ⟨hp,heq⟩ := mem_filter.mp hp
    have hpr := (Nat.mem_primesLE.mp hp).2
    by_cases hd : p ∣ r
    · exact mem_union_right _ (mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hpr hr).mp hd))
    change 0 ≡ root N r p [MOD p] at heq
    have hx := (root_eq (N:=N) hpr hd).symm.trans (heq.symm.mul_left r)
    rw [Nat.mul_zero] at hx
    exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpr,Nat.modEq_zero_iff_dvd.mp hx,by omega⟩)
  refine (ClassParameters.mono ((good.factors N).union ht) hu).trans
    ((ClassParameters.union (good.factors N) ht).trans (mul_le_mul_of_nonneg_left ?_
      (zero_le_one.trans (UniformPairs.factor_one _))))
  rw [E,prod_singleton,factor]
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr.two_le
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem survives (he : Even N) (hs : s.Prime) (hz : z < s)
    (hb : r*s ≤ N) (hu : ∀ p ∈ z.primesLE, ¬p ∣ N-r*s) :
    (rule he r).survives z s := by
  intro p hp
  obtain ⟨hl,hpr⟩ := Nat.mem_primesLE.mp hp
  have ht : ¬s ≡ 0 [MOD p] := fun e => (hl.trans_lt hz).ne
    ((Nat.prime_dvd_prime_iff_eq hpr hs).mp (Nat.modEq_zero_iff_dvd.mp e))
  refine ⟨ht,?_⟩
  change ¬s ≡ root N r p [MOD p]
  by_cases hd : p ∣ r
  · simpa [root,hd] using ht
  intro hh
  exact hu p hp ((Nat.modEq_iff_dvd' hb).mp ((hh.mul_left r).trans (root_eq hpr hd)))

def remain (he : Even N) (r : ℕ) :=
  (range (edge N)).filter ((rule he r).survives (levelZ N))

theorem interval :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N, ∀ r : ℕ, r.Prime →
      ((remain he r).card:ℝ) ≤ (edge N:ℝ)/(16*log N) + (levelZ N:ℝ)^8 := by
  filter_upwards [FreeTarget.energy,FactorLoss.upper,ProfileSquares.asymptotics,
    TwistLevels.logpower 1 (16*2097152*72)] with N h hu hn hl
  intro he r hr
  have hz : 1 ≤ levelZ N := le_trans (by decide) h.1
  let f := rule he r
  let b := Classical.choice (realise h.1 f)
  let k := b.kern hz
  have hh : ((remain he r).card:ℝ) ≤ ∑ n ∈ range (edge N), k.weight n := by
    have hx : (∑ _ ∈ remain he r, (1:ℝ)) = ∑ n ∈ remain he r, k.weight n :=
      sum_congr rfl (fun n h => (b.pass hz (mem_filter.mp h).2).symm)
    simp only [sum_const,nsmul_eq_mul,mul_one] at hx
    exact hx.trans_le (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => k.positive _))
  have hp := zero_lt_one.trans_le hn.2.1
  have hcost := (loss he hn.1 hr).trans (mul_le_mul_of_nonneg_right hu (by norm_num))
  have hk : k.energy ≤ 1/(16*log N) := by
    refine (h.2 hz f b).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    change 16*2097152*72*log (log N)^1 ≤ log N at hl
    rw [pow_one] at hl
    unfold f
    linarith only [mul_le_mul_of_nonneg_right hl hp.le,mul_le_mul_of_nonneg_right hcost hp.le]
  refine hh.trans ((UniformPairs.interval k _).trans ?_)
  rw [Nat.cast_pow,← pow_mul,show (2:ℕ)*4=8 by decide]
  exact add_le_add ((mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans_eq (by ring)) le_rfl

end
end AnchorSieve
