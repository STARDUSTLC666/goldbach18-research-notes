import GoldbachPrefix

/-!
# Squarefree divisor weights with an Euler product cost
-/

namespace EulerCover
open Filter Finset Real PrimeFamilies ProfileDivisors
open scoped Classical
noncomputable section

def rows (N : ℕ) := Icc 1 (PrimePrefix.short N)
def cost (N : ℕ) (w : ℕ → ℝ) := ∑ m ∈ rows N, w m / (m.totient:ℝ)
def credit (N : ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  ∑ m ∈ rows N, if m ∣ N-n then w m else 0

def row (N : ℕ) (f : ℕ → ℝ) (m : ℕ) :=
  if Squarefree m ∧ m.primeFactors ⊆ N.primesLE then ∏ p ∈ m.primeFactors, f p else 0

theorem nonneg {N : ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ N.primesLE, 0 ≤ f p) (m : ℕ) :
    0 ≤ row N f m := by
  unfold row
  split
  · rename_i h
    exact prod_nonneg fun p hp => hf p (h.2 hp)
  exact le_rfl

theorem recover {N x : ℕ} {T : Finset ℕ} (hx : x ≤ N) (ht : T ⊆ x.primeFactors)
    (hle : value T ≤ PrimePrefix.short N) {f : ℕ → ℝ} (hf : ∀ p ∈ N.primesLE, 0 ≤ f p) :
    (∏ p ∈ T, (1 + f p)) ≤ ∑ m ∈ rows N, if m ∣ x then row N f m else 0 := by
  have hg := (good.factors x).sub ht
  have hs : T ⊆ N.primesLE := fun _ h => Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_mem_primeFactors (ht h)).trans hx,hg _ h⟩
  have hu (u : Finset ℕ) (h : u ∈ T.powerset) := hg.sub (mem_powerset.mp h)
  rw [prod_one_add]
  refine sum_le_sum_of_injOn value ?_ (image_subset_iff.mpr ?_) ?_ ?_
  · intro u h v k he
    exact (hu u h).pf.symm.trans ((congrArg Nat.primeFactors he).trans (hu v k).pf)
  · intro u h
    exact mem_Icc.mpr ⟨(hu u h).pos,(Nat.le_of_dvd hg.pos
      (value_dvd (mem_powerset.mp h))).trans hle⟩
  · intro u h
    have hd : value u ∣ x := (value_dvd ((mem_powerset.mp h).trans ht)).trans
      (Nat.prod_primeFactors_dvd _)
    rw [ite_eq_left hd,row,(hu u h).pf,
      ite_eq_left (And.intro (hu u h).sq ((mem_powerset.mp h).trans hs))]
  · intro m _ _
    exact ite_nonneg (nonneg hf _) le_rfl

theorem euler {m : ℕ} (hsq : Squarefree m) (hm : 1 ≤ m) (f : ℕ → ℝ) :
    (∏ p ∈ m.primeFactors, f p) / (m.totient:ℝ) =
      ∏ p ∈ m.primeFactors, f p / ((p:ℝ)-1) := by
  have he : (∏ p ∈ m.primeFactors, (p:ℝ)) = (m:ℝ) := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hsq]
  have h := ClassParameters.totient hm
  unfold ClassParameters.P EulerBounds.E EulerBounds.factor at h
  rw [prod_div_distrib,he] at h
  rw [prod_div_distrib,div_eq_mul_inv,← h]
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  field_simp

theorem bound {N : ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ N.primesLE, 0 ≤ f p) :
    cost N (row N f) ≤ Real.exp (∑ p ∈ N.primesLE, f p / ((p:ℝ)-1)) := by
  let I := (rows N).filter fun m => Squarefree m ∧ m.primeFactors ⊆ N.primesLE
  have hpos (p : ℕ) (hp : p ∈ N.primesLE) : 0 ≤ f p / ((p:ℝ)-1) :=
    div_nonneg (hf p hp) (sub_nonneg.mpr (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le))
  calc
    _ = ∑ m ∈ I, (∏ p ∈ m.primeFactors, f p) / (m.totient:ℝ) := by
      simp only [cost,I,sum_filter,row,ite_div,zero_div]
    _ ≤ ∏ p ∈ N.primesLE, (1 + f p / ((p:ℝ)-1)) := by
      rw [prod_one_add]
      refine sum_le_sum_of_injOn Nat.primeFactors ?_ (image_subset_iff.mpr ?_) ?_ ?_
      · intro m h n k he
        exact (value_pf (mem_filter.mp h).2.1).symm.trans
          ((congrArg value he).trans (value_pf (mem_filter.mp k).2.1))
      · exact fun _ h => mem_powerset.mpr (mem_filter.mp h).2.2
      · intro m h
        exact (euler (mem_filter.mp h).2.1 (mem_Icc.mp (mem_filter.mp h).1).1 f).le
      · exact fun _ h _ => prod_nonneg fun p hp => hpos p (mem_powerset.mp h hp)
    _ ≤ _ := by
      rw [Real.exp_sum]
      refine prod_le_prod₀ (fun p hp => add_nonneg zero_le_one (hpos p hp)) (fun p _ => ?_)
      rw [add_comm]
      exact Real.add_one_le_exp _

end
end EulerCover
