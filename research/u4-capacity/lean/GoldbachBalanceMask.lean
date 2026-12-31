import GoldbachBalanceLocal

/-!
# Exact factorization for every polynomial in the prime divisibility indicators
-/

namespace BalanceMask
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open BalanceLocal ProductMean ProductWeights ProductSum ProductAtoms PrimeFamilies

def zeros : AvoidRows.Table := fun _ => {0}

def binaryAt (p : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ n m : ℕ, (n % p = 0 ↔ m % p = 0) → f n = f m

def expansion (P : Finset ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ (ι : Type) (I : Finset ι) (g : ι → ℕ → ℕ → ℝ),
    (∀ n, f n = ∑ i ∈ I, tensor P (g i) n) ∧
    ∀ i ∈ I, ∀ p ∈ P, binaryAt p (g i p)

def neutral (p : ℕ) (w : ℕ → ℝ) : Prop :=
  PeriodicAt p w ∧ ∑ n ∈ units p, w n = ((p:ℝ)-1)*w 0

theorem sieve (P : Finset ℕ) (z : ℕ) : expansion P (linear P zeros z) := by
  refine ⟨Finset ℕ,cuts P z,atom zeros,fun _ => rfl,?_⟩
  intro i _ p _ n m h
  simp only [atom,bias,zeros,mem_singleton,h]

theorem square {P : Finset ℕ} {f : ℕ → ℝ} (h : expansion P f) :
    expansion P (fun n => (f n)^2) := by
  obtain ⟨ι,I,g,he,hb⟩ := h
  refine ⟨ι × ι,I ×ˢ I,fun i p n => g i.1 p n * g i.2 p n,?_,?_⟩
  · intro n
    dsimp only
    rw [sq,he,sum_product,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => (prod_mul_distrib).symm
  intro i hi p hp n m h
  obtain ⟨h₁,h₂⟩ := mem_product.mp hi
  exact congrArg₂ (· * ·) (hb _ h₁ _ hp n m h) (hb _ h₂ _ hp n m h)

theorem local_mean {p : ℕ} {f w : ℕ → ℝ} (hp : p.Prime) (hf : binaryAt p f)
    (hw : neutral p w) : mean p (fun n => f n*w n) = mean p f * w 0 := by
  have h (n : ℕ) (hn : n ∈ units p) : f n = f 1 := by
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hn
    apply hf
    rw [Nat.mod_eq_of_lt (mem_range.mp h₂),Nat.mod_eq_of_lt hp.one_lt]
    simp [h₁]
  have he : insert 0 (units p) = range p := insert_erase (mem_range.mpr hp.pos)
  have hi : 0 ∉ units p := notMem_erase _ _
  rw [mean,mean,← he,sum_insert hi,sum_insert hi,
    sum_congr rfl (fun n hn => congrArg (fun x => x*w n) (h n hn)),sum_congr rfl h,
    ← mul_sum,hw.2,sum_const,nsmul_eq_mul,count hp]
  ring

theorem preserve {P : Finset ℕ} {f : ℕ → ℝ} {w : ℕ → ℕ → ℝ}
    (hg : good P) (hf : expansion P f) (hw : ∀ p ∈ P, neutral p (w p)) :
    mean (value P) (fun n => f n * tensor P w n) = mean (value P) f * tensor P w 0 := by
  obtain ⟨ι,I,g,he,hb⟩ := hf
  have h₀ : f = fun n => ∑ i ∈ I, tensor P (g i) n := funext he
  have h₁ : (fun n => f n * tensor P w n) =
      fun n => ∑ i ∈ I, tensor P (fun p j => g i p j * w p j) n := by
    funext n
    rw [he,sum_mul]
    exact sum_congr rfl fun i _ => (prod_mul_distrib).symm
  rw [h₁,h₀,average_sum,average_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hp (p : ℕ) (h : p ∈ P) : PeriodicAt p (g i p) := by
    intro n m e
    exact hb i hi p h n m (by rw [show n % p = m % p from e])
  rw [formula hg _ (fun p h n m e => congrArg₂ (· * ·) (hp p h _ _ e) ((hw p h).1 _ _ e)),
    formula hg _ hp,tensor,← prod_mul_distrib]
  exact prod_congr rfl fun p h => local_mean (hg p h) (hb i hi p h) (hw p h)

end
end BalanceMask
