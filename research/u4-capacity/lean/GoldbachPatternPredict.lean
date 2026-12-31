import GoldbachPatternKL

/-!
# Predicting residues by lists indexed by divisibility patterns

Each prediction rule may depend on the swap. Its budget is its mean number
of admissible residues under the reference law on patterns.
-/

namespace PatternPredict
open Filter Finset Real PatternTransfer PatternLaw PatternAtoms ClassCapacity CleanRows
  ProfileDivisors ProfileTransfer SwapAveraging CharacterTransfer PairedAsymptotic MaskCapacity PatternEvent PatternScore MaskAverage
open scoped Classical
noncomputable section

abbrev Rule := Finset ℕ → Finset ℕ

def accepted (q : ℕ) (W : Finset ℕ) (f : Rule) :=
  (space q W).filter fun v => v.1 ∈ f v.2

def meanLength (q : ℕ) (W : Finset ℕ) (f : Rule) :=
  ∑ H ∈ W.powerset, pattern W H * ((units q ∩ f H).card:ℝ)

def success (N q : ℕ) (W : Finset ℕ) (f : Rule) (S : Finset ℕ) :=
  S.filter fun n => n % q ∈ f (hits N W n)

theorem price (q : ℕ) (W : Finset ℕ) (f : Rule) :
    prob q W (accepted q W f) = meanLength q W f / q.totient := by
  rw [prob,accepted,sum_filter,space,sum_product_right,meanLength,sum_div]
  refine sum_congr rfl fun H _ => ?_
  simp only [atom]
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
  ring

theorem length_bound {N q k : ℕ} {W : Finset ℕ} {f : Rule}
    (he : Even N) (hw : legal N q W) (hk : ∀ H ⊆ W, (f H).card ≤ k) :
    meanLength q W f ≤ k := by
  calc
    _ ≤ ∑ H ∈ W.powerset, pattern W H * k := by
      refine sum_le_sum fun H hH => mul_le_mul_of_nonneg_left ?_
        (pattern_pos he hw (mem_powerset.mp hH)).le
      exact Nat.cast_le.mpr ((card_le_card inter_subset_right).trans (hk H (mem_powerset.mp hH)))
    _ = _ := by rw [← sum_mul,patterns_one,one_mul]

theorem predict {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ q : ℕ, 1 ≤ q → q ≤ level N → ∀ W : Finset ℕ, legal N q W →
    ∀ f : Rule, ((success N q W f (D ∪ A)).card:ℝ) ≤
      budget C N * (meanLength q W f / q.totient) + 534 * unitError N := by
  filter_upwards [PatternEvent.cover hc] with N h
  intro he D A hs ht q hq hQ W hw f
  rw [← price]
  refine h he D A hs ht q hq hQ W hw _ (filter_subset _ _) _ (filter_subset _ _) ?_
  exact fun _ hn hv => mem_filter.mpr ⟨hv,(mem_filter.mp hn).2⟩

theorem list_bound {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ q : ℕ, 1 ≤ q → q ≤ level N → ∀ W : Finset ℕ, legal N q W →
    ∀ f : Rule, ∀ k : ℕ, (∀ H ⊆ W, (f H).card ≤ k) →
    log N * k ≤ log (log N) * q.totient →
    ((success N q W f (D ∪ A)).card:ℝ) ≤ (128 * coeff C + 534) * scale N := by
  filter_upwards [PatternEvent.rare hc,ProfileSquares.asymptotics] with N h hn
  intro he D A hs ht q hq hQ W hw f k hk hcost
  have hp : log N * prob q W (accepted q W f) ≤ 1 * log (log N) := by
    rw [price,← mul_div_assoc,div_le_iff₀ (unit_pos hq),one_mul]
    exact (mul_le_mul_of_nonneg_left (length_bound he hw hk) (log_natCast_nonneg N)).trans hcost
  have hu := h he D A hs ht q hq hQ W hw _ (filter_subset _ _) 1 hp (success N q W f (D ∪ A))
    (filter_subset _ _) fun _ h' hv => mem_filter.mpr ⟨hv,(mem_filter.mp h').2⟩
  simpa only [mul_one] using hu

end
end PatternPredict
