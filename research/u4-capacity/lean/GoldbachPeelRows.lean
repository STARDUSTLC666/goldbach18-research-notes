import GoldbachAvoidScale

/-!
# A row deletion uses exactly its reciprocal prime cost
-/

namespace PeelRows
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows AvoidScale FreeCoverage

abbrev Marks := Finset (ℕ × ℕ)

def table (B : Marks) (p : ℕ) := (range p).filter fun r => (p,r) ∈ B

def cost (N : ℕ) (B : Marks) := mass (primes N) (table B)

def keep (N : ℕ) (S : Finset ℕ) (B : Marks) := S.filter fun n => avoids (primes N) (table B) n

theorem retained {N n : ℕ} {S : Finset ℕ} {B : Marks} :
    n ∈ keep N S B ↔ n ∈ S ∧ ∀ p ∈ primes N, (p,n % p) ∉ B := by
  rw [keep,mem_filter]
  refine and_congr_right fun _ => ⟨fun h p hp hx => h p hp ?_,fun h p hp hx => h p hp ?_⟩
  · exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n (Nat.mem_primesLE.mp hp).2.pos),hx⟩
  · exact (mem_filter.mp hx).2

theorem next {N p r : ℕ} {B : Marks} (hp : p ∈ primes N) (hr : r < p)
    (h : (p,r) ∉ B) : cost N (insert (p,r) B) = cost N B + 1/(p:ℝ) := by
  have h₁ (q : ℕ) (_ : q ∈ primes N) :
      freq (table (insert (p,r) B)) q = freq (table B) q +
        if q = p then 1/(p:ℝ) else 0 := by
    by_cases he : q = p
    · subst q
      have hu : table (insert (p,r) B) p = insert r (table B p) := by
        ext a
        simp only [table,mem_filter,mem_insert,Prod.mk.injEq,mem_range]
        grind
      have hn : r ∉ table B p := fun hx => h (mem_filter.mp hx).2
      rw [ite_eq_left rfl,freq,hu,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,add_div,freq]
    have hu : table (insert (p,r) B) q = table B q := by
      ext a
      simp [table,he]
    rw [ite_eq_right he,add_zero,freq,hu,freq]
  unfold cost mass
  rw [sum_congr rfl h₁,sum_add_distrib,Finset.sum_ite_eq' _ p,ite_eq_left hp]

theorem loss {N p r : ℕ} (S : Finset ℕ) (B : Marks) :
    ((keep N S B).card:ℝ) ≤ (keep N S (insert (p,r) B)).card +
      ((row p (keep N S B) r).card:ℝ) := by
  have hi : keep N S B ⊆ keep N S (insert (p,r) B) ∪ row p (keep N S B) r := by
    intro n hn
    by_cases he : n % p = r
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,he⟩)
    obtain ⟨hS,h⟩ := retained.mp hn
    refine mem_union_left _ (retained.mpr ⟨hS,?_⟩)
    intro q hq hx
    rcases mem_insert.mp hx with h'|h'
    · obtain ⟨rfl,hr⟩ := Prod.mk.injEq _ _ _ _ |>.mp h'
      exact he hr
    exact h q hq h'
  exact_mod_cast (card_le_card hi).trans (card_union_le _ _)

theorem trivial_marks (N : ℕ) (S : Finset ℕ) :
    cost N ∅ = 0 ∧ keep N S ∅ = S := by
  refine ⟨by simp [cost,mass,freq,table],?_⟩
  ext n
  simp [retained]

end
end PeelRows
