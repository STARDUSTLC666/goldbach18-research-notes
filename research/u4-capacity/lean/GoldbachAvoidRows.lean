import GoldbachBranchRemaining

/-!
# Counting a system of arbitrary forbidden residues in a progression
-/

namespace AvoidRows
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

abbrev Table := ℕ → Finset ℕ

def avoids (P : Finset ℕ) (R : Table) (n : ℕ) : Prop :=
  ∀ p ∈ P, n % p ∉ R p

def left (N : ℕ) (P : Finset ℕ) (R : Table) (m a : ℕ) :=
  (range N).filter fun n => n ≡ a [MOD m] ∧ avoids P R n

def freq (R : Table) (p : ℕ) : ℝ := (R p).card / (p:ℝ)

def mass (P : Finset ℕ) (R : Table) := ∑ p ∈ P, freq R p

def density (P : Finset ℕ) (R : Table) := ∏ p ∈ P, (1 - freq R p)
def growth (P : Finset ℕ) (R : Table) := ∏ p ∈ P, (1 + 2 * freq R p)

theorem rate {R : Table} {p : ℕ} (hp : 0 < p) (hr : R p ⊆ range p) :
    0 ≤ freq R p ∧ freq R p ≤ 1 := by
  refine ⟨by unfold freq; positivity,?_⟩
  exact (div_le_one (Nat.cast_pos.mpr hp)).mpr
    (Nat.cast_le.mpr ((card_le_card hr).trans_eq (card_range _)))

theorem count {N m : ℕ} (hm : 1 ≤ m) (a : ℕ) (R : Table) :
    |((left N ∅ R m a).card:ℝ) - (N:ℝ)/m| ≤ 1 := by
  have he : left N ∅ R m a = UniformSieve.cell N m (a % m) := by
    ext n
    simp [left,avoids,UniformSieve.cell,Nat.ModEq]
  rw [he,abs_le]
  have h := UniformSieve.cell_bounds (N:=N) (Nat.mod_lt a hm)
  constructor <;> linarith

theorem split {m p : ℕ} (N : ℕ) (P : Finset ℕ) (R : Table) (a : ℕ)
    (hc : m.Coprime p) (hr : R p ⊆ range p) :
    ∃ b : ℕ → ℕ,
      ((left N (insert p P) R m a).card:ℝ) +
        (∑ r ∈ R p, ((left N P R (m*p) (b r)).card:ℝ)) =
        (left N P R m a).card := by
  let S := left N P R m a
  let T := S.filter fun n => n % p ∈ R p
  let b (r : ℕ) := (Nat.chineseRemainder hc a r).val
  have ht : T ⊆ S := filter_subset _ _
  have he : left N (insert p P) R m a = S \ T := by
    ext n
    constructor
    · intro hn
      obtain ⟨hn,ha,h⟩ := mem_filter.mp hn
      have hS : n ∈ S := mem_filter.mpr ⟨hn,ha,fun q hq => h q (mem_insert_of_mem hq)⟩
      exact Finset.mem_sdiff.mpr ⟨hS,fun ht => h p (mem_insert_self _ _) (mem_filter.mp ht).2⟩
    intro hn
    obtain ⟨hS,hT⟩ := Finset.mem_sdiff.mp hn
    have hm := mem_filter.mp hS
    refine mem_filter.mpr ⟨hm.1,hm.2.1,?_⟩
    intro q hq
    rcases mem_insert.mp hq with he|hq
    · subst q
      exact fun hx => hT (mem_filter.mpr ⟨hS,hx⟩)
    exact hm.2.2 q hq
  have hf (r : ℕ) (h : r ∈ R p) :
      left N P R (m*p) (b r) = T.filter (fun n => n % p = r) := by
    have h₁ : b r ≡ a [MOD m] := (Nat.chineseRemainder hc a r).property.1
    have h₂ : b r ≡ r [MOD p] := (Nat.chineseRemainder hc a r).property.2
    ext n
    have h₃ : n ≡ b r [MOD m*p] ↔ n ≡ a [MOD m] ∧ n % p = r := by
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
      have ha : n ≡ b r [MOD m] ↔ n ≡ a [MOD m] :=
        ⟨fun x => x.trans h₁,fun x => x.trans h₁.symm⟩
      have hb : n ≡ b r [MOD p] ↔ n ≡ r [MOD p] :=
        ⟨fun x => x.trans h₂,fun x => x.trans h₂.symm⟩
      rw [ha,hb]
      unfold Nat.ModEq
      rw [Nat.mod_eq_of_lt (mem_range.mp (hr h))]
    simp only [S,T,left,mem_filter,h₃]
    grind
  have hsum : (∑ r ∈ R p, ((left N P R (m*p) (b r)).card:ℝ)) = T.card := by
    have hmap : ∀ n ∈ T, n % p ∈ R p := fun _ hn => (mem_filter.mp hn).2
    rw [sum_congr (s₁:=R p) rfl (g:=fun r => ((T.filter (fun n => n % p = r)).card:ℝ))
      (fun r h => by rw [hf r h])]
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      sum_fiberwise_of_maps_to (g:=fun n => n % p) hmap (fun _ => (1:ℝ))
  refine ⟨b,?_⟩
  rw [he,hsum]
  exact_mod_cast card_sdiff_add_card_eq_card ht

end
end AvoidRows
