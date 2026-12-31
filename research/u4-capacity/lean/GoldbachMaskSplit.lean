import GoldbachPeelCore

/-!
# Signed splitting on two samples with exactly the same congruence restrictions
-/

namespace MaskSplit
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows

def cut (U : Finset ℕ) (P : Finset ℕ) (R : Table) (m a : ℕ) :=
  U.filter fun n => n ≡ a [MOD m] ∧ avoids P R n

def gap (D A P : Finset ℕ) (R : Table) (m a : ℕ) :=
  ((cut D P R m a).card:ℝ) - (cut A P R m a).card

theorem split {m p : ℕ} (U : Finset ℕ) (P : Finset ℕ) (R : Table) (a : ℕ)
    (hc : m.Coprime p) (hr : R p ⊆ range p) :
    let b := fun r => (Nat.chineseRemainder hc a r).val
    ((cut U (insert p P) R m a).card:ℝ) +
        (∑ r ∈ R p, ((cut U P R (m*p) (b r)).card:ℝ)) =
        (cut U P R m a).card := by
  let S := cut U P R m a
  let T := S.filter fun n => n % p ∈ R p
  let b (r : ℕ) := (Nat.chineseRemainder hc a r).val
  have ht : T ⊆ S := filter_subset _ _
  have he : cut U (insert p P) R m a = S \ T := by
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
      cut U P R (m*p) (b r) = T.filter (fun n => n % p = r) := by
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
    simp only [S,T,cut,mem_filter,h₃]
    grind
  have hsum : (∑ r ∈ R p, ((cut U P R (m*p) (b r)).card:ℝ)) = T.card := by
    have hmap : ∀ n ∈ T, n % p ∈ R p := fun _ hn => (mem_filter.mp hn).2
    rw [sum_congr (s₁:=R p) rfl (g:=fun r => ((T.filter (fun n => n % p = r)).card:ℝ))
      (fun r h => by rw [hf r h])]
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      sum_fiberwise_of_maps_to (g:=fun n => n % p) hmap (fun _ => (1:ℝ))
  change ((cut U (insert p P) R m a).card:ℝ) +
      (∑ r ∈ R p, ((cut U P R (m*p) (b r)).card:ℝ)) = S.card
  rw [he,hsum]
  exact_mod_cast card_sdiff_add_card_eq_card ht

theorem signed {m p : ℕ} (D A P : Finset ℕ) (R : Table) (a : ℕ)
    (hc : m.Coprime p) (hr : R p ⊆ range p) :
    ∃ b : ℕ → ℕ, gap D A (insert p P) R m a =
      gap D A P R m a - ∑ r ∈ R p, gap D A P R (m*p) (b r) := by
  let b (r : ℕ) := (Nat.chineseRemainder hc a r).val
  have h (U : Finset ℕ) := split U P R a hc hr
  refine ⟨b,?_⟩
  unfold gap
  rw [sum_sub_distrib,← h D,← h A]
  ring

theorem repeat_prime {m p : ℕ} (U P : Finset ℕ) (R : Table) (a : ℕ) (hd : p ∣ m) :
    cut U (insert p P) R m a = if a % p ∈ R p then ∅ else cut U P R m a := by
  ext n
  have he (h : n ≡ a [MOD m]) : n % p = a % p := h.of_dvd hd
  split <;> simp only [cut,mem_filter,notMem_empty] <;>
    simp only [avoids,forall_mem_insert] <;> grind

end
end MaskSplit
