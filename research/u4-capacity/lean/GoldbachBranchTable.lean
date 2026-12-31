import GoldbachRowUniform

/-!
# An adaptive second residue after every first hit
-/

namespace BranchTable
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RowIncidence FreeCoverage FreeThreshold RowUniform PrimeFamilies
  EulerBounds ClassParameters ExplicitCertificates
open MarkedUniform (levelZ)

def primes (N : ℕ) := (cutoff N).primesLE
def keys (N : ℕ) := insert 1 (primes N)

structure Table where
  skip : ℕ → Finset ℕ
  mark : ℕ → ℕ → ℕ

def usable (N : ℕ) (a : Table) (m p : ℕ) : Prop :=
  p ∈ primes N ∧ p ≠ 2 ∧ ¬p ∣ m ∧ p ∉ a.skip m

def valid (N : ℕ) (a : Table) : Prop :=
  ∀ m ∈ keys N, ∀ p, usable N a m p → ¬ p ∣ a.mark m p

def blocked (N : ℕ) (a : Table) (m : ℕ) :=
  (primes N).filter fun p => ¬usable N a m p

def budget (N : ℕ) (a : Table) :=
  ∑ m ∈ keys N, E (blocked N a m) / m.totient

def hit (N : ℕ) (a : Table) (m n : ℕ) : Prop :=
  ∃ p, usable N a m p ∧ n ≡ a.mark m p [MOD p]

def stranded (N : ℕ) (a : Table) (S : Finset ℕ) (m : ℕ) :=
  (row m S (a.mark 1 m % m)).filter fun n => ¬hit N a m n

def ready (N : ℕ) (a : Table) (n : ℕ) : Prop :=
  hit N a 1 n ∧ ∀ p, usable N a 1 p → n ≡ a.mark 1 p [MOD p] → hit N a p n

theorem size {N : ℕ} (hz : 1 ≤ levelZ N) (hz' : levelZ N ^ 2 ≤ level N) :
    cutoff N ≤ level N := by
  have h : cutoff N ≤ levelZ N := by
    unfold levelZ
    rcases (cutoff N).eq_zero_or_pos with he|he
    · simp [he]
    exact le_self_pow₀ he (by decide)
  exact (h.trans (le_self_pow₀ hz (by decide : 2 ≠ 0))).trans hz'

theorem prime {N p : ℕ} (hp : p ∈ primes N) : p.Prime := (Nat.mem_primesLE.mp hp).2

theorem positive {N m : ℕ} (hm : m ∈ keys N) : 1 ≤ m := by
  rcases mem_insert.mp hm with h|h
  · exact h.ge
  exact (prime h).pos

theorem subset {N : ℕ} (hz : 1 ≤ levelZ N) (hz' : levelZ N ^ 2 ≤ level N) :
    keys N ⊆ mods N := by
  have hx := (one_le_pow₀ hz).trans hz'
  intro m hm
  refine mem_Icc.mpr ⟨positive hm,?_⟩
  rcases mem_insert.mp hm with h|h
  · exact h.le.trans (one_le_pow₀ hx)
  exact ((Nat.mem_primesLE.mp h).1.trans (size hz hz')).trans (le_self_pow₀ hx (by decide))

theorem fits {N : ℕ} {S : Finset ℕ} {a : Table} (ha : valid N a) :
    cost N (keys N) (stranded N a S) ≤ budget N a := by
  refine sum_le_sum fun m hm => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hg : good (blocked N a m) := fun _ hp => prime (mem_filter.mp hp).1
  apply ClassParameters.mono hg
  intro p hp
  obtain ⟨hp,hpay⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp,fun hu => ?_⟩
  rcases hpay with h|h|h
  · exact hu.2.1 h
  · exact hu.2.2.1 h
  obtain ⟨n,hn,he⟩ := h _ (ha m hm p hu)
  exact (mem_filter.mp hn).2 ⟨p,hu,he⟩

theorem fails {N : ℕ} {S : Finset ℕ} (a : Table) :
    S.filter (fun n => ¬ready N a n) ⊆ (keys N).biUnion (stranded N a S) := by
  intro n hn
  obtain ⟨hn,hh⟩ := mem_filter.mp hn
  by_cases h : hit N a 1 n
  · have h' : ¬∀ p, usable N a 1 p → n ≡ a.mark 1 p [MOD p] → hit N a p n :=
      fun hd => hh ⟨h,hd⟩
    push Not at h'
    obtain ⟨p,hp,he,hb⟩ := h'
    exact mem_biUnion.mpr ⟨p,mem_insert_of_mem hp.1,mem_filter.mpr
      ⟨mem_filter.mpr ⟨hn,he⟩,hb⟩⟩
  exact mem_biUnion.mpr ⟨1,mem_insert_self _ _,mem_filter.mpr
    ⟨mem_filter.mpr ⟨hn,Nat.modEq_one⟩,h⟩⟩

theorem priced {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S : Finset ℕ, S ⊆ D ∨ S ⊆ A → rough (levelZ N) S → ∀ a : Table, valid N a →
    ∀ J : ℝ, budget N a ≤ J * log (log N) →
      (∑ m ∈ keys N, ((stranded N a S m).card:ℝ)) ≤
        (FreeMain.coeff C * J + 400) * PairedAsymptotic.scale N := by
  filter_upwards [RowUniform.sharp hc,ClassParameters.levels] with N hw hv
  intro D A hs ht S hS hr a ha J hj
  refine hw D A hs ht S hS _ (subset hv.1 hv.2.1) _ ?_ J ((fits ha).trans hj)
  intro m hm
  exact ⟨⟨_,mem_range.mpr (Nat.mod_lt _ (positive hm)),filter_subset _ _⟩,
    fun n hn => hr n (mem_filter.mp (mem_filter.mp hn).1).1⟩

end
end BranchTable
