import GoldbachFanFinal

/-!
# Integer translations represented by nonnegative offsets from N
-/

namespace ShiftCode
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open RootLengths

def moves (N q : ℕ) := (Icc 0 (2*N)).filter fun u => u ≡ N [MOD q]
def step (N u a : ℕ) := a+u-N
def usable (N : ℕ) (D : Finset ℕ) (a u : ℕ) := N ≤ a+u ∧ step N u a ∈ D
def fiber (q : ℕ) (D : Finset ℕ) (r : ℕ) := D.filter fun d => d % q = r

variable {N q a u : ℕ} {D : Finset ℕ}

theorem size (hle : q ≤ N) :
    ((moves N q).card:ℝ) * q ≤ 3*N := by
  have h : (moves N q).card ≤ (range (2*N/q+1)).card := by
    apply card_le_card_of_injOn (fun u => u/q)
    · intro t ht
      have hn := (mem_Icc.mp (mem_filter.mp ht).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hn))
    intro x hx y hy he
    have hm : x % q = y % q := ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    change x/q = y/q at he
    exact (Nat.mod_add_div x q).symm.trans (by rw [hm,he,Nat.mod_add_div])
  rw [card_range] at h
  have hi := Nat.mul_le_mul_right q h
  rw [Nat.add_mul,one_mul] at hi
  have ht := Nat.div_mul_le_self (2*N) q
  exact_mod_cast (show (moves N q).card * q ≤ 3*N by omega)

theorem valid (hu : u ∈ moves N q) (h : N ≤ a+u) :
    step N u a ≡ a [MOD q] := by
  have he := (mem_filter.mp hu).2.add_left a
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl N)
  rwa [step,Nat.sub_add_cancel h]

theorem choices (hd : ∀ d ∈ D, d < N) (ha : a < N) (q : ℕ) :
    (fiber q D (a % q)).card ≤ ((moves N q).filter (usable N D a)).card := by
  apply card_le_card_of_injOn (fun d => d+N-a)
  · intro d h
    obtain ⟨he,hr⟩ := mem_filter.mp h
    have hl := hd d he
    have hu : d+N-a ≡ N [MOD q] := by
      apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl a)
      rw [Nat.add_sub_of_le (by omega : a ≤ d+N)]
      exact (show d ≡ a [MOD q] from hr).add_right N
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,by dsimp;omega⟩,hu⟩,?_⟩
    change usable N D a (d+N-a)
    unfold usable step
    rw [Nat.add_sub_of_le (by omega : a ≤ d+N),Nat.add_sub_cancel]
    exact ⟨by omega,he⟩
  intro x _ y _ h
  change x+N-a = y+N-a at h
  omega

end
end ShiftCode
