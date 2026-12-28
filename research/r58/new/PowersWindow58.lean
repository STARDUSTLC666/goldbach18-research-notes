import PowersExact58
import BootSymbol57
/-! Link the state cost criterion to the R57 observation interface. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
namespace Goldbach18.Powers58
open Finset Function Port56.Profile57
variable {k b n : ℕ}

def Dom (b n : ℕ) : Prop := 1 ≤ n ∧ n+3 ≤ b
def label (n : ℕ) := (n+3).Prime
abbrev window (k b : ℕ) := Classify k (Dom b) label

theorem compat : symbolic k b ↔ window k b := by
  have same (f : Fin k → Fin k) (n : ℕ) : wave f n = f^[n] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext x
      rw [iterate_succ_apply', ← ih]
      rfl
  constructor
  · rintro ⟨f,read,h⟩
    refine ⟨f,read,?_⟩
    intro i hi
    have z := h (i+3) (Nat.add_le_add_right hi.1 3) hi.2
    rw [Nat.add_sub_cancel,same] at z
    exact z
  rintro ⟨f,read,h⟩
  refine ⟨f,read,?_⟩
  intro q l u
  rw [same]
  have z := h (q-3) ⟨by omega,by omega⟩
  unfold label at z
  rwa [Nat.sub_add_cancel (by omega : 3 ≤ q)] at z

lemma down (h : window k b) (l : n ≤ b) : window k n := by
  obtain ⟨f,r,ok⟩ := h
  exact ⟨f,r,fun i hi => ok _ ⟨hi.1,hi.2.trans l⟩⟩

instance decLinked (k : ℕ) (S : Finset ℕ) (i j : ℕ) : Decidable (linked k S i j) := by
  unfold linked
  infer_instance

lemma refute (hk : 0 < k) (M : List (ℕ × ℕ))
    (actual : ∀ z ∈ M, (4 ≤ z.1 ∧ z.1 ≤ b) ∧ (4 ≤ z.2 ∧ z.2 ≤ b) ∧
      ¬ (z.1.Prime ↔ z.2.Prime))
    (hits : ∀ S ∈ parts k k, S.Nonempty → ∃ z ∈ M, linked k S (z.1-3) (z.2-3)) :
    ¬window k b := by
  intro a
  obtain ⟨S,h,u⟩ := (criterion hk).mp a
  obtain ⟨⟨i,j⟩,mem,eq⟩ := hits S (full_list h) h.1
  obtain ⟨⟨l,r⟩,⟨x,y⟩,bad⟩ := actual _ mem
  dsimp only at l r x y bad eq
  have z := u (i-3) (j-3) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ eq
  unfold label at z
  rw [Nat.sub_add_cancel (by omega : 3 ≤ i),Nat.sub_add_cancel (by omega : 3 ≤ j)] at z
  exact bad z

lemma make {S : Finset ℕ} (hk : 0 < k) (h : fits k S)
    (ok : ∀ i j, 4 ≤ i → i < j → j ≤ b → k-cost S ≤ i-3 →
      (∀ d ∈ S, d ∣ j-i) → (i.Prime ↔ j.Prime)) : window k b := by
  apply (criterion hk).mpr
  refine ⟨S,h,?_⟩
  have ordered (i j : ℕ) (a : Dom b i) (d : Dom b j) (lt : i < j)
      (l : k-cost S ≤ i) (e : ∀ p ∈ S, i % p = j % p) : label i ↔ label j := by
    apply ok (i+3) (j+3) (Nat.add_le_add_right a.1 3) (by omega) d.2 (by omega)
    intro p hp
    rw [show j+3-(i+3)=j-i by omega]
    exact (Nat.modEq_iff_dvd' lt.le).mp (e p hp)
  rintro i j di dj (rfl | ⟨a,b,e⟩)
  · rfl
  rcases lt_trichotomy i j with l|rfl|l
  · exact ordered i j di dj l a e
  · rfl
  exact (ordered j i dj di l b (fun p hp => (e p hp).symm)).symm

end Goldbach18.Powers58
#print axioms Goldbach18.Powers58.compat
#print axioms Goldbach18.Powers58.refute
#print axioms Goldbach18.Powers58.make
