import RelayCycle
import RepeatSearch
import RestartCover
/-! Pair views on a two-way infinite tape. The eight initial marks and
the extreme marks in every subsequent row are given in head coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Relay.Search
open Repeat

def input (p q : ℕ) := view (pair p q [] [])
def seed := input 3 3

theorem read (p q : ℕ) (r : Bits) (h : AllZero r) (u : ℤ) :
    (view (pair p q [] r)).2 u=true ↔
      (-(p : ℤ)≤u ∧ u≤0) ∨ (2≤u ∧ u≤(q : ℤ)+2) := by
  cases u with
  | negSucc i =>
    change (rep true p (zero 2 []))[i]?.getD false = true ↔ _
    rw [read_rep,allZero_zero 2 allZero_nil]
    simp only [Bool.false_eq_true, and_false, or_false, and_true]
    omega
  | ofNat i =>
    rw [Int.ofNat_eq_natCast]
    cases i with
    | zero =>
      change true=true ↔ _
      exact ⟨fun _ => Or.inl ⟨by omega,by omega⟩,fun _ => rfl⟩
    | succ i =>
      cases i with
      | zero =>
        change false=true ↔ _
        constructor
        · intro e;contradiction
        omega
      | succ i =>
        change (rep true (q+1) (zero 2 r))[i]?.getD false=true ↔ _
        rw [read_rep,allZero_zero 2 h]
        simp only [Bool.false_eq_true, and_false, or_false, and_true]
        omega

theorem padded (p q : ℕ) : view (pair p q [] [false,false])=input p q := by
  apply Prod.ext
  · rfl
  funext i
  apply Bool.eq_iff_iff.mpr
  exact (read p q _ (allZero_zero 2 allZero_nil) i).trans (read p q _ allZero_nil i).symm

theorem initial :
    seed.1=15 ∧ ∀ u, seed.2 u=true ↔ (-3≤u ∧ u≤0) ∨ (2≤u ∧ u≤5) :=
  ⟨rfl,fun u => read 3 3 _ allZero_nil u⟩

theorem support : Repeat.inside seed 3 5 := by
  intro i h
  have := (initial.2 i).mp h
  omega

theorem width (p q : ℕ) :
    ∃ u v, (input p q).2 u=true ∧ (input p q).2 v=true ∧ v-u=((p+q : ℕ) : ℤ)+2 := by
  refine ⟨-(p : ℤ),(q : ℤ)+2,?_,?_,by omega⟩
  · exact (read p q _ allZero_nil _).mpr (.inl ⟨by omega,by omega⟩)
  exact (read p q _ allZero_nil _).mpr (.inr ⟨by omega,by omega⟩)

end TM17.Relay.Search
#print axioms TM17.Relay.Search.initial
#print axioms TM17.Relay.Search.width
