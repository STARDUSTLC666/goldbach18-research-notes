import LowerProgression
/-! The exact lower correction in a window. If three divides the target
sum, both allowed classes modulo six contribute disjoint sets. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Gold32
open Finset Frontier Gold28
variable {n m L r : ℕ}

theorem weighted_class (ev : n%2=0) (lo : 2≤L) (hi : L+6*m+1≤n) (d : ℕ)
    (hr : r=1 ∨ r=5) (ok : r%3≠n%3) :
    ∃ S : Finset ℕ, pruneWeight d n * (Lens.tally (Lens.levels d) m false:ℚ) ≤ (S.card:ℚ) ∧
      ∀ a∈S, L≤a ∧ a<L+6*m ∧ a%6=r ∧ 2≤a ∧ 2≤n-a ∧ Clear d a (n-a) := by
  let s := L+(r+6-L%6)%6
  have sl : L≤s := Nat.le_add_right _ _
  have su : s<L+6 := by unfold s;omega
  have sr : s%6=r := by
    unfold s
    rw [Nat.add_mod_mod,←Nat.mod_add_mod,Nat.add_sub_of_le (by omega : L%6≤r+6),
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨T,h,t⟩ := weighted_progression n s m (good6 d)
  refine ⟨T.image (fun k => s+6*k),?_,?_⟩
  · have e : (T.image (fun k => s+6*k)).card = T.card :=
      card_image_of_injective _ (by intro i j e;dsimp only at e;omega)
    rwa [e]
  intro a ha
  obtain ⟨i,hi',rfl⟩ := mem_image.mp ha
  obtain ⟨im,u⟩ := t i hi'
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  intro p pr le
  have both : (s+6*i)%p≠0 ∧ (s+6*i)%p≠n%p := by
    by_cases p2 : p=2
    · subst p;omega
    by_cases p3 : p=3
    · subst p;omega
    exact u p (pr.five_le_of_ne_two_of_ne_three p2 p3) pr le
  refine ⟨fun b => both.1 (Nat.mod_eq_zero_of_dvd b),fun b => both.2 ?_⟩
  calc
    _ = (s+6*i+(n-(s+6*i)))%p := by
      rw [Nat.add_mod (s+6*i) (n-(s+6*i)),Nat.mod_eq_zero_of_dvd b,add_zero,Nat.mod_mod]
    _ = _ := by rw [Nat.add_sub_of_le (by omega)]

theorem weighted_window {n m L : ℕ} (ev : n%2=0) (lo : 2≤L) (hi : L+6*m+1≤n) (d : ℕ) :
    ∃ s : Finset ℕ, Gold28.pruneWeight d n * (Lens.tally (Lens.levels d) m false:ℚ) ≤ (s.card:ℚ) ∧
      ∀ a∈s, L≤a ∧ a<L+6*m ∧ Frontier.Clear d a (n-a) := by
  let r := if n%3=1 then 5 else 1
  have a : r=1 ∨ r=5 := by unfold r;split <;> omega
  have b : r%3≠n%3 := by unfold r;split <;> omega
  obtain ⟨S,h,u⟩ := weighted_class ev lo hi d a b
  refine ⟨S,h,fun i v => ?_⟩
  obtain ⟨l,w,_,_,_,c⟩ := u i v
  exact ⟨l,w,c⟩

theorem weighted_double (ev : n%2=0) (lo : 2≤L) (hi : L+6*m+1≤n) (d : ℕ)
    (h3 : n%3=0) :
    ∃ S : Finset ℕ, 2*pruneWeight d n * (Lens.tally (Lens.levels d) m false:ℚ) ≤ (S.card:ℚ) ∧
      ∀ a∈S, L≤a ∧ a<L+6*m ∧ Clear d a (n-a) := by
  obtain ⟨S,h,s⟩ := weighted_class (r:=1) ev lo hi d (.inl rfl) (by omega)
  obtain ⟨T,g,t⟩ := weighted_class (r:=5) ev lo hi d (.inr rfl) (by omega)
  have dis : Disjoint S T := by
    apply disjoint_left.mpr
    intro i x y
    exact (by decide : (1:ℕ)≠5) ((s i x).2.2.1.symm.trans (t i y).2.2.1)
  refine ⟨S∪T,?_,?_⟩
  · rw [card_union_of_disjoint dis,Nat.cast_add]
    linarith only [h,g]
  intro a ha
  rcases mem_union.mp ha with v|v
  · obtain ⟨l,w,_,_,_,c⟩ := s a v
    exact ⟨l,w,c⟩
  obtain ⟨l,w,_,_,_,c⟩ := t a v
  exact ⟨l,w,c⟩

end Gold32
#print axioms Gold32.weighted_class
#print axioms Gold32.weighted_window
#print axioms Gold32.weighted_double
