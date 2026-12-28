import KitExact56
import KitLists56
/-! Minimal pairs: 437 for the unassisted conflict condition,
121 for actual readers. In both cases the optimal pair is unique. -/
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 12000
namespace Goldbach18.Port56.Kit
open Finset
variable {x y : ℕ} {S : Finset ℕ}

theorem min_card (low : ∀ q∈S, 2≤q) (h : catches S) : 2≤S.card := by
  obtain ⟨i,si,j,sj,_,lt,_,_⟩ := (criterion low).mp h 1 (by decide)
  have mi : i∈S := (mem_insert.mp si).resolve_left (by omega)
  have mj : j∈S := (mem_insert.mp sj).resolve_left (by omega)
  exact one_lt_card.mpr ⟨i,mi,j,mj,lt.ne⟩

theorem first_six (lt : x<y) (h : separates (insert 2 {x,y})) :
    8≤x ∧ 2 ∣ y-x ∧ 3 ∣ y-x ∧ 4 ∣ y-x ∧ 5 ∣ y-x ∧ 6 ∣ y-x := by
  have u (a : ℕ) (lo : 1≤a) (hi : a≤6) : conflict a x y := by
    obtain ⟨i,si,j,sj,H⟩ := h a (mem_Icc.mpr ⟨lo,by omega⟩)
    simp only [mem_insert,mem_singleton] at si sj
    have l := H.1
    have d := H.2.1
    rwa [show x=i by omega,show y=j by omega]
  exact ⟨(u 1 le_rfl (by decide)).1,(u 2 (by decide) (by decide)).2.2.1,
    (u 3 (by decide) (by decide)).2.2.1,(u 4 (by decide) (by decide)).2.2.1,
    (u 5 (by decide) (by decide)).2.2.1,(u 6 (by decide) le_rfl).2.2.1⟩

theorem last_period : ∀ i : Fin 62, 8 ≤ i.val →
    separates (insert 2 {i.val,i.val+60}) → i.val=61 := by decide +kernel

theorem exact_pair (lo : 2≤x) (lt : x<y) (hi : y≤121) :
    catches {x,y} ↔ x=61 ∧ y=121 := by
  constructor
  · intro h
    have H := (criterion (S:={x,y}) (by simp;omega)).mp h
    have limits := first_six lt H
    have eq : y=x+60 := by omega
    subst y
    have := last_period ⟨x,by omega⟩ limits.1 H
    exact ⟨this,by change x=61 at this;omega⟩
  rintro ⟨rfl,rfl⟩
  exact pair121

theorem plain_pair (lt : x<y) (hi : y≤437) :
    separates {x,y} ↔ x=17 ∧ y=437 := by
  constructor
  · intro h
    have u (a : ℕ) (lo : 1≤a) (hi : a≤7) : conflict a x y := by
      obtain ⟨i,si,j,sj,H⟩ := h a (mem_Icc.mpr ⟨lo,hi⟩)
      simp only [mem_insert,mem_singleton] at si sj
      have d := H.2.1
      rwa [show x=i by omega,show y=j by omega]
    have a := u 1 le_rfl (by decide)
    have b := (u 3 (by decide) (by decide)).2.2.1
    have c := (u 4 (by decide) (by decide)).2.2.1
    have d := (u 5 (by decide) (by decide)).2.2.1
    have e := (u 7 (by decide) le_rfl).2.2.1
    have z : y=x+420 := by omega
    subst y
    have pos := a.1
    have bound : x≤17 := by omega
    clear h u b c d e
    interval_cases x <;> revert a <;> decide +kernel
  rintro ⟨rfl,rfl⟩
  decide +kernel

end Goldbach18.Port56.Kit
#print axioms Goldbach18.Port56.Kit.min_card
#print axioms Goldbach18.Port56.Kit.exact_pair
#print axioms Goldbach18.Port56.Kit.plain_pair
