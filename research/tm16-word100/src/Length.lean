import Control
import Collide
/-! The number of P labels at the first completed match is unambiguous.
The same first match shares its local slot block with an earlier Q. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace TM16.Bridge
open ZeroStart S

theorem gapFree {n u : ℕ} (e : trace u=some (phase_finishWord n))
    {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ 8) : tag (u+i) ≠ M := by
  intro m
  have a := atOffset e i
  rw [m] at a
  change (iter step (view (settle 0 (n-3) [] [false,false])) i).map Prod.fst=some M at a
  rw [iterView] at a
  have bad : zTag (settle 0 (n-3) [] [false,false]) i=some M := by
    unfold zTag
    cases x : iter (tick prog) (settle 0 (n-3) [] [false,false]) i <;> rw [x] at a <;> exact a
  have no : zTag (settle 0 (n-3) [] [false,false]) i ≠ some M := by
    interval_cases i <;> intro h <;> apply S.noConfusion (Option.some.inj h)
  exact no bad

theorem atFirst {t u n : ℕ} (f : firstHit t)
    (pos : 0 < n) (ev : n%2=0) (read : pattern u n) (eq : t=u+9+n) :
    Least n ∧ trace t=some (output n) ∧ n^2+908 ≤ 4*t := by
  obtain ⟨m,b,p,c⟩ := decode ((firstSame t).mp f)
  obtain ⟨v,a,d,e⟩ := sync b
  have same : t=v+m+9 := by
    have z := (firstSame t).mp f
    exact Nat.le_antisymm (le_of_not_gt fun r => z.2 _ r d.1)
      (le_of_not_gt fun r => d.2 _ r z.1)
  have vu : v ≤ u := le_of_not_gt fun r => a.2 _ r (parityHit pos ev read)
  have w : pattern v m := by
    have j : Word (m-1) (phase_finishWord m) :=
      (markAt _ _ _ _).mpr (by have := small b.1; omega)
    have r := (matchesIff _ _ _ e).mpr j
    rw [show m-1+1=m by have := small b.1; omega] at r
    exact r
  have uv : u ≤ v := by
    by_contra! r
    by_cases j : u ≤ v+8
    · have bad := gapFree e (i:=u-v) (by omega) (by omega)
      rw [show v+(u-v)=u by omega] at bad
      exact bad read.1
    have x := w.2.2.2.1 (u-(v+9)) (by omega)
    rw [show v+9+(u-(v+9))=u by omega,read.1] at x
    contradiction
  have mn : m=n := by omega
  subst m
  exact ⟨b,p,c⟩

theorem rawBarrier {t u n : ℕ} (f : firstHit t)
    (pos : 0 < n) (ev : n%2=0) (read : pattern u n) (eq : t=u+9+n) :
    ∃ j,Twin j t n ∧ statesAt (n-3) (n-4) j=statesAt (n-3) (n-4) t ∧
      slotsAt (n-3) (n-5) j=slotsAt (n-3) (n-5) t := by
  have a := (atFirst f pos ev read eq).1
  obtain ⟨j,h⟩ := twins a ((firstSame t).mp f)
  exact ⟨j,h,sameStates h le_rfl le_rfl,sameSlots h le_rfl le_rfl⟩

end TM16.Bridge
#print axioms TM16.Bridge.atFirst
#print axioms TM16.Bridge.rawBarrier
