import ShiftTurn41
import Family41

/-! Blank starts cannot initialize the 19-role shift family.
All choices of polarity are covered. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Goldbach18.Mirror41
namespace Shift
variable {k : ℕ} {M : Machine k} (s : Shift M)

namespace Trace

theorem negative {t : ℕ} (turn : s.turns t) (ht : t ≤ 6)
    (hj : s.bj = false) (hc : act M s.qC false = none)
    (hu : EmptyMiss s s.u) (hv : EmptyMiss s s.v) (hw : EmptyMiss s s.w)
    {q : Fin k} (mem : q ∈ s.roles18) : EmptyMiss s q := by
  have k0 := negK s turn ht hj hc
  have f0 : act M s.qF false = some (true,false,s.qM) := by simpa [hj] using s.cF0
  have m0 : act M s.qM false = some (false,false,s.qG) := by simpa [hj] using s.cM0
  have n0 : act M s.qN false = some (false,true,s.qB) := by simpa [hj] using s.cN0
  have g : Lost s (box s.qG [] true []) :=
    fromG s [] (k0 _ (Or.inr (Or.inr rfl))) rfl rfl
  have b : Lost s (box s.qB [false,true] false []) := by
    apply left s s.cB0 _ _ 0 (by change false ≠ true; decide)
    apply left s m0 _ _ 0 (by change false ≠ true; decide)
    exact g
  have hn : EmptyMiss s s.qN := by
    apply right s n0 _ _ 0 (by change false ≠ true; decide)
    apply left s s.cB0 _ _ 0 (by change false ≠ true; decide)
    exact missM s []
  have hy : EmptyMiss s s.qY := by
    apply right s s.cY0 _ _ 0 (by change false ≠ true; decide)
    apply right s n0 _ _ 0 (by change false ≠ true; decide)
    exact b
  have hf : EmptyMiss s s.qF := by
    apply left s f0 _ _ 0 (by change false ≠ true; decide)
    exact missM s [true]
  have ha : EmptyMiss s s.qA := by
    cases hi : s.bi with
    | true =>
      have h : act M s.qA false = some (true,true,s.qA) := by simpa [hi] using s.cA1
      exact ray s h []
    | false =>
      have h : act M s.qA false = some (true,true,s.qK) := by simpa [hi] using s.cA0
      apply right s h _ _ 0 (by change false ≠ true; decide)
      exact k0 _ (Or.inr (Or.inl rfl))
  have hh : EmptyMiss s s.qH := by
    cases hi : s.bi with
    | true =>
      have h : act M s.qH false = some (false,false,s.qI) := by simpa [hi] using s.cH0
      apply left s h _ _ 0 (by change false ≠ true; decide)
      apply right s s.cI0 _ _ 0 (by change false ≠ true; decide)
      exact ha
    | false =>
      have h : act M s.qH false = some (true,false,s.qI) := by simpa [hi] using s.cH0
      have a : act M s.qA true = some (true,true,s.qA) := by simpa [hi] using s.cA1
      have a' : act M s.qA false = some (true,true,s.qK) := by simpa [hi] using s.cA0
      apply left s h _ _ 0 (by change false ≠ true; decide)
      apply right s s.cI0 _ _ 0 (by change false ≠ true; decide)
      apply right s a _ _ 1 (by change false ≠ true; decide)
      apply right s a' _ _ 0 (by change false ≠ true; decide)
      exact k0 _ (Or.inr (Or.inr rfl))
  have hl : EmptyMiss s s.qL := by
    cases hi : s.bi with
    | true =>
      have h : act M s.qL false = some (true,true,s.qL) := by simpa [hi] using s.cL1
      exact ray s h []
    | false =>
      have h : act M s.qL false = some (true,true,s.qF) := by simpa [hi] using s.cL0
      apply right s h _ _ 0 (by change false ≠ true; decide)
      apply left s f0 _ _ 0 (by change false ≠ true; decide)
      apply right s s.cM1 _ _ 2 (by change false ≠ true; decide)
      apply right s s.cC1 _ _ 1 (by change false ≠ true; decide)
      exact b
  exact easyRoles s hu hv hw ha hh hl hf (k0 _ (Or.inl rfl)) hn hy mem

end Trace
open Trace

theorem no_blank_turn {t : ℕ} (turn : s.turns t) (ht : t ≤ 6)
    (hc : act M s.qC false = none) (hu : s.leftVW s.u) (hw : s.leftVW s.w)
    {q : Fin k} (mem : q ∈ s.qC :: s.roles18) :
    ¬ reaches M (blank q) (pair s.qO 2 2) := by
  apply empty_not_reaches s
  rcases List.mem_cons.mp mem with rfl|mem
  · exact stuck s hc [] []
  have v := vw_miss s hw (q := s.v) (by simp) []
  have w := vw_miss s hw (q := s.w) (by simp) []
  cases hj : s.bj with
  | true => exact positive s hj (u_miss s hu hw) v w mem
  | false => exact negative s turn ht hj hc (u_miss s hu hw) v w mem

end Shift

theorem family_no_blank (i j : Bool) (r : Fin 4) (q : Fin 19) :
    ¬ reaches (machine i j r) (blank q) (pair 12 2 2) := by
  apply (ctl i j r).no_blank_turn (route i j r)
  · unfold delay; split <;> decide
  · rfl
  · exact ⟨false,if r.val < 2 then 16 else 17,rfl,by
      change (if r.val < 2 then 16 else 17 : Fin 19) ∈ [16,17]
      split <;> simp⟩
  · exact ⟨r.val != 0,if r.val % 2 = 0 then 16 else 17,rfl,by
      change (if r.val % 2 = 0 then 16 else 17 : Fin 19) ∈ [16,17]
      split <;> simp⟩
  · change q ∈ [14,0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,18]
    fin_cases q <;> decide

theorem family_no_spec (i j : Bool) (r : Fin 4) (start stop : Fin 19) :
    ¬ Spec (machine i j r) start 12 stop :=
  fun sp => family_no_blank i j r start sp.boot

end Goldbach18.Mirror41
#print axioms Goldbach18.Mirror41.Shift.no_blank_turn
#print axioms Goldbach18.Mirror41.family_no_blank
#print axioms Goldbach18.Mirror41.family_no_spec
