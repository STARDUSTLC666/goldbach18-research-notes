import ShiftTrace41

/-! Blank-tape obstruction for the positive j polarity. All roles
other than C are covered, with no distinctness hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Goldbach18.Mirror41.Shift
variable {k : ℕ} {M : Machine k}
variable (s : Shift M)

def roles18 : List (Fin k) :=
  [s.qA,s.qM,s.qG,s.qH,s.qI,s.qL,s.qF,s.qB,s.qK,s.qN,s.qX,s.z,s.qO,s.qY,s.u,s.v,s.w,s.y]

namespace Trace
abbrev EmptyMiss (q : Fin k) := Lost s (box q [] false [])

theorem empty_not_reaches {q : Fin k} (a : EmptyMiss s q) :
    ¬ reaches M (blank q) (pair s.qO 2 2) := by
  rintro ⟨n,_,h⟩
  unfold blank at h
  rw [← blank_eq] at h
  exact a n h

theorem missM (r : Bits) : Lost s (box s.qM [] false r) := by
  apply left s s.cM0 _ _ 0 (by change false ≠ true; decide)
  exact ray s s.cG0 (push s.bj r)

theorem missYsmall : EmptyMiss s s.y := by
  apply left s s.y0 _ _ 0 (by change false ≠ true; decide)
  apply right s s.cX0 _ _ 0 (by change false ≠ true; decide)
  apply right s s.cO1 _ _ 1 (by change false ≠ true; decide)
  exact missM s []

theorem missUW (hw : act M s.w false = none)
    (hu : act M s.u false = none ∨
      ∃ b d x, act M s.u false = some (b,d,x) ∧ x ∈ [s.u,s.v,s.w]) :
    EmptyMiss s s.u := by
  rcases hu with hu | ⟨b,d,x,hu,hx⟩
  · exact stuck s hu [] []
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · cases d <;> exact ray s hu []
  · cases d with
    | false =>
      apply left s hu _ _ 0 (by change false ≠ true; decide)
      apply left s s.v0 _ _ 0 (by change false ≠ true; decide)
      exact stuck s hw [] (push true (push b []))
    | true =>
      cases b with
      | false =>
        apply right s hu _ _ 0 (by change false ≠ true; decide)
        apply left s s.v0 _ _ 0 (by change false ≠ true; decide)
        exact stuck s hw [] [true]
      | true =>
        apply right s hu _ _ 0 (by change false ≠ true; decide)
        apply left s s.v0 _ _ 0 (by change false ≠ true; decide)
        apply left s s.w1 _ _ 2 (by change false ≠ true; decide)
        apply left s s.y0 _ _ 0 (by change false ≠ true; decide)
        apply right s s.cX0 _ _ 0 (by change false ≠ true; decide)
        apply right s s.cO1 _ _ 1 (by change false ≠ true; decide)
        exact missM s [true]
  · cases d with
    | false =>
      apply left s hu _ _ 0 (by change false ≠ true; decide)
      exact stuck s hw [] (push b [])
    | true =>
      apply right s hu _ _ 0 (by change false ≠ true; decide)
      exact stuck s hw (push b []) []

theorem easyRoles (hu : EmptyMiss s s.u) (hv : EmptyMiss s s.v)
    (hw : EmptyMiss s s.w)
    (ha : EmptyMiss s s.qA) (hh : EmptyMiss s s.qH) (hl : EmptyMiss s s.qL)
    (hf : EmptyMiss s s.qF) (hk : EmptyMiss s s.qK) (hn : EmptyMiss s s.qN)
    (hy : EmptyMiss s s.qY) {q : Fin k} (mem : q ∈ s.roles18) : EmptyMiss s q := by
  have xo : EmptyMiss s s.qO := by
    apply right s s.o0 _ _ 0 (by change false ≠ true; decide)
    exact hu
  have xx : EmptyMiss s s.qX := by
    apply right s s.cX0 _ _ 0 (by change false ≠ true; decide)
    exact xo
  simp only [roles18,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ha
  · exact missM s []
  · exact ray s s.cG0 []
  · exact hh
  · apply right s s.cI0 _ _ 0 (by change false ≠ true; decide)
    exact ha
  · exact hl
  · exact hf
  · apply left s s.cB0 _ _ 0 (by change false ≠ true; decide)
    exact missM s []
  · exact hk
  · exact hn
  · exact xx
  · apply left s s.zback _ _ 0 (by change false ≠ true; decide)
    exact xx
  · exact xo
  · exact hy
  · exact hu
  · exact hv
  · exact hw
  · exact missYsmall s

theorem positive (hj : s.bj = true) (hu : EmptyMiss s s.u)
    (hv : EmptyMiss s s.v) (hw : EmptyMiss s s.w)
    {q : Fin k} (mem : q ∈ s.roles18) : EmptyMiss s q := by
  have hN : act M s.qN false = some (false,true,s.qN) := by simpa [hj] using s.cN1
  have hF : act M s.qF false = some (false,true,s.qF) := by simpa [hj] using s.cF1
  have hK : act M s.qK false = some (false,false,s.qY) := by simpa [hj] using s.cK1
  have hy : EmptyMiss s s.qY := by
    apply right s s.cY0 _ _ 0 (by change false ≠ true; decide)
    exact ray s hN [true]
  have hk : EmptyMiss s s.qK := by
    apply left s hK _ _ 0 (by change false ≠ true; decide)
    exact hy
  have am (l : Bits) : Lost s (box s.qA l false []) := by
    cases hi : s.bi with
    | true =>
      have h : act M s.qA false = some (true,true,s.qA) := by simpa [hi] using s.cA1
      exact ray s h l
    | false =>
      have h : act M s.qA false = some (true,true,s.qK) := by simpa [hi] using s.cA0
      apply right s h _ _ 0 (by change false ≠ true; decide)
      apply left s hK _ _ 0 (by change false ≠ true; decide)
      apply right s s.cY1 _ _ 1 (by change false ≠ true; decide)
      apply right s s.cY0 _ _ 0 (by change false ≠ true; decide)
      exact ray s hN (push true (push false l))
  have hh : EmptyMiss s s.qH := by
    cases hi : s.bi with
    | true =>
      have h : act M s.qH false = some (false,false,s.qI) := by simpa [hi] using s.cH0
      apply left s h _ _ 0 (by change false ≠ true; decide)
      apply right s s.cI0 _ _ 0 (by change false ≠ true; decide)
      exact am []
    | false =>
      have h : act M s.qH false = some (true,false,s.qI) := by simpa [hi] using s.cH0
      have a : act M s.qA true = some (true,true,s.qA) := by simpa [hi] using s.cA1
      apply left s h _ _ 0 (by change false ≠ true; decide)
      apply right s s.cI0 _ _ 0 (by change false ≠ true; decide)
      apply right s a _ _ 1 (by change false ≠ true; decide)
      exact am [true]
  have hl : EmptyMiss s s.qL := by
    cases hi : s.bi with
    | true =>
      have h : act M s.qL false = some (true,true,s.qL) := by simpa [hi] using s.cL1
      exact ray s h []
    | false =>
      have h : act M s.qL false = some (true,true,s.qF) := by simpa [hi] using s.cL0
      apply right s h _ _ 0 (by change false ≠ true; decide)
      exact ray s hF [true]
  exact easyRoles s hu hv hw (am []) hh hl (ray s hF []) hk (ray s hN []) hy mem

end Trace
open Trace

theorem no_blank18 (hj : s.bj = true) (hw : act M s.w false = none)
    (hu : act M s.u false = none ∨
      ∃ b d x, act M s.u false = some (b,d,x) ∧ x ∈ [s.u,s.v,s.w])
    {q : Fin k} (mem : q ∈ s.roles18) :
    ¬ reaches M (blank q) (pair s.qO 2 2) := by
  have hv : EmptyMiss s s.v := by
    apply left s s.v0 _ _ 0 (by change false ≠ true; decide)
    exact stuck s hw [] [true]
  exact empty_not_reaches s (positive s hj (missUW s hw hu) hv (stuck s hw [] []) mem)

end Goldbach18.Mirror41.Shift
#print axioms Goldbach18.Mirror41.Shift.Trace.positive
#print axioms Goldbach18.Mirror41.Shift.no_blank18
