import ShiftSpec
/-! Two adjacent marks, all other cells blank. The initial segment up
to 7+3 is shared with the complete search after two small rows. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
namespace TM17.Shift

theorem sameTail {k : ℕ} {m : Machine k} {x y : Config k} (h : reaches m x y) :
    Function.Injective (run m x) ↔ Function.Injective (run m y) := by
  obtain ⟨t,_,a⟩ := h
  have eq (j : ℕ) : run m x (t+j) = run m y j := by
    rw [run_add,a,Option.bind_some]
  constructor
  · intro inj i j e
    rw [←eq,←eq] at e
    exact Nat.add_left_cancel (inj e)
  intro inj i j e
  apply inj
  rw [←eq,←eq,Nat.add_comm t i,Nat.add_comm t j,run_add,run_add m x j,e]

def two : Config 17 := (14,fun i : ℤ => decide (i= -12 ∨ i= -11))
def init : Tape 17 := L 14 (zero 11 [true,true]) [false,false]

theorem initial : view init = two := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | ofNat i =>
    have h (j : ℕ) : ¬((j:ℤ)= -12 ∨ (j:ℤ)= -11) := by omega
    cases i with
    | zero => exact (decide_eq_false (h 0)).symm
    | succ j =>
      change ([false,false][j]?).getD false = _
      rw [show ([false,false][j]?).getD false=false from allZero_zero 2 allZero_nil j]
      exact (decide_eq_false (h (j+1))).symm
  | negSucc j =>
    apply Bool.eq_iff_iff.mpr
    change (zero 10 [true,true])[j]?.getD false=true ↔ decide _=true
    rw [decide_eq_true_eq,read_rep]
    have mark (i : ℕ) : ([true,true][i]?).getD false = true ↔ i=0 ∨ i=1 := by
      cases i with
      | zero => simp
      | succ i => cases i <;> simp
    rw [mark]
    simp only [Bool.false_eq_true,and_false,false_or]
    omega

theorem first : Go table 26 init (point 9 1 [] []) := by
  have u := Go.sweepL (show act table 14 false=some (true,false,14) from rfl)
    11 [true,true] [false,false]
  exact u.plus (launch (by decide : 2≤10) [] [false])

theorem second : Go table 399 init (point 8 2 [] []) :=
  (first.plus (failLeft (p:=9) (by decide) (by decide) 1 [] [])).time (by decide +kernel)

theorem boot : run table two 576=some (row 10 []) := by
  rw [←initial]
  exact iterate_sound ((second.plus (failLeft (p:=8) (by decide) (by decide) 2 [] [])).time
    (m:=576) (by decide +kernel))

theorem smallRows : reaches table (seed []) (row 10 []) := by
  have a : Gold 6 := ⟨3,3,rfl,by decide,by decide⟩
  have b : Gold 8 := ⟨5,3,rfl,by decide,by decide⟩
  have g := (advance (by decide) (by decide) a [] []).reaches
  have h := (advance (by decide) (by decide) b [] []).reaches
  rw [padding] at g h
  exact g.trans h

theorem twoMarks : Function.Injective (run table two) ↔ goldbach := by
  have g : reaches table two (row 10 []) := ⟨576,by decide,boot⟩
  exact (sameTail g).trans ((sameTail smallRows).symm.trans (criterion []))

def drift (i : ℕ) : Tape 17 := ⟨14,[],false,one i []⟩
theorem unseeded (i : ℕ) : run table (blank 14) i=some (view (drift i)) := by
  rw [←view_vacant]
  apply iterate_sound
  change Go table i (vacant 14) (drift i)
  induction i with
  | zero => rfl
  | succ i ih => exact ih.plus (show Go table 1 (drift i) (drift (i+1)) from rfl)

end TM17.Shift
#print axioms TM17.Shift.sameTail
#print axioms TM17.Shift.boot
#print axioms TM17.Shift.twoMarks
#print axioms TM17.Shift.unseeded
