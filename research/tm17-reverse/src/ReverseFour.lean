import ReverseEnd
/-! A family of finite inputs with exactly four nonzero cells,
one of which specifies the requested target. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace TM17.Reverse

def unit (p : ℕ) : Tape 17 := R 5 (zero (p-1) [true,false,false,false])
  [false,true,false,true,true,false,false]

def four (n : ℕ) : Config 17 :=
  (5,fun i => decide (i=2-(n:ℤ) ∨ i=1 ∨ i=3 ∨ i=4))

theorem viewFour (n : ℕ) (hn : 4≤n) : view (unit (n-2))=four n := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [four,decide_eq_true_eq]
  cases i with
  | negSucc j =>
    change (rep false (n-2-1) (true::zero 3 []))[j]?.getD false=true ↔ _
    have u : ∀ k, (true::zero 3 [])[k]?.getD false=true ↔ k=0 := by
      intro k
      cases k with
      | zero => simp
      | succ k =>
        change (zero 3 [])[k]?.getD false=true ↔ k+1=0
        rw [allZero_zero 3 allZero_nil k]
        simp
    rw [read_rep,u]
    simp only [Bool.false_eq_true,and_false,false_or]
    omega
  | ofNat j =>
    rw [show Int.ofNat j=(j:ℤ) from rfl]
    match j with
    | 0 => exact iff_of_false (show ¬(false=true) by decide) (by omega)
    | 1 => exact iff_of_true rfl (by omega)
    | 2 => exact iff_of_false (show ¬(false=true) by decide) (by omega)
    | 3 => exact iff_of_true rfl (by omega)
    | 4 => exact iff_of_true rfl (by omega)
    | 5 => exact iff_of_false (show ¬(false=true) by decide) (by omega)
    | 6 => exact iff_of_false (show ¬(false=true) by decide) (by omega)
    | k+7 =>
      change ([] : Bits)[k]?.getD false=true ↔ _
      rw [allZero_nil]
      exact iff_of_false (show ¬(false=true) by decide) (by omega)

theorem generate (p : ℕ) (hp : 2≤p) :
    Go table1 (3*p+11) (unit p) (point p 2 [] []) := by
  let tail : Bits := [true,true,true,false,true,true,false,false]
  let l : Bits := [true,false,false,false]
  have first : Go (table true) 4 (unit p) (L 7 (zero (p-2) l) tail) := by
    unfold unit
    rw [show p-1=p-2+1 by omega]
    rfl
  have left := Go.sweepL (show act (table true) 7 false=some (false,false,7) from rfl)
    (p-2) l tail
  have pivot : Go (table true) 2 (L 7 l (zero (p-2) tail))
      (R 0 [false,false,false] (zero (p-2+1) tail)) := rfl
  have right := Go.sweepR (show act (table true) 0 false=some (true,true,0) from rfl)
    (p-2+1) [false,false,false] tail
  have top := ((first.plus left).plus pivot).plus right
  have last : Go (table true) 3 (R 0 (one (p-2+1) [false,false,false]) tail)
      (join (p+1) 1 [] []) := by
    unfold join
    rw [show p+1+1=p-2+1+3 by omega]
    rfl
  have path := (top.plus last).plus (moveLeft true (p:=p+1) (by omega) 1 [] [])
  exact path.time (by omega)

theorem launch (n : ℕ) (hn : 4≤n) :
    run table1 (four n) (3*n+5)=some (view (point (n-2) 2 [] [])) := by
  rw [←viewFour n hn]
  exact iterate_sound ((generate (n-2) (by omega)).time (by omega))

end TM17.Reverse
#print axioms TM17.Reverse.viewFour
#print axioms TM17.Reverse.generate
#print axioms TM17.Reverse.launch
