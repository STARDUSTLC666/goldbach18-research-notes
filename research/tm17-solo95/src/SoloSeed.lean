import SoloRow
/-! A single 1 at −2 suffices to generate the pair (2,2), then
the normal search from (3,3). On blank input D reaches a left drift. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 6300
namespace TM17.Solo

def seed : Config 17 := (3,fun i : ℤ => decide (i= -2))
def init : Tape 17 := R 3 [false,true,false,false] (zero 7 [])
def row (n : ℕ) := view (base n [] [])

theorem initial : view init = seed := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | ofNat i =>
    have h (j : ℕ) : ¬((j:ℤ)= -2) := by omega
    cases i with
    | zero => exact (decide_eq_false (h 0)).symm
    | succ j => exact (allZero_zero 6 allZero_nil j).trans (decide_eq_false (h (j+1))).symm
  | negSucc j =>
    change ([false,true,false,false][j]?).getD false = _
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        exact (allZero_zero 2 allZero_nil j).trans (decide_eq_false (by omega)).symm

theorem first : Go table 14 init (point 2 2 [] (more [])) := rfl

theorem boot : run table seed 77=some (row 6) := by
  have fac : Factor 4 2 1 := ⟨by decide,by decide,by intros;omega⟩
  have g := riseAt Nat.prime_two Nat.prime_two (by decide) fac [] []
  rw [←initial]
  exact iterate_sound ((first.plus g).time (m:=77) (by decide +kernel))

def drift (i : ℕ) : Tape 17 := ⟨7,[],false,zero i [true,true,false,true,true,false]⟩
theorem unseeded (i : ℕ) : run table (blank 3) (16+i)=some (view (drift i)) := by
  rw [←view_vacant]
  apply iterate_sound
  change Go table (16+i) (vacant 3) (drift i)
  induction i with
  | zero => rfl
  | succ i ih => exact ih.plus (show Go table 1 (drift i) (drift (i+1)) from rfl)

theorem padding (n : ℕ) :
    view (base n [] (more [])) = row n := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc _ => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        change (one 3 [false,false,false])[j]?.getD false =
          (one 3 [false])[j]?.getD false
        apply Bool.eq_iff_iff.mpr
        rw [read_rep,read_rep]
        have a := allZero_zero 3 allZero_nil (j-3)
        have b := allZero_zero 1 allZero_nil (j-3)
        change [false,false,false][j-3]?.getD false=false at a
        change [false][j-3]?.getD false=false at b
        rw [a,b]

theorem span (n : ℕ) (hn : 6≤n) :
    ∃ u v, (row n).2 u=true ∧ (row n).2 v=true ∧ v-u=(n:ℤ)+1 := by
  refine ⟨.negSucc (n-4),4,?_,rfl,by omega⟩
  change ((one (n-3-1) [false,true,false,false]).tail)[n-4]?.getD false=true
  rw [show n-3-1=n-5+1 by omega]
  change (one (n-5) [false,true,false,false])[n-4]?.getD false=true
  rw [read_rep]
  right
  refine ⟨by omega,?_⟩
  rw [show n-4-(n-5)=1 by omega]
  rfl

theorem support : Repeat.inside seed 2 0 := by
  intro j h
  change decide (j= -2)=true at h
  rw [decide_eq_true_eq] at h
  omega

end TM17.Solo
#print axioms TM17.Solo.boot
#print axioms TM17.Solo.unseeded
#print axioms TM17.Solo.span
