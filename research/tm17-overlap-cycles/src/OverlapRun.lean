import OverlapRange
/-! The finite two-mark start and the genuine blank start are distinct.
The latter is proved to escape immediately to the right. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
namespace TM17.Overlap

def seed : Tape 17 := ⟨0,[false,true,false,false],true,zero 6 []⟩

theorem twoMarks : view seed=(0,fun i : ℤ => decide (i=0 ∨ i= -2)) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j =>
    change (seed.left[j]?.getD false)=_
    rcases j with _|_|_|_|j
    all_goals rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      apply Bool.eq_iff_iff.mpr
      change ((zero 6 [])[j]?.getD false=true) ↔ decide (Int.ofNat (j+1)=0 ∨ Int.ofNat (j+1)= -2)=true
      simp [zero,read_rep]
      omega

theorem boot : Go board 80 seed (row 6 [] []) := by unfold Go; decide +kernel

theorem firstRows : ∀ i, i<50 → ready (6+2*i)=true := by
  have h : ∀ i : Fin 50, ready (6+2*i.val)=true := by decide +kernel
  exact fun i b => h ⟨i,b⟩

theorem progress (i : ℕ) (hi : i≤50) :
    run board (view seed) (80+blockTime 6 i)=some (view (row (6+2*i) [] [])) := by
  rw [run_add,iterate_sound boot]
  exact rows (by decide) (by decide) (fun j hj => firstRows j (by omega)) []

theorem row98 : run board (view seed) 10142650=some (view (row 98 [] [])) := by
  rw [show 10142650=80+blockTime 6 46 by decide +kernel]
  exact progress 46 (by decide)

theorem row106 : run board (view seed) 15223570=some (view (row 106 [] [])) := by
  rw [show 15223570=80+blockTime 6 50 by decide +kernel]
  exact progress 50 (by decide)

theorem zeroRay (i : ℕ) :
    run board (blank 0) (1+i)=some (view (R 13 (one i [false]) [])) := by
  rw [←view_vacant]
  apply iterate_sound
  have first : Go board 1 (vacant 0) (R 13 [false] []) := rfl
  apply first.plus
  induction i with
  | zero => rfl
  | succ i ih =>
    have move : Go board 1 (R 13 (one i [false]) []) (R 13 (one (i+1) [false]) []) := rfl
    exact ih.plus move

theorem total (c : Config 17) : step board c≠none := by
  have h : ∀ s b, act board s b≠none := by decide +kernel
  intro e
  exact h c.1 (c.2 0) (Option.map_eq_none_iff.mp e)

end TM17.Overlap
#print axioms TM17.Overlap.twoMarks
#print axioms TM17.Overlap.boot
#print axioms TM17.Overlap.firstRows
#print axioms TM17.Overlap.progress
#print axioms TM17.Overlap.row98
#print axioms TM17.Overlap.row106
#print axioms TM17.Overlap.zeroRay
#print axioms TM17.Overlap.total
