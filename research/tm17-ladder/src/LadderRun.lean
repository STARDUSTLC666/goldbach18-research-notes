import LadderGrowth
/-!
Exact blank trajectory. A cycle of the *row labels* appends 90 ones
to the stored prefix. The head-centred full configuration never cycles.
-/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
namespace TM17.Ladder

theorem firstRows : ∀ i, i<47 → Good (4+2*i) := by
  have h : ∀ i : Fin 47, Good (4+2*i.val) := by decide +kernel
  exact fun i b => h ⟨i,b⟩

theorem firstMiss : pick 96=89 ∧ ¬Good 98 ∧ 98=79+19 ∧
    Nat.Prime 79 ∧ Nat.Prime 19 := by decide +kernel

theorem through98 (i : ℕ) (hi : i≤47) :
    run board (blank 0) (80+blockTime 4 i)=some (view (row (4+2*i) [] [])) :=
  blankRows (fun j hj => firstRows j (by omega))

theorem row6 : run board (blank 0) 304=some (view (row 6 [] [])) := by
  rw [show 304=80+blockTime 4 1 by decide +kernel]
  exact through98 1 (by decide)

theorem row8 : run board (blank 0) 838=some (view (row 8 [] [])) := by
  rw [show 838=80+blockTime 4 2 by decide +kernel]
  exact through98 2 (by decide)

theorem onward (l : Bits) (i : ℕ) (hi : i≤45) :
    flies (blockTime 8 i) (row 8 l []) (row (8+2*i) l []) := by
  apply rows (by decide) (by decide)
  intro j hj
  rw [show 8+2*j=4+2*(j+2) by omega]
  exact firstRows _ (by omega)

theorem clocks :
    blockTime 8 45=17224330 ∧ decline 96=1476419 ∧
    missTime 89 9=407744 ∧ downTime 8=179 ∧ skipTime 7=345 := by
  decide +kernel

theorem runPlus {t u : ℕ} {y z : Tape 17}
    (g : run board (blank 0) t=some (view y)) (h : flies u y z) :
    run board (blank 0) (t+u)=some (view z) := by
  rw [run_add,g]
  exact h

theorem flies.time {t u : ℕ} {x y : Tape 17} (h : flies t x y) (e : t=u) :
    flies u x y := e ▸ h

theorem row98 : run board (blank 0) 17225168=some (view (row 98 [] [])) := by
  rw [show 17225168=838+17224330 by decide,←clocks.1]
  exact runPlus row8 (onward [] 45 (by decide))

theorem candidate98 (l : Bits) : flies 1476419 (row 98 l []) (pair 89 9 l []) := by
  have g := arrives (by decide : 4≤98) l []
  unfold attempt at g
  change Go board (decline 96) _ (pair (pick 96) (98-pick 96) l []) at g
  rw [clocks.2.1,firstMiss.1] at g
  exact flies.go g

theorem attempt98 : run board (blank 0) 18701587=some (view (pair 89 9 [] [])) := by
  rw [show 18701587=17225168+1476419 by decide]
  exact runPlus row98 (candidate98 [])

theorem miss98 (l : Bits) :
    flies 407744 (pair 89 9 l []) (pair 8 0 (west 89 l) []) := by
  have g := rightComposite (by decide : Nat.Prime 89) (by decide : 3≤9) (by decide) l []
  rw [clocks.2.2.1] at g
  have h : view (pair 89 9 l [false])=view (pair 89 9 l []) := by
    refine Prod.ext rfl ?_
    funext i
    cases i with
    | negSucc j => rfl
    | ofNat j =>
      cases j with
      | zero => rfl
      | succ j =>
        change (one 10 (zero 2 []))[j]?.getD false=(one 10 (zero 1 []))[j]?.getD false
        apply Bool.eq_iff_iff.mpr
        simp [zero,one,read_rep]
  unfold flies
  rw [←h]
  exact iterate_sound g

theorem lost98 : run board (blank 0) 19109331=some (view (pair 8 0 (west 89 []) [])) := by
  rw [show 19109331=18701587+407744 by decide]
  exact runPlus attempt98 (miss98 [])

theorem short98 : run board (blank 0) 19109510=some (view (pair 7 1 (west 89 []) [])) := by
  rw [show 19109510=19109331+179 by decide,←clocks.2.2.2.1]
  exact runPlus lost98 (flies.go (leftComposite (by decide : 3≤8) (by decide) 0 (west 89 []) []))

theorem restart8 : run board (blank 0) 19109855=some (view (row 8 (west 89 []) [])) := by
  rw [show 19109855=19109510+345 by decide,←clocks.2.2.2.2]
  exact runPlus short98 (flies.go (skipOne (by decide : 3≤7) (west 89 []) []))

theorem roundTrip (l : Bits) :
    flies 19109017 (row 8 l []) (row 8 (west 89 l) []) := by
  have a := onward l 45 (by decide)
  rw [clocks.1] at a
  have b := (a.plus (candidate98 l)).plus (miss98 l)
  have c := leftComposite (by decide : 3≤8) (by decide) 0 (west 89 l) []
  have d := skipOne (by decide : 3≤7) (west 89 l) []
  rw [clocks.2.2.2.1] at c
  rw [clocks.2.2.2.2] at d
  exact (b.plus (flies.go (c.plus d))).time (by decide)

def stacked : ℕ → Bits
  | 0 => []
  | k+1 => west 89 (stacked k)

theorem repeated (k : ℕ) : run board (blank 0) (838+k*19109017)=
    some (view (row 8 (stacked k) [])) := by
  induction k with
  | zero => rw [Nat.zero_mul,Nat.add_zero];exact row8
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,stacked]
    exact runPlus ih (roundTrip (stacked k))

theorem schedule (k i : ℕ) (hi : i≤45) :
    run board (blank 0) (838+k*19109017+blockTime 8 i)=
      some (view (row (8+2*i) (stacked k) [])) := by
  rw [run_add,repeated]
  exact onward (stacked k) i hi

end TM17.Ladder
#print axioms TM17.Ladder.firstRows
#print axioms TM17.Ladder.firstMiss
#print axioms TM17.Ladder.through98
#print axioms TM17.Ladder.row6
#print axioms TM17.Ladder.row8
#print axioms TM17.Ladder.row98
#print axioms TM17.Ladder.attempt98
#print axioms TM17.Ladder.lost98
#print axioms TM17.Ladder.short98
#print axioms TM17.Ladder.restart8
#print axioms TM17.Ladder.roundTrip
#print axioms TM17.Ladder.schedule
