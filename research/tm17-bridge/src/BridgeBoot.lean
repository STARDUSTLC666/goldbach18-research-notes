import BridgeStep
/-! A literal blank boot and the exact blind spot of divisor 1. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace TM17.Bridge

def seed : Slots :=
  .basic none (some (true,true,9)) (some (true,false,9)) (some (true,false,3)) (some (false,true,3))

def alt : Slots :=
  .basic (some (false,true,3)) (some (true,false,9)) (some (true,false,3)) (some (true,false,2)) none

def padded (s : Fin 17) (n k : ℕ) : Tape 17 := ⟨s,zero n [],false,zero k []⟩

theorem start (s : Fin 17) (n k : ℕ) : view (padded s n k)=blank s := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc j => exact allZero_zero _ allZero_nil j
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => exact allZero_zero _ allZero_nil j

theorem blankJ : run (table seed) (blank 9) 41 = some (view (pair 2 2 [] [])) := by
  have g : Go (table seed) 41 (padded 9 3 6) (pair 2 2 [] []) := by unfold Go;decide +kernel
  rw [←start 9 3 6]
  exact iterate_sound g

theorem blankA : run (table alt) (blank 0) 52 = some (view (pair 2 2 [true] [])) := by
  have g : Go (table alt) 52 (padded 0 3 7) (pair 2 2 [true] []) := by unfold Go;decide +kernel
  rw [←start 0 3 7]
  exact iterate_sound g

theorem paddedRight (p : ℕ) (l : Bits) :
    view (degenerate p l [false,false])=view (degenerate p l []) := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      change (zero 3 (one 2 [false,false]))[j]?.getD false =
        (zero 3 (one 2 []))[j]?.getD false
      apply Bool.eq_iff_iff.mpr
      have z : ∀ i, [false,false][i]?.getD false=false := allZero_zero 2 allZero_nil
      simp [one,zero,read_rep,z]

variable (o : Slots)

theorem chain (p : ℕ) (l : Bits) :
    run (table o) (view (degenerate p l [])) (degenerateTime p)=
      some (view (degenerate (p+2) l [])) := by
  have g := iterate_sound (plusTwo o p l [])
  rw [paddedRight] at g
  exact g

def time : ℕ → ℕ
  | 0 => 0
  | i+1 => time i + degenerateTime (2*i)

theorem indefinitely (l : Bits) (i : ℕ) :
    run (table o) (view (pair 2 2 l [])) (time i)=some (view (degenerate (2*i) l [])) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [time,run_add,ih,Option.bind_some,show 2*(i+1)=2*i+2 by omega]
    exact chain o _ _

theorem bound (i : ℕ) : i≤time i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [time,degenerateTime];omega

theorem forever {s : Fin 17} {k : ℕ} {l : Bits}
    (boot : run (table o) (blank s) k=some (view (pair 2 2 l []))) (n : ℕ) :
    ∃ c, run (table o) (blank s) n=some c := by
  have h : run (table o) (blank s) (k+time n)=some (view (degenerate (2*n) l [])) := by
    rw [run_add,boot,Option.bind_some,indefinitely]
  have := bound n
  rw [show k+time n=n+(k+time n-n) by omega,run_add] at h
  obtain ⟨c,e,_⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨c,e⟩

theorem liveJ (n : ℕ) : ∃ c, run (table seed) (blank 9) n=some c :=
  forever seed blankJ n

theorem liveA (n : ℕ) : ∃ c, run (table alt) (blank 0) n=some c :=
  forever alt blankA n

end TM17.Bridge
#print axioms TM17.Bridge.blankJ
#print axioms TM17.Bridge.blankA
#print axioms TM17.Bridge.indefinitely
#print axioms TM17.Bridge.liveJ
#print axioms TM17.Bridge.liveA
