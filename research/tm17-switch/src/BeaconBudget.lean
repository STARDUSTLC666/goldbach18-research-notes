import BeaconCore
/-! A lower time bound from the first left scan of a complete row.
The new row cannot be reached while that scan is in progress. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Beacon

variable {n m t i : ℕ} {r s : Bits}

/-- Before a row can enter B a second time, B1 and M0 and the first
n−5 iterations of G0 have to finish. -/
theorem entryDelay (hn : 6≤n) (pos : 0<t) (g : Go machine t (entry n r) (entry m s)) :
    n-2≤t := by
  obtain ⟨d,rfl⟩ : ∃ d,n=d+6 := ⟨n-6,by omega⟩
  by_contra! early
  by_cases eq : t=1
  · subst t
    change some _=some _ at g
    have bad := congrArg Tape.s (Option.some.inj g)
    exact absurd (show (12:Fin 17)=1 from bad) (by decide)
  let x := [true,false,true,true]
  let y := false::true::zero 4 (true::true::r)
  let k := t-2
  have hk : k≤d+1 := by unfold k;omega
  have first : Go machine 2 (entry (d+6) r)
      (L 6 (zero (d+1) x) y) := rfl
  have sweep := Go.sweepL (show act machine 6 false=some (true,false,6) from rfl)
    k (zero (d+1-k) x) y
  unfold zero at sweep
  rw [rep_add,show k+(d+1-k)=d+1 by omega] at sweep
  have h := (first.plus sweep).time (show 2+k=t by unfold k;omega)
  unfold Go at h g
  rw [g] at h
  have bad := congrArg Tape.s (Option.some.inj h)
  exact absurd (show (1:Fin 17)=6 from bad) (by decide)

/-- The first n−1 moves reach state I, where either instruction exists. -/
theorem entrySurvives (hn : 6≤n) (r : Bits) : run machine (view (entry n r)) n≠none := by
  obtain ⟨d,rfl⟩ : ∃ d,n=d+6 := ⟨n-6,by omega⟩
  let y := zero 4 (true::true::r)
  let z := counter 0 (d+1) 1 0 [true] y
  have g : Go machine (d+5) (entry (d+6) r) z := beginTrial (d+1) 0 [true] y
  change (run machine (view (entry (d+6) r)) (d+5)).bind _ ≠ none
  rw [iterate_sound g]
  intro e
  contradiction

theorem afterSuccess {x y : Config 17} (g : run machine x i=some y)
    (alive : run machine y t≠none) : run machine x (i+t)≠none := by
  rw [run_add,g,Option.bind_some]
  exact alive

theorem earlier {x : Config 17} (h : run machine x t≠none) (le : i≤t) :
    run machine x i≠none := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  intro dead
  apply h
  rw [run_add,dead];rfl

end TM17.Beacon
#print axioms TM17.Beacon.entryDelay
#print axioms TM17.Beacon.entrySurvives
