import TickSelect
/-! Exact halting time and entire final tape. When k is too small
the search instead succeeds and drifts to the right forever. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace TM17.Three.Count.Cells
variable {n t k : ℕ}

def entry (n k : ℕ) := view (start [] (word n k []))
def stopTape (n k : ℕ) := view (terminal n [] (result n k []))
def fromZero (n k : ℕ) := lift swap (entry n k)
def finalTape (n k : ℕ) := lift swap (stopTape n k)
def atTime (n k t : ℕ) := HaltAt normalized (fromZero n k) t

theorem entryState (n k : ℕ) : (fromZero n k).1=0 := rfl

theorem outputAt (hn : 4≤n) (le : count n ≤ k) :
    run normalized (fromZero n k) (durationOf n)=some (finalTape n k) ∧
      step normalized (finalTape n k)=none := by
  unfold normalized fromZero finalTape stopTape entry
  rw [liftRun swap swap undo,liftStep swap swap undo,
    iterate_sound (exhaustRow hn le [] []),undefined]
  exact ⟨rfl,rfl⟩

theorem later (hn : 4≤n) (lt : k < count n) (t : ℕ) :
    run table (entry n k) t ≠ none := by
  obtain ⟨_,_,i,_,_,_,_,_,h⟩ := chooseRow hn lt
  have path := iterate_sound ((h [] []).plus (drift _ t))
  intro bad
  unfold entry at bad
  rw [show i+(t+4)=t+(i+4) by omega,run_add,bad] at path
  contradiction

theorem clock (hn : 4≤n) :
    atTime n k t ↔ count n ≤ k ∧ t=durationOf n := by
  by_cases le : count n ≤ k
  · have f (i : ℕ) : run table (entry n k) i=none ↔ durationOf n<i :=
      afterStop (iterate_sound (exhaustRow hn le [] [])) (undefined _ _ _)
    unfold atTime normalized fromZero
    rw [liftHalt swap swap undo,haltStep,ne_eq,f,f]
    omega
  unfold atTime normalized fromZero
  rw [liftHalt swap swap undo,haltStep]
  have h := later hn (k:=k) (by omega) (t+1)
  exact iff_of_false (fun g => h g.2) (fun g => le g.1)

theorem halts (hn : 4≤n) : (∃ t, atTime n k t) ↔ count n ≤ k :=
  ⟨fun ⟨_,g⟩ => ((clock hn).mp g).1, fun h => ⟨_,(clock hn).mpr ⟨h,rfl⟩⟩⟩

theorem lengthCap (n : ℕ) : count n ≤ n-3 := by
  suffices ∀ a b, (good a b).length ≤ a from this _ _
  intro a b
  induction a generalizing b with
  | zero => exact le_rfl
  | succ a ih =>
    have h := ih (b+1)
    rw [good]
    split
    · rw [List.length_cons];omega
    omega

theorem single (hn : 4≤n) : ∃! t, atTime n (n-3) t :=
  ⟨_,(clock hn).mpr ⟨lengthCap n,rfl⟩,fun _ v => ((clock hn).mp v).2⟩

theorem bound (hn : 4≤n) (h : atTime n k t) : n+11 ≤ t := by
  rw [((clock hn).mp h).2]
  unfold durationOf overhead
  omega

theorem original (hn : 4≤n) : (∃ t, atTime n 0 t) ↔ ¬ Has n := by
  rw [halts hn,←positiveCount hn]
  omega

end TM17.Three.Count.Cells
#print axioms TM17.Three.Count.Cells.outputAt
#print axioms TM17.Three.Count.Cells.clock
#print axioms TM17.Three.Count.Cells.halts
#print axioms TM17.Three.Count.Cells.single
#print axioms TM17.Three.Count.Cells.bound
