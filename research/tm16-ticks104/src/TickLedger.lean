import TickBudget
/-! A finite, input-only program for keeping all ordered pairs on tape.
Repeat the same n at the thresholds 0, ..., cap n. The first failed
threshold is the true count. The preceding saved rows record each
pair once, in the order of the search. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Three.Count.Cells
variable {n : ℕ}

def ascending (n : ℕ) : Series := fun i => (n,i)
def ledger (n : ℕ) := queue (take (ascending n) (cap n+1))

theorem ledgerOut (hn : 4≤n) :
    ∃ t l rest,
      14*count n+n+11≤t ∧ Saved (take (ascending n) (count n)) [] l ∧
      take (ascending n) (cap n+1) =
        take (ascending n) (count n+1) ++ rest ∧
      run normalized (ledger n) t =
        some (lift swap (view (terminal n l (used (count n) (pack rest []))))) ∧
      HaltAt normalized (ledger n) t := by
  have v : ∀ i, 4≤(ascending n i).1 := fun _ => hn
  have e : earliestAt (ascending n) (count n) :=
    ⟨le_rfl, fun _ h => Nat.not_le.mpr h⟩
  obtain ⟨t,l,b,log,path⟩ :=
    stopAfter (limited v (count n)) (firstIsEnough e) hn (le_refl (count n))
  rw [takeLen] at b
  obtain ⟨rest,eq⟩ := takeMore (ascending n) (count n+1) (cap n-count n)
  rw [show count n+1+(cap n-count n)=cap n+1 by have := fits hn;omega] at eq
  have g : run table (tapeOf (take (ascending n) (cap n+1))) t =
      some (view (terminal n l (used (count n) (pack rest [])))) := by
    have hit := iterate_sound (path (pack rest []))
    unfold result at hit
    rw [Nat.sub_self,supply] at hit
    unfold tapeOf
    rw [eq,take,List.append_assoc,packJoin]
    exact hit
  have r : run normalized (ledger n) t =
      some (lift swap (view (terminal n l (used (count n) (pack rest []))))) := by
    unfold normalized ledger queue
    rw [liftRun swap swap undo,g]
    rfl
  refine ⟨t,l,_,b,log,eq,r,_,r,?_⟩
  unfold normalized
  rw [liftStep swap swap undo,undefined]
  rfl

end TM17.Three.Count.Cells
#print axioms TM17.Three.Count.Cells.ledgerOut
