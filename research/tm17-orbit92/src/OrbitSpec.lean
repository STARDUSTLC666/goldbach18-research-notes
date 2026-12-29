import OrbitTimes
/-! Fully timed trajectory, including the first right composite.
The finite small-prime check is adapted from LatchSpec.firstSix. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000
namespace TM17.Orbit

theorem firstSix : First 6 46 := by
  have ok : ∀ i : Fin 46, Good (6+2*i.val) := by decide +kernel
  exact ⟨by decide +kernel,fun i h => ok ⟨i,h⟩⟩

def clock (i : ℕ) := 153+time 6 i

theorem reachesRow (i : ℕ) (hi : i≤46) :
    run table (blank 3) (clock i) = some (row (6+2*i)) := by
  rw [clock,run_add,boot]
  exact rows (by decide) (fun j h => firstSix.2 _ (by omega))

theorem candidate (i : ℕ) (hi : i≤46) :
    let n := 6+2*i
    run table (blank 3) (clock i+scan n) = some (input (A n) (C n)) := by
  dsimp only
  rw [run_add,reachesRow i hi]
  exact arrive (by omega)

theorem valid (i : ℕ) (hi : i<46) :
    let n := 6+2*i
    (A n).Prime ∧ (C n).Prime ∧ A n+C n=n ∧
      run table (blank 3) (clock i+scan n) = some (input (A n) (C n)) ∧
      run table (blank 3) (clock (i+1)) = some (row (n+2)) := by
  obtain ⟨a,_,_,s,_⟩ := data (n:=6+2*i) (by omega)
  exact ⟨a,firstSix.2 i hi,s,candidate i hi.le,by
    rw [reachesRow (i+1) hi,show 6+2*(i+1)=6+2*i+2 by omega]⟩

theorem row98 : run table (blank 3) 9791121 = some (row 98) := by
  rw [←to98]
  exact reachesRow 46 (by decide)

theorem hit89 : run table (blank 3) 11110309 = some (input 89 9) := by
  have u := arrive (n:=98) (by decide)
  rw [show A 98=89 by decide +kernel,show C 98=9 by decide +kernel] at u
  rw [←to89,run_add,row98,Option.bind_some]
  exact u

theorem rightZero : run table (blank 3) 11517940 = some (input 98 0) := by
  rw [←to0,run_add,row98,Option.bind_some]
  exact blocked (by decide) firstSix.1

theorem rightOne : run table (blank 3) 11684744 = some (input 97 1) := by
  rw [←to1,run_add,row98,Option.bind_some]
  exact afterBad (by decide) (by decide) firstSix.1

theorem finalRun (i : ℕ) :
    run table (blank 3) (12209236+i) = some (view (drift 97 i)) := by
  rw [←toF,Nat.add_assoc,run_add,row98,Option.bind_some]
  exact escape (n:=98) (by decide) (by decide) firstSix.1 (by decide) i

theorem driftDistinct {i j : ℕ} (h : i<j) : view (drift 97 i) ≠ view (drift 97 j) := by
  intro e
  let y := true::true::false::back 97 []
  have b := congrArg (fun c : Config 17 => c.2 (.negSucc i)) e
  change (zero i y)[i]?.getD false = (zero j y)[i]?.getD false at b
  have u : (zero i y)[i]?.getD false = true := by
    rw [read_rep]
    exact .inr ⟨le_rfl,by rw [Nat.sub_self];rfl⟩
  rw [b,read_rep] at u
  rcases u with ⟨_,bad⟩|⟨bad,_⟩
  · contradiction
  omega

theorem distinct {i j : ℕ} (lt : i<j) :
    run table (blank 3) i ≠ run table (blank 3) j := by
  intro e
  have eq : run table (blank 3) (12209236+i) = run table (blank 3) (12209236+j) := by
    rw [Nat.add_comm 12209236 i,Nat.add_comm 12209236 j,run_add,run_add,e]
  rw [finalRun,finalRun] at eq
  exact driftDistinct lt (Option.some.inj eq)

end TM17.Orbit
#print axioms TM17.Orbit.valid
#print axioms TM17.Orbit.hit89
#print axioms TM17.Orbit.finalRun
#print axioms TM17.Orbit.distinct
