import OrbitBound
import Mathlib.Data.Nat.Find
/-! Two finite two-mark inputs. On each one the machine repeats a full
configuration exactly if a counterexample occurs on that track.
The terminal two-cycle exposes the least such counterexample in unary.
There are no undefined transitions in this table. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace TM17.Orbit17
variable {k t u a n : ℕ} {s : Bool}

def Bad (n : ℕ) := 4≤n ∧ Even n ∧ ∀ p q : ℕ, p.Prime → q.Prime → p+q≠n

def First (s : Bool) (k : ℕ) := ¬Has (rowAt s k) ∧ ∀ j<k, Has (rowAt s j)

def report (s : Bool) (n t : ℕ) :=
  run machine (initial s) t=some (view (endFrame n []))

theorem firstBad (h : First s k) : Bad (rowAt s k) := by
  obtain ⟨lo,he⟩ := large s
  have even : 2∣rowAt s k := by unfold rowAt;omega
  exact ⟨by unfold rowAt;omega,even_iff_two_dvd.mpr even,
    fun p q hp hq eq => h.1 ⟨p,q,hp,hq,eq⟩⟩

theorem firstOutput (h : First s k) : ∃ t, report s (rowAt s k) t := by
  obtain ⟨i,_,reach⟩ := stage s h.2
  have big : 6≤rowAt s k := (large s).1.trans (Nat.le_add_right _ _)
  obtain ⟨j,last⟩ := failure big h.1
  unfold report
  refine ⟨i+j,?_⟩
  rw [run_add,reach]
  exact iterate_sound (last [])

theorem leastIndex (bad : ∃ j, ¬Has (rowAt s j)) : ∃ j, First s j := by
  classical
  exact ⟨Nat.find bad,Nat.find_spec bad,
    fun j h => by_contra (fun hj => Nat.find_min bad h hj)⟩

theorem reportPeriod (h : report s n t) (i : ℕ) : report s n (t+2*i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    unfold report at *
    rw [Nat.mul_succ,←Nat.add_assoc,run_add,ih]
    exact iterate_sound (tailLoop n [])

theorem periodTwo (h : report s n t) :
    repeats (initial s) t (t+2) ∧ run machine (initial s) t≠run machine (initial s) (t+1) := by
  have g := reportPeriod h 1
  unfold report at *
  constructor
  · exact ⟨by omega,h.trans g.symm⟩
  rw [run_add,h]
  intro e
  have f := congrArg (Option.map Prod.fst) e
  change some (1:Fin 17)=some 12 at f
  contradiction

theorem classify (s : Bool) :
    Loop (initial s) ↔ ∃ k, Bad (rowAt s k) := by
  classical
  constructor
  · intro h
    by_contra! clean
    apply noRepeat s _ h
    intro k
    by_contra bad
    obtain ⟨i,first⟩ := leastIndex (s:=s) ⟨k,bad⟩
    exact clean i (firstBad first)
  rintro ⟨k,_,_,no⟩
  have bad : ¬Has (rowAt s k) := fun ⟨p,q,hp,hq,e⟩ => no p q hp hq e
  obtain ⟨i,first⟩ := leastIndex (s:=s) ⟨k,bad⟩
  obtain ⟨t,output⟩ := firstOutput first
  exact ⟨t,t+2,(periodTwo output).1⟩

theorem timed (rep : repeats (initial s) a u) :
    ∃ k, First s k ∧ Bad (rowAt s k) ∧ rowAt s k+6≤u ∧
      ∃ t, report s (rowAt s k) t := by
  obtain ⟨j,_,_,no⟩ := (classify s).mp ⟨a,u,rep⟩
  have bad : ¬Has (rowAt s j) := fun ⟨p,q,hp,hq,e⟩ => no p q hp hq e
  obtain ⟨i,first⟩ := leastIndex (s:=s) ⟨j,bad⟩
  obtain ⟨t,output⟩ := firstOutput first
  exact ⟨i,first,firstBad first,outputBound s rep output,t,output⟩

theorem cover (bad : Bad n) : ∃ s k, rowAt s k=n := by
  obtain ⟨lo,⟨i,ev⟩,no⟩ := bad
  have a : n≠4 := fun h => no 2 2 (by decide) (by decide) (by omega)
  have b : n≠6 := fun h => no 3 3 (by decide) (by decide) (by omega)
  by_cases r : n%4=0
  · exact ⟨false,(n-8)/4,by change 8+4*((n-8)/4)=n;omega⟩
  exact ⟨true,(n-10)/4,by change 10+4*((n-10)/4)=n;omega⟩

theorem twoSeeds : (∃ s, Loop (initial s)) ↔ ∃ n, Bad n := by
  constructor
  · rintro ⟨s,g⟩
    obtain ⟨k,h⟩ := (classify s).mp g
    exact ⟨_,h⟩
  rintro ⟨n,h⟩
  obtain ⟨s,k,e⟩ := cover h
  exact ⟨s,(classify s).mpr ⟨k,e.symm ▸ h⟩⟩

theorem strongGoldbach :
    (∀ n : ℕ, 4≤n → Even n → Has n) ↔
    ∀ s a u, a<u → run machine (initial s) a≠run machine (initial s) u := by
  constructor
  · intro g s a u lt eq
    obtain ⟨n,lo,ev,no⟩ := twoSeeds.mp ⟨s,a,u,lt,eq⟩
    obtain ⟨p,q,hp,hq,e⟩ := g n lo ev
    exact no p q hp hq e
  intro h n lo ev
  by_contra bad
  have b : Bad n := ⟨lo,ev,fun p q hp hq e => bad ⟨p,q,hp,hq,e⟩⟩
  obtain ⟨s,a,u,lt,eq⟩ := twoSeeds.mpr ⟨n,b⟩
  exact h s a u lt eq

end TM17.Orbit17
#print axioms TM17.Orbit17.reportPeriod
#print axioms TM17.Orbit17.periodTwo
#print axioms TM17.Orbit17.classify
#print axioms TM17.Orbit17.timed
#print axioms TM17.Orbit17.twoSeeds
#print axioms TM17.Orbit17.strongGoldbach
