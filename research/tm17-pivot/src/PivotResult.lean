import PivotBound
import Mathlib.Data.Nat.Find
/-! Adapted from R84 OrbitResult. Any one Track suffices.
No action is undefined. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace TM17.Pivot
variable {k t u a n : ℕ} {s : Track}

def Bad (n : ℕ) := 4≤n ∧ Even n ∧ ∀ p q : ℕ, p.Prime → q.Prime → p+q≠n

def First (s : Track) (k : ℕ) := ¬Has (rowAt s k) ∧ ∀ j<k, Has (rowAt s j)

def report (s : Track) (n t : ℕ) :=
  run machine s.init t=some (view (endFrame n []))

theorem firstBad (h : First s k) : Bad (rowAt s k) := by
  obtain ⟨lo,he⟩ := s.large
  have even : 2∣rowAt s k := by unfold rowAt;omega
  exact ⟨by unfold rowAt;omega,even_iff_two_dvd.mpr even,
    fun p q hp hq eq => h.1 ⟨p,q,hp,hq,eq⟩⟩

theorem firstOutput (h : First s k) : ∃ t, report s (rowAt s k) t := by
  obtain ⟨i,_,reach⟩ := stage s h.2
  have big : 6≤rowAt s k := (s.large).1.trans (Nat.le_add_right _ _)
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
    repeats s.init t (t+2) ∧ run machine s.init t≠run machine s.init (t+1) := by
  have g := reportPeriod h 1
  unfold report at *
  constructor
  · exact ⟨by omega,h.trans g.symm⟩
  rw [run_add,h]
  intro e
  have f := congrArg (Option.map Prod.fst) e
  change some (1:Fin 17)=some 12 at f
  contradiction

theorem classify (s : Track) :
    Loop s.init ↔ ∃ k, Bad (rowAt s k) := by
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

theorem timed (rep : repeats s.init a u) :
    ∃ k, First s k ∧ Bad (rowAt s k) ∧ rowAt s k+1≤u ∧
      ∃ t, report s (rowAt s k) t := by
  obtain ⟨j,_,_,no⟩ := (classify s).mp ⟨a,u,rep⟩
  have bad : ¬Has (rowAt s j) := fun ⟨p,q,hp,hq,e⟩ => no p q hp hq e
  obtain ⟨i,first⟩ := leastIndex (s:=s) ⟨j,bad⟩
  obtain ⟨t,output⟩ := firstOutput first
  exact ⟨i,first,firstBad first,outputBound s (by have := s.large.1;unfold rowAt;omega) rep output,t,output⟩

theorem cover (s : Track) (bad : Bad n) : ∃ k, rowAt s k=n := by
  have lo : s.base≤n := by
    by_contra! h
    obtain ⟨p,q,hp,hq,e⟩ := s.below n bad.1 bad.2.1 h
    exact bad.2.2 _ _ hp hq e
  have even := s.large.2
  obtain ⟨i,ev⟩ := bad.2.1
  exact ⟨(n-s.base)/2,by unfold rowAt;omega⟩

theorem minimal (h : First s k) (bad : Bad n) : rowAt s k ≤ n := by
  obtain ⟨j,rfl⟩ := cover s bad
  by_contra! small
  have lt : j<k := by unfold rowAt at small;omega
  obtain ⟨a,b,ha,hb,e⟩ := h.2 j lt
  exact bad.2.2 _ _ ha hb e

theorem oneSeed (s : Track) : Loop s.init ↔ ∃ n, Bad n := by
  constructor
  · intro g
    obtain ⟨k,h⟩ := (classify s).mp g
    exact ⟨_,h⟩
  rintro ⟨n,h⟩
  obtain ⟨k,e⟩ := cover s h
  exact (classify s).mpr ⟨k,e.symm ▸ h⟩

theorem strongGoldbach (s : Track) :
    (∀ n : ℕ, 4≤n → Even n → Has n) ↔
    ∀ a u, a<u → run machine s.init a≠run machine s.init u := by
  constructor
  · intro g a u lt eq
    obtain ⟨n,lo,ev,no⟩ := (oneSeed s).mp ⟨a,u,lt,eq⟩
    obtain ⟨p,q,hp,hq,e⟩ := g n lo ev
    exact no p q hp hq e
  intro h n lo ev
  by_contra bad
  have b : Bad n := ⟨lo,ev,fun p q hp hq e => bad ⟨p,q,hp,hq,e⟩⟩
  obtain ⟨a,u,lt,eq⟩ := (oneSeed s).mpr ⟨n,b⟩
  exact h a u lt eq

end TM17.Pivot
#print axioms TM17.Pivot.reportPeriod
#print axioms TM17.Pivot.periodTwo
#print axioms TM17.Pivot.classify
#print axioms TM17.Pivot.timed
#print axioms TM17.Pivot.oneSeed
#print axioms TM17.Pivot.strongGoldbach
