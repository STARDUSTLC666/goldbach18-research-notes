import LiftLive
/-! Exact progression of row sums. The right-composite branch advances
without certifying a decomposition, so this is not a Goldbach reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Lift

def atIndex : ℕ → Frame
  | 0 => first
  | n+1 => (atIndex n).next

def clock : ℕ → ℕ
  | 0 => 510
  | n+1 => clock n + (atIndex n).cost

theorem timeline (i : ℕ) : (atIndex i).valid ∧
    run board (blank 0) (clock i)=some (atIndex i).config := by
  induction i with
  | zero => exact ⟨by unfold atIndex Frame.valid Frame.q first;decide,boot⟩
  | succ i ih =>
    refine ⟨Frame.closed ih.1,?_⟩
    rw [clock,run_add,ih.2,Option.bind_some]
    exact Frame.transition ih.1

theorem jump (i : ℕ) :
    (atIndex (i+1)).total = (atIndex i).total +
      if (atIndex i).p.Prime then (if (atIndex i).q.Prime then 2 else 1) else 0 := by
  obtain ⟨hp,hu,hq⟩ := (timeline i).1
  rw [atIndex,Frame.next]
  split
  · split
    · simp only [Frame.total,Frame.q] at *;omega
    · obtain ⟨a,b⟩ := Frame.bounds hq (by assumption)
      simp only [Frame.total,Frame.q] at *;omega
  · simp only [Frame.total,Frame.q] at *;omega

theorem advancePrime (i : ℕ) :
    ∃ j, i≤j ∧ (atIndex j).total=(atIndex i).total ∧ (atIndex j).p.Prime := by
  by_cases prime : (atIndex i).p.Prime
  · exact ⟨i,le_rfl,rfl,prime⟩
  have step := (Frame.progress (timeline i).1).2 prime
  have lt : (atIndex (i+1)).p<(atIndex i).p := step.2
  obtain ⟨j,ge,eq,hj⟩ := advancePrime (i+1)
  exact ⟨j,by omega,eq.trans step.1.symm,hj⟩
termination_by (atIndex i).p

theorem oddJump {i : ℕ} (h : (atIndex i).total%2=1) (hp : (atIndex i).p.Prime) :
    (atIndex (i+1)).total = (atIndex i).total+1 := by
  rw [jump,ite_eq_left hp]
  obtain ⟨a,_,b⟩ := (timeline i).1
  have bad : ¬(atIndex i).q.Prime := by
    intro q
    have e := hp.eq_two_or_odd
    have f := q.eq_two_or_odd
    unfold Frame.total at h
    omega
  rw [ite_eq_right bad]

theorem nextEven {i : ℕ} (h : (atIndex i).total%2=0) :
    ∃ j, i<j ∧ (atIndex j).total=(atIndex i).total+2 := by
  obtain ⟨j,ge,eq,p⟩ := advancePrime i
  have e := jump j
  rw [ite_eq_left p] at e
  split at e
  · exact ⟨j+1,by omega,by omega⟩
  obtain ⟨k,ge',eq',p'⟩ := advancePrime (j+1)
  have e' := oddJump (i:=k) (by omega) p'
  exact ⟨k+1,by omega,by omega⟩

theorem everyEven {n : ℕ} (ge : 10≤n) (even : n%2=0) :
    ∃ i, (atIndex i).total=n ∧
      run board (blank 0) (clock i)=some (atIndex i).config := by
  obtain ⟨k,rfl⟩ : ∃ k,n=10+2*k := ⟨(n-10)/2,by omega⟩
  suffices ∃ i,(atIndex i).total=10+2*k by
    obtain ⟨i,eq⟩ := this
    exact ⟨i,eq,(timeline i).2⟩
  clear ge even
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨i,eq⟩ := ih
    obtain ⟨j,_,e⟩ := nextEven (i:=i) (by omega)
    exact ⟨j,by omega⟩

end TM17.Lift
#print axioms TM17.Lift.timeline
#print axioms TM17.Lift.jump
#print axioms TM17.Lift.everyEven
