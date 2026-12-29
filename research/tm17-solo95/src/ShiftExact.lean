import ShiftLast
/-! Complete equality relation on pairs of times. A failing row is
selected arithmetically. The cycle entry tick is determined without
running the binary machine or assuming the existence of a bad row. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 7000
namespace TM17.Shift
variable {k i j n : ℕ}

theorem exactAt (f : firstMiss k) (lt : i<j) :
    run table two i=run table two j ↔ trigger k≤i ∧ (j-i)%2=0 := by
  have diff : some (view (atB (num k))) ≠ some (view (atM (num k))) := by
    intro e
    have h : (1:Fin 17)=12 := congrArg Prod.fst (Option.some.inj e)
    contradiction
  by_cases le : trigger k≤i
  · rw [loopForm f le,loopForm f (by omega : trigger k≤j)]
    split <;> split
    · exact iff_of_true rfl ⟨le,by omega⟩
    · exact iff_of_false diff (by omega)
    · exact iff_of_false (Ne.symm diff) (by omega)
    · exact iff_of_true rfl ⟨le,by omega⟩
  refine iff_of_false ?_ (by omega)
  intro eq
  obtain ⟨pos,q⟩ := beforeTrigger f
  let d := trigger k-1-i
  have later : run table two (i+d)=run table two (j+d) := by
    rw [run_add,run_add table two j,eq]
  rw [show i+d=trigger k-1 by unfold d;omega,q,
    loopForm f (by unfold d;omega : trigger k≤j+d)] at later
  split at later
  · have h : (16:Fin 17)=1 := congrArg Prod.fst (Option.some.inj later)
    contradiction
  · have h : (16:Fin 17)=12 := congrArg Prod.fst (Option.some.inj later)
    contradiction

def leastBad (n : ℕ) := bad n ∧ ∀ m, bad m → n≤m

theorem small (b : bad n) : 10≤n := by
  obtain ⟨l,e,miss⟩ := b
  by_contra! lt
  apply miss
  have h : n=4 ∨ n=6 ∨ n=8 := by omega
  rcases h with rfl|rfl|rfl
  · exact ⟨2,2,rfl,by decide,by decide⟩
  · exact ⟨3,3,rfl,by decide,by decide⟩
  · exact ⟨5,3,rfl,by decide,by decide⟩

theorem leastStage : firstMiss k ↔ leastBad (num k) := by
  constructor
  · rintro ⟨prev,miss⟩
    refine ⟨⟨by unfold num;omega,by unfold num;omega,miss⟩,?_⟩
    intro m b
    have lo := small b
    obtain ⟨_,ev,mn⟩ := b
    by_contra! lt
    have step := prev ((m-10)/2) (by unfold num at lt;omega)
    rw [show num ((m-10)/2)=m by unfold num; omega] at step
    exact mn step
  rintro ⟨⟨_,_,miss⟩,lo⟩
  refine ⟨?_,miss⟩
  intro u h
  by_contra b
  have r := lo (num u) ⟨by unfold num;omega,by unfold num;omega,b⟩
  unfold num at r
  omega

theorem firstExists (a : ∃ n, bad n) : ∃ k, firstMiss k := by
  obtain ⟨n,b⟩ := a
  suffices ∀ u, bad u → ∃ k, firstMiss k from this n b
  intro u h
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases e : ∃ i<u, bad i
    · obtain ⟨i,l,z⟩ := e
      exact ih i l z
    have pos := small h
    have ev := h.2.1
    refine ⟨(u-10)/2,leastStage.mpr ?_⟩
    rw [show num ((u-10)/2)=u by unfold num;omega]
    exact ⟨h,fun m b => Nat.le_of_not_gt (fun lt => e ⟨m,lt,b⟩)⟩

theorem exactRepeat (lt : i<j) :
    run table two i=run table two j ↔
      ∃ k, leastBad (num k) ∧ trigger k≤i ∧ (j-i)%2=0 := by
  constructor
  · intro e
    have a : ¬goldbach := fun g => (Nat.ne_of_lt lt) (twoMarks.mpr g e)
    have b : ∃ n, bad n := by
      by_contra no
      exact a (fun n h ev => Classical.byContradiction (fun m => no ⟨n,h,ev,m⟩))
    obtain ⟨k,f⟩ := firstExists b
    exact ⟨k,leastStage.mp f,(exactAt f lt).mp e⟩
  rintro ⟨k,h,y⟩
  exact (exactAt (leastStage.mpr h) lt).mpr y

theorem firstRepeat (f : leastBad (num k)) :
    let t := trigger k
    run table two t=run table two (t+2) ∧
    (∀ i j, i<j → j<t+2 → run table two i≠run table two j) ∧
    (num k)^4 + 4*(num k)^2 + 14944 ≤ 32*t := by
  have h := leastStage.mpr f
  refine ⟨(exactAt h (by omega : trigger k<trigger k+2)).mpr ⟨le_rfl,by omega⟩,?_,quartic h.2⟩
  intro i j ij bound e
  have := (exactAt h ij).mp e
  omega

theorem repeatBound (lt : i<j) (e : run table two i=run table two j) :
    ∃ n, leastBad n ∧ n^4 + 4*n^2 + 14944 ≤ 32*i ∧ n<i := by
  obtain ⟨k,l,h,_⟩ := (exactRepeat lt).mp e
  have q := (firstRepeat l).2.2
  have b : (num k)^4 + 4*(num k)^2 + 14944 ≤ 32*i := by omega
  refine ⟨num k,l,b,?_⟩
  have le : 10≤num k := small l.1
  have s := Nat.mul_le_mul_right (num k) (Nat.mul_le_mul (Nat.mul_le_mul le le) le)
  linarith only [s,b,Nat.zero_le ((num k)^2),Nat.zero_le (num k)]

end TM17.Shift
#print axioms TM17.Shift.exactRepeat
#print axioms TM17.Shift.firstRepeat
#print axioms TM17.Shift.repeatBound
