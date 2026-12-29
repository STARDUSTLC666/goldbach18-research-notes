import SoloLast
/-! Complete equality relation on pairs of times. A failing row is
selected arithmetically. The cycle entry tick is determined without
running the binary machine or assuming the existence of a bad row. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 7000
namespace TM17.Solo
open Shift (firstMiss leastBad num leastStage firstExists small)
variable {k i j n : ℕ}

theorem exactAt (f : firstMiss k) (lt : i<j) :
    run table seed i=run table seed j ↔ trigger k≤i ∧ (j-i)%2=0 := by
  have diff : some (view (atM (num k))) ≠ some (view (atB (num k))) := by
    intro e
    have h : (12:Fin 17)=1 := congrArg Prod.fst (Option.some.inj e)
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
  have later : run table seed (i+d)=run table seed (j+d) := by
    rw [run_add,run_add table seed j,eq]
  rw [show i+d=trigger k-1 by unfold d;omega,q,
    loopForm f (by unfold d;omega : trigger k≤j+d)] at later
  split at later
  · have h : (4:Fin 17)=12 := congrArg Prod.fst (Option.some.inj later)
    contradiction
  · have h : (4:Fin 17)=1 := congrArg Prod.fst (Option.some.inj later)
    contradiction

theorem exactRepeat (lt : i<j) :
    run table seed i=run table seed j ↔
      ∃ k, leastBad (num k) ∧ trigger k≤i ∧ (j-i)%2=0 := by
  constructor
  · intro e
    have a : ¬goldbach := fun g => (Nat.ne_of_lt lt) (criterion.mpr g e)
    have b : ∃ n, bad n := by
      by_contra no
      exact a (fun n h ev => Classical.byContradiction (fun m => no ⟨n,h,ev,m⟩))
    obtain ⟨k,f⟩ := firstExists b
    exact ⟨k,leastStage.mp f,(exactAt f lt).mp e⟩
  rintro ⟨k,h,y⟩
  exact (exactAt (leastStage.mpr h) lt).mpr y

theorem quartic (fail : ¬Gold (num k)) :
    (num k)^4 + 4*(num k)^2 + 14272 + 64*k + 128*(prior k + rights (num k) (k+3)) ≤ 32*trigger k := by
  have a := synchrony k
  have b := Shift.quartic (k:=k) fail
  omega

theorem firstRepeat (f : leastBad (num k)) :
    let t := trigger k
    run table seed t=run table seed (t+2) ∧
    (∀ i j, i<j → j<t+2 → run table seed i≠run table seed j) ∧
    (num k)^4 + 4*(num k)^2 + 14272 ≤ 32*t := by
  have h := leastStage.mpr f
  refine ⟨(exactAt h (by omega : trigger k<trigger k+2)).mpr ⟨le_rfl,by omega⟩,?_,by have := quartic (k:=k) h.2;omega⟩
  intro i j ij bound e
  have := (exactAt h ij).mp e
  omega

theorem repeatBound (lt : i<j) (e : run table seed i=run table seed j) :
    ∃ n, leastBad n ∧ n^4 + 4*n^2 + 14272 ≤ 32*i ∧ n<i := by
  obtain ⟨k,l,h,_⟩ := (exactRepeat lt).mp e
  have q := (firstRepeat l).2.2
  have b : (num k)^4 + 4*(num k)^2 + 14272 ≤ 32*i := by omega
  refine ⟨num k,l,b,?_⟩
  have le : 10≤num k := small l.1
  have s := Nat.mul_le_mul_right (num k) (Nat.mul_le_mul (Nat.mul_le_mul le le) le)
  linarith only [s,b,Nat.zero_le ((num k)^2),Nat.zero_le (num k)]

end TM17.Solo
#print axioms TM17.Solo.exactRepeat
#print axioms TM17.Solo.firstRepeat
#print axioms TM17.Solo.repeatBound
