import SparkJoin
import RelayResult
/-! From the instant of the external table change, the trajectory is the
ordinary Relay search. A count after the first thirty steps absorbs all
the marks inherited from the first table. The final bound uses only time
elapsed after the external change. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace TM17.Spark
open Relay.Search (row input)
def begin : Config 17 := view (seed 21)

theorem finiteMarks (x : Tape 17) :
    Repeat.few (view x) (x.left.length + x.right.length + 1) := by
  let w := x.left.length + x.right.length + 1
  let f : ℕ → ℤ := fun i => (i:ℤ) - x.left.length
  refine ⟨(Finset.range w).image f, Finset.card_image_le.trans (by rw [Finset.card_range]), ?_⟩
  intro z b
  apply Finset.mem_image.mpr
  cases z with
  | negSucc i =>
    change x.left[i]?.getD false=true at b
    have h : i<x.left.length := by
      by_contra! no
      rw [List.getElem?_eq_none no] at b
      contradiction
    exact ⟨x.left.length-i-1, Finset.mem_range.mpr (by unfold w; omega),
      by unfold f; omega⟩
  | ofNat i =>
    have h : i≤x.right.length := by
      cases i with
      | zero => omega
      | succ j =>
        change x.right[j]?.getD false=true at b
        by_contra! no
        rw [List.getElem?_eq_none (by omega)] at b
        contradiction
    exact ⟨x.left.length+i, Finset.mem_range.mpr (by unfold w; omega),
      by unfold f; rw [show Int.ofNat i=(i:ℤ) from rfl]; omega⟩

def early : Tape 17 :=
  ⟨6, zero 17 [true,true,false,false], false, [false,true,false,true,true]⟩
theorem thirty : run Relay.table begin 30 = some (view early) :=
  iterate_sound (show Go Relay.table 30 (seed 21) early from rfl)

theorem short {n : ℕ} (lo : 4≤n) (hi : n<97) (ev : 2∣n) : Cut.hasPair n := by
  by_cases h : 8≤n
  · have s := Restart.shortRows ⟨n,hi⟩ h ev
    change (n-3).Prime ∨ (n-5).Prime ∨ (22≤n ∧ (n-7).Prime) at s
    rcases s with a|a|⟨_,a⟩
    · exact ⟨3,_,by decide,a,by omega⟩
    · exact ⟨5,_,by decide,a,by omega⟩
    exact ⟨7,_,by decide,a,by omega⟩
  rcases (show n=4 ∨ n=6 by omega) with rfl | rfl
  · exact ⟨2,2,by decide,by decide,rfl⟩
  exact ⟨3,3,by decide,by decide,rfl⟩

theorem initial : row 22 (input 19 3) :=
  ⟨19,3,by decide,by decide,by decide,by decide,rfl,
    Cut.coversFrom (by decide) (by decide) (by decide),rfl⟩

theorem arrive (i : ℕ) (prev : ∀ r<i, Cut.hasPair (22+2*r)) :
    ∃ t y, run Relay.table begin t=some y ∧ row (22+2*i) y := by
  induction i with
  | zero => exact ⟨wait 21,_,resume (by decide) (by decide),initial⟩
  | succ i ih =>
    obtain ⟨t,y,g,f⟩ := ih (fun r h => prev r (by omega))
    obtain ⟨z,⟨d,_,a⟩,r⟩ := (Relay.Search.complete f).1 (prev i (by omega))
    exact ⟨t+d,z,by rw [run_add,g,Option.bind_some,a],
      by rwa [show 22+2*(i+1)=22+2*i+2 by omega]⟩

theorem bound {i t : ℕ} (lt : i<t)
    (rep : run Relay.table begin i = run Relay.table begin t) :
    ∃ n, Repeat.bad n ∧ n<t := by
  by_contra no
  let k := (max t 58-21)/2
  have prev (r : ℕ) (h : r<k) : Cut.hasPair (22+2*r) := by
    by_cases tiny : 22+2*r<97
    · exact short (by omega) tiny (by omega)
    by_contra f
    exact no ⟨22+2*r,⟨by omega,by omega,f⟩,by unfold k at h;omega⟩
  obtain ⟨u,_,g,p,q,_,_,_,_,eq,_,rfl⟩ := arrive k prev
  obtain ⟨j,hj,hx⟩ := Repeat.earlier lt rep u
  have atj := hx.trans g
  unfold k at eq
  by_cases tiny : j<30
  · have count : Repeat.few begin 27 := finiteMarks (seed 21)
    have := Relay.Two.pairMarks (count.after atj)
    omega
  rw [show j=30+(j-30) by omega,run_add,thirty,Option.bind_some] at atj
  have count : Repeat.few (view early) 27 := finiteMarks early
  have := Relay.Two.pairMarks (count.after atj)
  omega

theorem exhaustive (h : ¬∃ j, Repeat.repeatAt Relay.table begin j) : Repeat.goldbach := by
  have full (i : ℕ) : Cut.hasPair (22+2*i) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      obtain ⟨_,_,g,f⟩ := arrive i ih
      by_contra b
      exact h (((Relay.Search.complete f).2 b).repeat g)
  intro n hn he
  by_cases lo : n<22
  · exact short hn (by omega) he
  have g := full ((n-22)/2)
  rwa [show 22+2*((n-22)/2)=n by omega] at g

theorem equivalence :
    ((∃ t, Repeat.repeatAt Relay.table begin t) ↔ ∃ n, Repeat.bad n) ∧
    (Function.Injective (run Relay.table begin) ↔ Repeat.goldbach) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨t,i,lt,_,a,b⟩
    obtain ⟨n,bad,_⟩ := bound lt (a.trans b.symm)
    exact ⟨n,bad⟩
  · rintro ⟨n,h,e,b⟩
    by_contra no
    exact b (exhaustive no n h e)
  · intro inject
    apply exhaustive
    rintro ⟨j,i,lt,_,a,b⟩
    exact (Nat.ne_of_lt lt) (inject (a.trans b.symm))
  intro g i j e
  rcases lt_trichotomy i j with h|h|h
  · obtain ⟨n,⟨a,b,c⟩,_⟩ := bound h e
    exact (c (g n a b)).elim
  · exact h
  obtain ⟨n,⟨a,b,c⟩,_⟩ := bound h e.symm
  exact (c (g n a b)).elim

theorem externalSwitch :
    let trajectory := fun t : ℕ => (run table (blank 0) 2211).bind
      (fun x => run Relay.table x t)
    let failure := fun n : ℕ => 4≤n ∧ 2∣n ∧
      ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n
    (∀ t, ∃ y, trajectory t=some y ∧ step Relay.table y≠none) ∧
    (Function.Injective trajectory ↔
      ∀ n : ℕ, 4≤n → 2∣n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) ∧
    ((∃ t, ∃ i<t, ∃ y, trajectory i=some y ∧ trajectory t=some y) ↔ ∃ n, failure n) ∧
    (∀ i t, i<t → trajectory i=trajectory t → ∃ n, failure n ∧ n<t) := by
  rw [seed21]
  exact ⟨Relay.live begin,equivalence.2,equivalence.1,fun _ _ h e => bound h e⟩

end TM17.Spark
#print axioms TM17.Spark.thirty
#print axioms TM17.Spark.bound
#print axioms TM17.Spark.externalSwitch
