import RelaySearch
import RepeatMarks
import RelaySeed
/-! With just two marks the actual row search begins at ten.
All statements below refer to the fixed table and start state zero. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace TM17.Relay.Two
open Search (input row)

theorem two : Repeat.few Relay.seed 2 := by
  refine ⟨{9,10},by decide,?_⟩
  intro z h
  simpa [Relay.seed] using h

theorem pairMarks {p q b : ℕ} (e : Repeat.few (input p q) b) : p+q+2≤b := by
  obtain ⟨s,h,all⟩ := e
  let f := fun i : ℕ => if i≤p then (i:ℤ)-p else (i:ℤ)-p+1
  have sub : Set.MapsTo f ↑(Finset.range (p+q+2)) ↑s := by
    intro i mem
    have lt := Finset.mem_range.mp mem
    apply all
    apply (Search.read p q [] allZero_nil (f i)).mpr
    unfold f
    split <;> omega
  have inj : Set.InjOn f ↑(Finset.range (p+q+2)) := by
    intro i _ j _ eq
    unfold f at eq
    split_ifs at eq <;> omega
  rw [←Finset.card_range (p+q+2)]
  exact (Finset.card_le_card_of_injOn f sub inj).trans h

theorem start : row 10 (input 7 3) :=
  ⟨7,3,by decide,by decide,by decide,by decide,rfl,
    Cut.coversFrom (by decide) (by decide) (by decide),rfl⟩

theorem arrive (i : ℕ) (prev : ∀ r<i, Cut.hasPair (10+2*r)) :
    ∃ t y, 399+i≤t ∧ run table Relay.seed t=some y ∧ row (10+2*i) y := by
  induction i with
  | zero => exact ⟨399,_,le_rfl,boot,start⟩
  | succ i ih =>
    obtain ⟨t,y,ht,g,f⟩ := ih (fun r h => prev r (by omega))
    obtain ⟨z,⟨d,pos,a⟩,r⟩ := (Search.complete f).1 (prev i (by omega))
    exact ⟨t+d,z,by omega,by rw [run_add,g,Option.bind_some,a],
      by rwa [show 10+2*(i+1)=10+2*i+2 by omega]⟩

theorem bound {i t : ℕ} (lt : i<t) (rep : run table Relay.seed i=run table Relay.seed t) :
    ∃ n, Repeat.bad n ∧ n<t := by
  by_contra no
  let j := (t-9)/2
  have prev (r : ℕ) (h : r<j) : Cut.hasPair (10+2*r) := by
    by_contra f
    exact no ⟨10+2*r,⟨by omega,by omega,f⟩,by unfold j at h;omega⟩
  obtain ⟨_,_,_,g,p,q,_,_,_,_,eq,_,rfl⟩ := arrive j prev
  have card := pairMarks (Repeat.markLimit two lt rep g)
  unfold j at eq
  omega

theorem exhaustive (h : ¬∃ j, Repeat.repeatAt table Relay.seed j) : Repeat.goldbach := by
  have full (i : ℕ) : Cut.hasPair (10+2*i) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      obtain ⟨_,_,_,g,f⟩ := arrive i ih
      by_contra b
      exact h (((Search.complete f).2 b).repeat g)
  intro n hn he
  by_cases lo : n<10
  · have cases : n=4 ∨ n=6 ∨ n=8 := by omega
    rcases cases with rfl|rfl|rfl
    · exact ⟨2,2,by decide,by decide,rfl⟩
    · exact ⟨3,3,by decide,by decide,rfl⟩
    exact ⟨3,5,by decide,by decide,rfl⟩
  have g := full ((n-10)/2)
  rwa [show 10+2*((n-10)/2)=n by omega] at g

theorem equivalence :
    ((∃ t, Repeat.repeatAt table Relay.seed t) ↔ ∃ n, Repeat.bad n) ∧
    (∀ t, Repeat.repeatAt table Relay.seed t → ∃ n, Repeat.bad n ∧ n<t) ∧
    (Function.Injective (run table Relay.seed) ↔ Repeat.goldbach) := by
  have timed (t) (h : Repeat.repeatAt table Relay.seed t) :
      ∃ n, Repeat.bad n ∧ n<t := by
    obtain ⟨i,lt,_,a,b⟩ := h
    exact bound lt (a.trans b.symm)
  refine ⟨⟨?_,?_⟩,timed,⟨?_,?_⟩⟩
  · rintro ⟨t,h⟩
    obtain ⟨n,b,_⟩ := timed t h
    exact ⟨n,b⟩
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

end TM17.Relay.Two
#print axioms TM17.Relay.Two.pairMarks
#print axioms TM17.Relay.Two.arrive
#print axioms TM17.Relay.Two.bound
#print axioms TM17.Relay.Two.equivalence
