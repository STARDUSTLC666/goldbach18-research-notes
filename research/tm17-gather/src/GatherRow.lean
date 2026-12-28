import Mathlib.Data.Nat.Find
import GatherReturn
import SplitView
/-! Starting with a supplied even row, the table returns the first
pair of primes encountered in descending order of the left operand.
If there is no such pair, it cycles at p=1. The free exit can be
filled with any action, including a stop. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Gather

def Pair (n a b : ℕ) := a.Prime ∧ b.Prime ∧ a+b=n
def Has (n : ℕ) := ∃ a b, Pair n a b

def First (n a b : ℕ) :=
  Pair n a b ∧ ∀ c d, Pair n c d → c≤a

variable (o : Slot) (l r : Bits) {p q n a b : ℕ}

theorem down (lo : 2≤p) (hi : 3≤q) (big : 8≤p+q) (even : (p+q)%2=0)
    (bad : ¬(p.Prime ∧ q.Prime)) :
    Run1 (table o) (entry p q l r) (entry (p-1) (q+1) l r) := by
  by_cases hp : p.Prime
  · have par := hp.eq_two_or_odd
    exact Run1.ofGo (by unfold rightTime;omega)
      (rightReturn o l r hp (by omega) (by omega) (fun h => bad ⟨hp,h⟩))
  exact Run1.ofGo (by unfold leftTime; omega) (leftReturn o l r lo hp q)

theorem arrive (ha : 1≤a) (bound : a≤p) (hi : 3≤q)
    (big : 8≤n) (even : n%2=0) (eq : p+q=n)
    (earlier : ∀ c d, Pair n c d → a<c → c≤p → False) :
    Run (table o) (entry p q l r) (entry a (n-a) l r) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases atEnd : a=p
    · rw [atEnd,show n-p=q by omega]
      exact Run.refl _
    have step := down o l r (by omega : 2≤p) hi (by omega) (by omega)
      (fun h => earlier p q ⟨h.1,h.2,eq⟩ (by omega) le_rfl)
    exact step.run.trans (ih (p-1) (by omega) (q:=q+1) (by omega) (by omega) (by omega)
      (fun c d h g e => earlier c d h g (by omega)))

def row (n : ℕ) (l r : Bits) := entry (n-3) 3 l (zero 8 r)

theorem primesOdd (big : 6≤n) (even : n%2=0) (h : Pair n a b) :
    3≤a ∧ 3≤b ∧ b%2=1 := by
  obtain ⟨hp,hq,e⟩ := h
  have := hp.two_le
  have := hq.two_le
  have := hp.eq_two_or_odd
  have := hq.eq_two_or_odd
  omega

theorem success (big : 6≤n) (even : n%2=0) (h : First n a b) :
    Run1 (table o) (row n l r) (outlet a b l r) := by
  obtain ⟨pair,best⟩ := h
  obtain ⟨left,right,odd⟩ := primesOdd big even pair
  obtain ⟨pa,pb,eq⟩ := pair
  have goal := primeOutlet o l r pa pb odd
  by_cases full : 8≤n
  · have path := arrive o l (zero 8 r) (by omega : 1≤a) (show a≤n-3 by omega)
      (le_refl 3) full even (by omega) (fun c d f lt _ => by have := best c d f;omega)
    rw [show n-a=b by omega] at path
    exact path.trans_run1 goal
  unfold row
  rw [show n-3=a by omega,show 3=b by omega]; exact goal

theorem miss (big : 6≤n) (even : n%2=0) (h : ¬Has n) :
    Run (table o) (row n l r) (entry 1 (n-1) l (zero 8 r)) := by
  have ne : n≠6 := by
    rintro rfl
    exact h ⟨3,3,Nat.prime_three,Nat.prime_three,rfl⟩
  exact arrive o l (zero 8 r) (le_refl 1) (by omega : 1≤n-3)
    (le_refl 3) (by omega : 8≤n) even (by omega) (fun c d f _ _ => h ⟨c,d,f⟩)

theorem chooseFirst (h : Has n) : ∃ a b, First n a b := by
  classical
  let P : ℕ → Prop := fun b => ∃ a, Pair n a b
  have someB : ∃ b,P b := by obtain ⟨x,y,g⟩ := h; exact ⟨y,x,g⟩
  obtain ⟨a,v⟩ := Nat.find_spec someB
  refine ⟨a,Nat.find someB,v,?_⟩
  intro c d u
  have := Nat.find_min' someB (show P d from ⟨c,u⟩)
  have := v.2.2
  have := u.2.2
  omega

def Stops (M : Machine 17) (x : Config 17) :=
  ∃ t y, run M x t=some y ∧ step M y=none

private theorem stays {M : Machine 17} {x y : Tape 17}
    (h : Run M x y) (g : Go M 2 y y) : ¬Stops M (view x) := by
  obtain ⟨u,h⟩ := h
  rintro ⟨t,z,v,d⟩
  have no : run M (view x) (t+1)=none := by
    change (run M (view x) t).bind _=none
    rw [v,Option.bind_some,d]
  have repeatGo (i : ℕ) : Go M (u+2*i) x y := by
    induction i with
    | zero => exact h
    | succ i ih => exact (ih.plus g).time (by omega)
  have long := iterate_sound (repeatGo (t+1))
  rw [show u+2*(t+1)=t+1+(u+t+1) by omega,run_add,no] at long
  contradiction

theorem stopsIff (big : 6≤n) (even : n%2=0) :
    Stops (table none) (view (row n l r)) ↔ Has n := by
  constructor
  · intro h
    by_contra bad
    exact stays (miss none l r big even bad) (edge none l (zero 8 r) (n-1)) h
  intro h
  obtain ⟨a,b,w⟩ := chooseFirst h
  obtain ⟨t,_,d⟩ := (success none l r big even w).reaches
  exact ⟨t,_,d,rfl⟩

theorem inputIff (big : 6≤n) (even : n%2=0) :
    Stops (table none) (Split.pair' (n-3) 3) ↔
      ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n := by
  have h := Split.viewPair (n-3) 3 (by omega) allZero_nil (allZero_zero 7 allZero_nil)
  rw [←h]
  exact stopsIff [false] [] big even

end TM17.Gather
#print axioms TM17.Gather.arrive
#print axioms TM17.Gather.success
#print axioms TM17.Gather.miss
#print axioms TM17.Gather.stopsIff
#print axioms TM17.Gather.inputIff
