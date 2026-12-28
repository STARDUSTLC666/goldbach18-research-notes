import FoldResult
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
/-!
# An exact runtime criterion and a nonuniform split of the public proposition
Here an undefined instruction costs no move. No value of a maximal time
is computed or assumed. These statements do not provide a submission table.
-/
set_option autoImplicit false
namespace TM17.Fold.Clock
open Rows (Bad Has HaltAt BlankSpec PublicGoal)
abbrev Table := Machine 17
abbrev Stops (M : Table) := HaltAt M (blank 0)
def Pays (M : Table) (n : ℕ) := ∃ t, Stops M t ∧ n ≤ 2*t+4

theorem before {M : Table} {t u : ℕ} (h : Stops M t) {x : Config 17}
    (g : run M (blank 0) u=some x) : u ≤ t := by
  obtain ⟨y,f,r⟩ := h
  by_contra! gt
  have d : run M (blank 0) (t+1)=none := by
    change (run M (blank 0) t).bind _=none
    rw [f,Option.bind_some,r]
  rw [show u=t+1+(u-(t+1)) by omega,run_add,d] at g
  contradiction

theorem unique {M : Table} {t u : ℕ} (h : Stops M t) (g : Stops M u) : t=u := by
  have f {a b : ℕ} (k : Stops M a) (e : Stops M b) : b≤a := by
    obtain ⟨_,v,_⟩ := e
    exact before k v
  exact Nat.le_antisymm (f g h) (f h g)

/-- The run need only be long enough in the case where n is the least failure. -/
theorem byLeast : PublicGoal ↔ ∀ n, Least n → ∃ M, Pays M n := by
  constructor
  · intro ok n l
    obtain ⟨M,h,d⟩ := Rows.matchesGoal.mp ok
    obtain ⟨t,a⟩ := h.mpr ⟨n,l.1⟩
    obtain ⟨m,b,u⟩ := d t a
    exact ⟨M,t,a,(l.2 m b).trans u⟩
  intro h
  by_cases ex : ∃ n, Bad n
  · obtain ⟨n,l⟩ := leastOfExists ex
    obtain ⟨M,t,st,le⟩ := h n l
    refine Rows.matchesGoal.mpr ⟨M,⟨fun _ => ex,fun _ => ⟨t,st⟩⟩,?_⟩
    intro u stop
    rw [unique stop st]
    exact ⟨n,l.1,le⟩
  exact Rows.matchesGoal.mpr ⟨program,exactScope.mpr ex⟩

def Handles (P : ℕ → Prop) (M : Table) :=
  ∀ n, Least n → P n → Pays M n

theorem split (P : ℕ → Prop) :
    PublicGoal ↔ ∃ A B : Table, Handles P A ∧ Handles (fun n => ¬ P n) B := by
  constructor
  · intro h
    obtain ⟨M,g,f⟩ := Rows.matchesGoal.mp h
    have a (n : ℕ) (l : Least n) : Pays M n := by
      obtain ⟨t,k⟩ := g.mpr ⟨n,l.1⟩
      obtain ⟨m,b,v⟩ := f t k
      exact ⟨t,k,(l.2 m b).trans v⟩
    exact ⟨M,M,fun n l _ => a n l,fun n l _ => a n l⟩
  rintro ⟨A,B,u,v⟩
  refine byLeast.mpr ?_
  intro n l
  by_cases p : P n
  · exact ⟨A,u n l p⟩
  exact ⟨B,v n l p⟩

theorem twoClasses :
    PublicGoal ↔ ∃ A B : Table, Handles (fun n => n%6≠4) A ∧ Handles (fun n => n%6=4) B := by
  simpa only [ne_eq,not_not] using split (fun n => n%6≠4)

/-- Single distant mark anywhere on the run. No order of tests is prescribed. -/
def Far (M : Table) (n : ℕ) := ∃ u x, run M (blank 0) u=some x ∧
  ∃ i : ℤ, x.2 i=true ∧ ((n:ℤ) ≤ 2*i+4 ∨ (n:ℤ) ≤ -2*i+4)

theorem viaMark {M : Table} {n : ℕ} (f : Far M n) (g : ∃ t, Stops M t) : Pays M n := by
  obtain ⟨t,b⟩ := g
  obtain ⟨u,x,h,i,p,le⟩ := f
  have := before b h
  have := radius h i p
  exact ⟨t,b,by omega⟩

theorem signalCriterion :
    PublicGoal ↔ ∀ q, (∃ i, trace i=some (pair 1 q)) → ∃ M, Pays M (q+1) := by
  constructor
  · exact fun h q i => byLeast.mp h _ ((readsLeast q).mp i)
  intro h
  refine byLeast.mpr ?_
  intro n l
  obtain ⟨q,rfl⟩ : ∃ q, n=q+1 := ⟨n-1,by have := atLeastSix l.1;omega⟩
  exact h q ((readsLeast q).mpr l)

/-- This convention counts successful moves only. -/
def MaxTime (s : ℕ) := (∃ M, Stops M s) ∧ ∀ M t, Stops M t → t≤s

private theorem maximumOf {α : Type} [Fintype α] (p : α → ℕ → Prop)
    (det : ∀ i t u, p i t → p i u → t=u) (init : ∃ i t, p i t) :
    ∃ s, (∃ i, p i s) ∧ ∀ i t, p i t → t≤s := by
  classical
  let H : Finset α := Finset.univ.filter fun i => ∃ t, p i t
  obtain ⟨z,hz⟩ := init
  have nonempty : H.Nonempty :=
    ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩
  let clock (i : α) : ℕ :=
    if h : ∃ t, p i t then Classical.choose h else 0
  have ok (i : α) (a : i ∈ H) : p i (clock i) := by
    have ex : ∃ t, p i t := (Finset.mem_filter.mp a).2
    unfold clock
    rw [dite_eq_left ex]
    exact Classical.choose_spec ex
  obtain ⟨i,h,top⟩ := Finset.exists_max_image H clock nonempty
  refine ⟨clock i,⟨i,ok i h⟩,?_⟩
  intro j t b
  have mem : j∈H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,b⟩
  rw [det j _ _ b (ok j mem)]
  exact top j mem

theorem maximum : ∃ s, MaxTime s :=
  maximumOf Stops (fun _ _ _ => unique) ⟨fun _ => (none,none),0,blank 0,rfl,rfl⟩

theorem exactBound {s : ℕ} (mx : MaxTime s) :
    PublicGoal ↔ ∀ n, Least n → n≤2*s+4 := by
  rw [byLeast]
  constructor
  · intro h n l
    obtain ⟨M,t,b,v⟩ := h n l
    have := mx.2 M t b
    omega
  intro h n l
  obtain ⟨M,a⟩ := mx.1
  exact ⟨M,s,a,h n l⟩

theorem cutoff {s : ℕ} (mx : MaxTime s) :
    PublicGoal ↔ ((∀ n, n≤2*s+4 → ¬Bad n) → ¬∃ n, Bad n) := by
  rw [exactBound mx]
  constructor
  · intro h clear fail
    obtain ⟨n,l⟩ := leastOfExists fail
    exact clear n (h n l) l.1
  intro f n l
  by_contra! small
  exact f (fun m u a => (by have := l.2 m a;omega)) ⟨n,l.1⟩

end TM17.Fold.Clock
#print axioms TM17.Fold.Clock.byLeast
#print axioms TM17.Fold.Clock.twoClasses
#print axioms TM17.Fold.Clock.viaMark
#print axioms TM17.Fold.Clock.signalCriterion
#print axioms TM17.Fold.Clock.maximum
#print axioms TM17.Fold.Clock.exactBound
#print axioms TM17.Fold.Clock.cutoff
