import SparkPulse
import SparkSearch
/-! The single externally redirected move and the first ten moves
are included in the full-trajectory injectivity and time statements. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace TM17.Spark

theorem changedSlots : ∀ (s : Fin 17) (b : Bool),
    act table s b ≠ act Relay.table s b ↔
      s=0 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=10 ∨ s=11 ∨ (s=12 ∧ b=false) ∨ s=13 := by
  decide +kernel

end TM17.Spark
namespace TM17.Pulse

def control (t : ℕ) : Machine 17 := if t=10 then redirect 0 else Relay.table

theorem transition (t : ℕ) :
    trajectory (t+1) = (trajectory t).bind (step (control t)) := by
  rcases lt_trichotomy t 10 with h|rfl|h
  · rw [first (by omega),first (by omega),control,ite_eq_right (by omega)]
    rfl
  · rw [later (by decide),first (by decide),control,ite_eq_left rfl]
    exact single.symm
  rw [later (by omega),later h,control,ite_eq_right (by omega)]
  rfl

theorem live (t : ℕ) : ∃ y, trajectory t=some y ∧ step (control t) y≠none := by
  rcases lt_trichotomy t 10 with h|rfl|h
  · rw [first (by omega),control,ite_eq_right (by omega)]
    exact Relay.live _ t
  · rw [first (by decide),control,ite_eq_left rfl]
    refine ⟨_,scan 10,?_⟩
    have g := single
    rw [scan, original,Option.bind_some] at g
    rw [g]
    exact Option.some_ne_none _
  rw [later h,control,ite_eq_right (by omega)]
  exact Relay.live _ t

theorem bound {i t : ℕ} (lt : i<t) (rep : trajectory i=trajectory t) :
    ∃ n, Repeat.bad n ∧ n<t := by
  by_cases tiny : t≤10
  · rw [first (by omega),first tiny] at rep
    exact (different lt rep).elim
  rw [later (t:=t) (by omega)] at rep
  by_cases old : i≤10
  · rw [first old] at rep
    by_contra no
    let k := (t-9)/2
    have prev (r : ℕ) (h : r<k) : Cut.hasPair (10+2*r) := by
      by_contra f
      exact no ⟨10+2*r,⟨by omega,by omega,f⟩,by unfold k at h;omega⟩
    obtain ⟨u,_,_,g,p,q,_,_,_,_,eq,_,rfl⟩ := Relay.Two.arrive k prev
    have count := Relay.Two.pairMarks (Relay.Two.two.after g)
    have cost : t≤u := by unfold k at eq;omega
    have impossible : run Relay.table (blank 0) (i+(u-t)) =
        some (Relay.Search.input p q) := by
      rw [run_add,rep,←run_add,show t+(u-t)=u by omega,g]
    rw [scan] at impossible
    have key := congrArg Prod.fst (Option.some.inj impossible)
    exact (by decide : (0:Fin 17)≠15) key
  rw [later (by omega)] at rep
  exact Relay.Two.bound lt rep

theorem repetition :
    (∃ t, ∃ i<t, ∃ y, trajectory i=some y ∧ trajectory t=some y) ↔ ∃ n, Repeat.bad n := by
  constructor
  · rintro ⟨t,i,h,y,a,b⟩
    obtain ⟨n,bad,_⟩ := bound h (a.trans b.symm)
    exact ⟨n,bad⟩
  intro h
  obtain ⟨t,i,lt,y,a,b⟩ := Relay.Two.equivalence.1.mpr h
  obtain ⟨z,c,_⟩ := Relay.live y 11
  exact ⟨t+11,i+11,by omega,z,
    by rw [later (by omega),run_add,a];exact c,
    by rw [later (by omega),run_add,b];exact c⟩

theorem equivalence : Function.Injective trajectory ↔ Repeat.goldbach := by
  constructor
  · intro inject n lo ev
    by_contra no
    obtain ⟨_,_,h,_,a,b⟩ := repetition.mpr ⟨n,lo,ev,no⟩
    exact (Nat.ne_of_lt h) (inject (a.trans b.symm))
  intro g i j e
  rcases lt_trichotomy i j with h|h|h
  · obtain ⟨n,⟨a,b,c⟩,_⟩ := bound h e
    exact (c (g n a b)).elim
  · exact h
  obtain ⟨n,⟨a,b,c⟩,_⟩ := bound h e.symm
  exact (c (g n a b)).elim

theorem oneRedirect :
    let failure := fun n : ℕ => 4≤n ∧ 2∣n ∧
      ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n
    trajectory 0 = some (blank 0) ∧
    (∀ t, trajectory (t+1) = (trajectory t).bind (step (control t))) ∧
    (∀ t, ∃ y, trajectory t=some y ∧ step (control t) y≠none) ∧
    (Function.Injective trajectory ↔
      ∀ n : ℕ, 4≤n → 2∣n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) ∧
    ((∃ t, ∃ i<t, ∃ y, trajectory i=some y ∧ trajectory t=some y) ↔ ∃ n, failure n) ∧
    (∀ i t, i<t → trajectory i=trajectory t → ∃ n, failure n ∧ n<t) :=
  ⟨rfl,transition,live,equivalence,repetition,fun _ _ h e => bound h e⟩

end TM17.Pulse
#print axioms TM17.Spark.changedSlots
#print axioms TM17.Pulse.transition
#print axioms TM17.Pulse.bound
#print axioms TM17.Pulse.oneRedirect
