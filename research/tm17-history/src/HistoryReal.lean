import HistoryFour
import NextLatch
/-! Realizability along the entire nonterminal trajectory.
M0 moves right onto 1 away from the exhaustion cycle. Q0 moves
left onto the 1 just written by J1. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM17.Next.History
open Touch
variable {x y : Config 17} {t : ℕ}

theorem cameFromJ : ∀ p, dst p=16 → out p=(true,true) := by decide +kernel

theorem behind (h : run machine initial t=some x) (e : x.1=16) : x.2 (-1)=true := by
  cases t with
  | zero =>
    have a : initial=x := Option.some.inj h
    rw [←a] at e
    exact ((show initial.1≠16 by decide) e).elim
  | succ t =>
    rw [run_add] at h
    obtain ⟨z,_,a⟩ := Option.bind_eq_some_iff.mp h
    have s := shape (show step machine z=some x from a)
    rw [←s] at e ⊢
    have g : out (key z)=(true,true) := cameFromJ _ e
    change (paint z.2 (op (key z))).2 (-1)=true
    unfold paint
    have dir : (op (key z)).2.1=true := congrArg Prod.snd g
    rw [dir]
    exact congrArg Prod.fst g

theorem valid (h : run machine initial t=some x) (a : step machine x=some y)
    (nx : ¬flag x) (s : key x=(16,false) ∨ key x=(12,false)) : y.2 0=true := by
  rw [←shape a]
  rcases s with v|v <;> rw [v]
  · exact behind h (congrArg Prod.fst v)
  change x.2 1=true
  by_contra v'
  exact nx (.inl ⟨congrArg Prod.fst v,congrArg Prod.snd v,Bool.eq_false_iff.mpr v'⟩)

theorem remains (h : step machine x=some y) (ny : ¬flag y) : ¬flag x := by
  have a : step machine0 (lift x)=some (lift y) := by rw [liftStep,h];rfl
  exact fun v => ny ((relabel _).mp ((circuit a).1.mpr (.inl ((relabel _).mpr v))))

theorem works : ∀ q r p b, ((p=(16,false) ∨ p=(12,false)) → b=true) →
    act (variant q r) (redirect q r p) b=some (send (redirect q r) (link p b)) := by
  decide +kernel

theorem simulate (q r : Bool) (h : run machine initial t=some x) (a : step machine x=some y)
    (nx : ¬flag x) :
    run (variant q r) initial (t+1)=some (redirect q r (key x),y.2) := by
  rw [←shape a]
  induction t generalizing x y with
  | zero =>
    have v : initial=x := Option.some.inj h
    rw [←v]
    rfl
  | succ t ih =>
    rw [run_add] at h
    obtain ⟨z,h,e'⟩ := Option.bind_eq_some_iff.mp h
    have e : step machine z=some x := e'
    have nz := remains e nx
    rw [run_add,ih h e nz,shape e,Option.bind_some]
    change (act (variant q r) (redirect q r (key z)) (x.2 0)).map (paint x.2)=_
    rw [works q r _ _ (valid h e nz),followsKey e]
    rfl

theorem attained (q r : Bool) : Redirects (variant q r) (redirect q r) initial 0 := by
  intro t x y h g u _
  rw [zero_add]
  exact simulate q r h g u

end TM17.Next.History
#print axioms TM17.Next.History.valid
#print axioms TM17.Next.History.attained
