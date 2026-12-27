import RightWindow
/-! Order properties of positive pair reachability under the exact unit stop.
No assumption about first returns, a blank start, or a state budget. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace SesameDown.Window
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q i n m t : ℕ} {x y : Config k}

structure Laws (M : Machine k) (o z : Fin k) : Prop where
  rules : pairRules M o
  unit : ∀ q : ℕ, 2 ≤ q → reaches M (pair o 1 q) (output z (q+1))
  stop : ∀ n : ℕ, step M (output z n) = none

def Ends (M : Machine k) (z : Fin k) (x : Config k) (n : ℕ) : Prop :=
  ∃ t, run M x t = some (output z n)

variable (a : Laws M o z)

theorem before (path : reaches M x y) (fin : Ends M z y n) : Ends M z x n := by
  obtain ⟨s,_,f⟩ := path
  obtain ⟨u,g⟩ := fin
  refine ⟨s+u,?_⟩
  rw [run_add,f]
  exact g

include a

theorem remaining (path : reaches M x y) (fin : run M x t = some (output z n)) :
    ∃ b < t, run M y b = some (output z n) := by
  obtain ⟨s,hs,g⟩ := path
  by_cases e : s ≤ t
  · refine ⟨t-s,by omega,?_⟩
    rw [show t=s+(t-s) by omega,run_add,g] at fin
    exact fin
  have no : run M x (t+1) = none := by
    change (run M x t).bind _ = _
    rw [fin]
    exact a.stop _
  rw [show s=t+1+(s-(t+1)) by omega,run_add,no] at g
  contradiction

theorem persist (path : reaches M x y) (fin : Ends M z x n) : Ends M z y n := by
  obtain ⟨_,f⟩ := fin
  obtain ⟨u,_,g⟩ := remaining a path f
  exact ⟨u,g⟩

theorem no_loop (loop : reaches M x x) : ¬Ends M z x n := by
  rintro ⟨u,run⟩
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    obtain ⟨v,h,g⟩ := remaining a loop run
    exact ih v h g

private theorem exact_unit (hq : 2 ≤ q) (fin : Ends M z (pair o 1 q) n) : n=q+1 := by
  obtain ⟨s,g⟩ := persist a (a.unit q hq) fin
  cases s with
  | zero =>
    have eq := Option.some.inj (show some (output z (q+1)) = _ from g)
    have u := congrArg (fun y : Config k => y.2 ((max (q+1) n : ℕ) : ℤ)) eq
    simp only [output,decide_eq_decide] at u
    omega
  | succ s =>
    have no : run M (output z (q+1)) 1 = none := a.stop _
    rw [Nat.add_comm s 1,run_add,no] at g
    contradiction

theorem not_below (hp : 1 ≤ p) (hq : 2 ≤ q)
    (fin : Ends M z (pair o p q) n) : p+q ≤ n := by
  obtain ⟨s,g⟩ := fin
  induction s using Nat.strong_induction_on generalizing p q with
  | ind s ih =>
    by_cases small : p=1
    · subst p
      have eq := exact_unit a hq (n:=n) ⟨s,g⟩
      omega
    obtain ⟨yes,no⟩ := a.rules p q (by omega) hq
    by_cases good : p.Prime ∧ q.Prime
    · obtain ⟨v,hv,w⟩ := remaining a (yes good) g
      have := ih v hv (p:=p+q) (q:=2) (by omega) le_rfl w
      omega
    obtain ⟨v,hv,w⟩ := remaining a (no good) g
    have := ih v hv (p:=p-1) (q:=q+1) (by omega) (by omega) w
    omega

/-- Stopping at exactly the starting sum excludes a prime pair
at every preceding split, including the current split. -/
theorem excludes (hi : 2 ≤ i) (hip : i ≤ p) (hq : 2 ≤ q)
    (fin : Ends M z (pair o p q) (p+q)) : ¬ (i.Prime ∧ (q+(p-i)).Prime) := by
  induction p,hip using Nat.le_induction generalizing q with
  | base =>
    intro h
    rw [Nat.sub_self,Nat.add_zero] at h
    have z' := persist a ((a.rules i q hi hq).1 h) fin
    have := not_below a (by omega : 1 ≤ i+q) le_rfl z'
    omega
  | succ p hp ih =>
    by_cases g : (p+1).Prime ∧ q.Prime
    · have z' := persist a ((a.rules (p+1) q (by omega) hq).1 g) fin
      have := not_below a (by omega : 1 ≤ p+1+q) le_rfl z'
      omega
    have v := persist a ((a.rules (p+1) q (by omega) hq).2 g) fin
    rw [show p+1+q=p+(q+1) by omega] at v
    rw [show q+(p+1-i)=q+1+(p-i) by omega]
    exact ih (by omega) v

/-- A consecutive block of composite second components forces the exact stop. -/
theorem forced (hp : 1 ≤ p) (hq : 2 ≤ q)
    (gap : ∀ j : ℕ, j < p → ¬ (q+j).Prime) : Ends M z (pair o p q) (p+q) := by
  induction p,hp using Nat.le_induction generalizing q with
  | base =>
    obtain ⟨s,_,g⟩ := a.unit q hq
    rw [Nat.add_comm]
    exact ⟨s,g⟩
  | succ p hp ih =>
    have step := (a.rules (p+1) q (by omega) hq).2
      (fun u => gap 0 (by omega) u.2)
    rw [show p+1+q=p+(q+1) by omega]
    refine before step (ih (by omega) ?_)
    intro j hj
    rw [Nat.add_assoc]
    exact gap _ (by omega)

/-- All ordinary steps down to a specified smaller first component. -/
theorem chain (hi : 1 ≤ i) (hip : i < p) (hq : 2 ≤ q)
    (gap : ∀ j : ℕ, j < p → ¬ (q+j).Prime) :
    reaches M (pair o p q) (pair o i (q+(p-i))) := by
  induction p,hip using Nat.le_induction generalizing q with
  | base =>
    rw [show i+1-i=1 by omega]
    exact (a.rules (i+1) q (by omega) hq).2 (fun u => gap 0 (by omega) u.2)
  | succ p hp ih =>
    have step := (a.rules (p+1) q (by omega) hq).2
      (fun u => gap 0 (by omega) u.2)
    rw [show q+(p+1-i)=q+1+(p-i) by omega]
    refine step.trans (ih (by omega) ?_)
    intro j hj
    rw [Nat.add_assoc]
    exact gap _ (by omega)

end SesameDown.Window
#print axioms SesameDown.Window.not_below
#print axioms SesameDown.Window.excludes
#print axioms SesameDown.Window.forced
