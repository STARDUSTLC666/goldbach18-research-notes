import UniformTail
/-! Timing obstruction for paths between configurations with a variable
unary right tail. A and B locate the last 1 of the unextended tapes. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace SesameDown.Window
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q r s t : ℕ}

structure Tail (x : ℕ → Config k) (a : ℤ) : Prop where
  state : ∀ d, (x d).1 = (x 0).1
  last : (x 0).2 a = true
  same : ∀ d i, i≤a → (x d).2 i = (x 0).2 i
  more : ∀ d i, a < i → ((x d).2 i = true ↔ i ≤ a+d)

theorem pair_tail (o : Fin k) (p q : ℕ) :
    Tail (fun d => pair o p (q+d)) ((p:ℤ)+q+2) := by
  refine ⟨fun _ => rfl,?_,?_,?_⟩
  · simp only [pair,decide_eq_true_eq];omega
  · intro d i hi
    simp only [pair,decide_eq_decide]
    omega
  intro d i hi
  simp only [pair,decide_eq_true_eq]
  omega

variable {x y : ℕ → Config k} {A B b h : ℤ}

private theorem transplant (u : Tail x A) (v : Tail y B)
    (w : Span M (x 0) t (y 0) b h) (le : b≤A) (align : B+h=A) :
    ∀ d, run M (x d) t = some (y d) := by
  intro d
  rw [w.copy _ (u.state d) (fun i hi => u.same d i (by omega))]
  apply congrArg some
  apply Prod.ext
  · exact (v.state d).symm
  funext i
  change (if i+h ≤ b then (y 0).2 i else (x d).2 (i+h)) = (y d).2 i
  by_cases l : i+h ≤ b
  · rw [ite_eq_left l,v.same d i (by omega)]
  rw [ite_eq_right l]
  by_cases g : i ≤ B
  · rw [u.same d _ (by omega),v.same d i g,w.untouched i (by omega)]
  apply Bool.eq_iff_iff.mpr
  rw [u.more d _ (by omega),v.more d _ (by omega)]
  omega

/-- A path which cannot replay unchanged on all common tail extensions.
At the smallest allowed time the absolute final head is one of two
positions and a negative final position must still bear its initial bit. -/
theorem distance (u : Tail x A) (v : Tail y B)
    (path : run M (x 0) t = some (y 0))
    (fail : ¬∀ d, run M (x d) t = some (y d)) :
    A+B+1 ≤ (t:ℤ) ∧
    ((t:ℤ)=A+B+1 → ∃ h : ℤ, (h=A-B-1 ∨ h=A-B+1) ∧
      (h<0 → (y 0).2 0 = (x 0).2 h) ∧
      (h=0 → 0<t → ∃ j, act M (x 0).1 ((x 0).2 0) = some ((y 0).2 0,true,j))) := by
  obtain ⟨b,h,w⟩ := window path
  have c := w.cost
  have l : b≤A → B+h ≠ A := fun e f => fail (transplant u v w e f)
  have r : B+h ≤ max b A := by
    by_contra! bad
    have e := v.last
    rw [w.untouched B (by omega),u.more 0 _ (by omega)] at e
    omega
  have s : A ≤ max b (B+h) := by
    by_contra! bad
    have e := w.untouched (A-h) (by omega)
    rw [sub_add_cancel,u.last,v.more 0 _ (by omega)] at e
    omega
  have right : A≤b := by by_contra! e;exact l (by omega) (by omega)
  have rest : b=A → B+h<A := by intro e;have := l (by omega);omega
  refine ⟨by omega,?_⟩
  intro eq
  exact ⟨h,by omega,w.tight (by omega)⟩

variable (a : Laws M o z)
include a

theorem pair_bound (hp : 1 ≤ p) (hq : 2 ≤ q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (pos : 0<t) (path : run M (pair o p q) t = some (pair o r s))
    (bad : ¬Clear p q r s) :
    p+q+(r+s)+5 ≤ t ∧ (p+q+2 ≤ r+s → p+q+(r+s)+6 ≤ t) := by
  have fail : ¬∀ d : ℕ, run M (pair o p (q+d)) t = some (pair o r (s+d)) := by
    intro h
    exact bad (stable_clear a hp hq hr hs ⟨0,fun d _ => ⟨t,pos,h d⟩⟩)
  obtain ⟨lo,eq⟩ := distance (pair_tail o p q) (pair_tail o r s) path fail
  refine ⟨by omega,?_⟩
  intro big
  by_contra! small
  obtain ⟨h,hd,hh,_⟩ := eq (by omega)
  have e := hh (by omega)
  simp only [pair,decide_eq_decide] at e
  omega

/-- A short transition can only move down through composite first components.
The endpoint need not be the prescribed successor, or a first visit. -/
theorem shortcut (hp : 1 ≤ p) (hq : 2 ≤ q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (pos : 0<t) (path : run M (pair o p q) t = some (pair o r s))
    (fast : t < p+q+(r+s)+5) : Clear p q r s := by
  by_contra bad
  have := (pair_bound a hp hq hr hs pos path bad).1
  omega

theorem shift_bound (hp : p.Prime) (hq : 2 ≤ q) (pos : 0<t)
    (path : run M (pair o p q) t = some (pair o (p-1) (q+1))) :
    2*(p+q)+5 ≤ t := by
  have := hp.two_le
  have bad : ¬Clear p q (p-1) (q+1) := fun h => h.2.2 _ (by omega) le_rfl hp
  have := (pair_bound a (by omega) hq (by omega) (by omega) pos path bad).1
  omega

theorem merge_bound (hp : 1 ≤ p) (hq : 2 ≤ q) (pos : 0<t)
    (path : run M (pair o p q) t = some (pair o (p+q) 2)) :
    2*(p+q)+8 ≤ t := by
  have bad : ¬Clear p q (p+q) 2 := by unfold Clear;omega
  have := (pair_bound a hp hq (by omega) le_rfl pos path bad).2 le_rfl
  omega

end SesameDown.Window
#print axioms SesameDown.Window.distance
#print axioms SesameDown.Window.shortcut
#print axioms SesameDown.Window.shift_bound
#print axioms SesameDown.Window.merge_bound
