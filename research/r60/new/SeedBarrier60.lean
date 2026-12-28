import SeedEscape60
/-! Positive segments whose left prefix repeats must drift right.
The suffix beginning at the first unread boundary is unrestricted. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Seed60
open Twin33 Seed54 Cross49 Rise56 Seed59 Unit50
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}


variable {w : Config k} {r b c : ℤ}

inductive Under (M : Machine k) : Config k → ℤ → ℕ → Config k → ℤ → Prop
  | done (x : Config k) (r : ℤ) : Under M x r 0 x r
  | before {x y : Config k} {r b : ℤ} {v d : Bool} {s : Fin k} {t : ℕ}
      (pos : 0 < r) (edge : Twin33.read M x=some (v,d,s))
      (next : Under M (move x v (dir d) s) (r-dir d) t y b) :
      Under M x r (t+1) y b

lemma Under.trans (g : Under M x r n y b) (h : Under M y b t w c) :
    Under M x r (n+t) w c := by
  induction g with
  | done => rw [zero_add];exact h
  | before pos e _ ih =>
    rw [Nat.succ_add]
    exact .before pos e (ih h)

lemma Under.enlarge (g : Under M x r n y b) (d : ℤ) (pos : 0 ≤ d) :
    Under M x (r+d) n y (b+d) := by
  induction g with
  | done => exact .done _ _
  | before h e _ ih =>
    refine .before (by omega) e ?_
    rw [show ∀ i j : ℤ, i+d-j=i-j+d by intros;omega]
    exact ih

lemma Under.delay (g : Under M x r n y b) (u : Visit M x r t w) :
    ∃ m, t=n+m ∧ Visit M y b m w := by
  induction g generalizing t with
  | done => exact ⟨_,(zero_add _).symm,u⟩
  | before pos e _ ih =>
    cases u with
    | atCell => omega
    | before _ e' v =>
      cases e.symm.trans e'
      obtain ⟨m,f,k⟩ := ih v
      exact ⟨m,by omega,k⟩

lemma parallel (u : Visit M x r n w) (h : Agree x y r) :
    ∃ z, Visit M y r n z := by
  induction u generalizing y with
  | atCell => exact ⟨_,.atCell _⟩
  | @before x w r v d s n pos e g ih =>
    obtain ⟨z,f⟩ := ih (h.after v d s)
    exact ⟨_,.before pos ((h.read pos).symm.trans e) f⟩

theorem Under.strict (mob : Mobile M x) (g : Under M x r n y b)
    (pos : 0 < n) (match' : Agree x y r) : b < r := by
  by_contra! le
  have hr : 0 < r := by cases g <;> omega
  obtain ⟨_,_,visit⟩ := mob r hr.le
  obtain ⟨_,e⟩ := parallel visit match'
  obtain ⟨_,time,later⟩ := g.delay visit
  have := e.delay later le
  omega

theorem blocked (v : Valid M o z) {start : Config k} (s : Source o start)
    (h : run M start t=some x) (g : Under M x r n y b)
    (pos : 0 < n) (match' : Agree x y r) (left : r ≤ b) : False :=
  (not_lt.mpr left) (g.strict (escape v s h) pos match')

end Goldbach18.Seed60
#print axioms Goldbach18.Seed60.Under.strict
#print axioms Goldbach18.Seed60.blocked
