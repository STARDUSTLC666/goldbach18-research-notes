import Roles41
/-! The exit to the fresh zero at u must be live.
The purported identification of C with B would loop on unit input. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Goldbach18.Mirror41
variable {k : ℕ} {M : Machine k} {start stop : Fin k}

theorem past_halt {a b : Config k} {t r : ℕ} (h : run M a t = some b)
    (z : step M b = none) (lt : t < r) : run M a r = none := by
  obtain ⟨m,rfl⟩ : ∃ m, r=t+1+m := ⟨r-(t+1),by omega⟩
  rw [run_add]
  change ((run M a t).bind (step M)).bind _ = _
  rw [h]
  change (step M b).bind _ = _
  rw [z]
  rfl

theorem same_halt {a b c : Config k}
    (h : reaches M a b) (g : reaches M a c)
    (x : step M b = none) (y : step M c = none) : b = c := by
  obtain ⟨t,_,h⟩ := h
  obtain ⟨u,_,g⟩ := g
  rcases lt_trichotomy t u with lt | eq | gt
  · rw [past_halt h x lt] at g
    contradiction
  · subst u
    exact Option.some.inj (h.symm.trans g)
  · rw [past_halt g y gt] at h
    contradiction

namespace Shift
variable (s : Shift M)

def exitTape (n : ℕ) :=
  R s.u (false::false::one (n+1) (false::one (n+1) [false,false])) []

theorem arrive (n : ℕ) (h : (n+2).Prime) :
    reaches M (pair s.qO (n+2) (n+2)) (view (s.exitTape (n+2))) := by
  have f := Go.stepR s.o0
    (false::one (n+2+1) (false::one (n+2+1) [false,false])) []
  have g := ((s.hit n n [] [] ⟨h,h⟩).trans_run (Run.ofGo f)).reaches
  rw [view_pairTape (allZero_cons allZero_nil) allZero_nil] at g
  exact g

theorem live_u (rules : pairRules M s.qO) : act M s.u false ≠ none := by
  intro z
  have term (n : ℕ) : step M (view (s.exitTape n)) = none := by
    change (act M s.u false).map _ = none
    rw [z]
    rfl
  have a : reaches M (pair s.qO 2 2) (pair s.qO 4 2) :=
    (rules 2 2 le_rfl le_rfl).1 (by decide)
  have b : reaches M (pair s.qO 4 2) (pair s.qO 3 3) :=
    (rules 4 2 (by decide) le_rfl).2 (by decide)
  have clash := same_halt (s.arrive 0 (by decide))
    ((a.trans b).trans (s.arrive 1 (by decide))) (term 2) (term 3)
  have e := congrArg (fun c : Config k => c.2 (-6)) clash
  have no : false = true := e
  contradiction

theorem trapped (h : s.qC = s.qB) (q : ℕ) :
    run M (output s.qB (q+1)) 2 = some (output s.qB (q+1)) := by
  let middle : Config k := (s.qM,
    fun i => if i + (-1) = 0 then false else (output s.qB (q+1)).2 (i + (-1)))
  have x : step M (output s.qB (q+1)) = some middle := by
    change (act M s.qB false).map _ = _
    rw [s.cB0]
    rfl
  have y : step M middle = some (output s.qB (q+1)) := by
    change (act M s.qM true).map _ = _
    rw [s.cM1, h]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and,
      middle, output, ↓reduceIte]
    funext i
    split_ifs <;> simp <;> omega
  change (step M (output s.qB (q+1))).bind (step M) = _
  rw [x]
  exact y

theorem notB (spec : Spec M start s.qO stop) : s.qC ≠ s.qB := by
  intro h
  have long (n : ℕ) : run M (pair s.qO 1 2) (2+2*n) = some (output s.qB 3) := by
    induction n with
    | zero =>
      rw [← h]
      exact two_step (m := s.qM) s.cO1 s.cM1 2
    | succ n ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, run_add, ih]
      exact s.trapped h 2
  obtain ⟨t,_,e⟩ := spec.boundary 2 le_rfl
  have no := past_halt e (spec.halt _) (show t < 2+2*t by omega)
  rw [long t] at no
  contradiction

end Shift
end Goldbach18.Mirror41
#print axioms Goldbach18.Mirror41.Shift.live_u
#print axioms Goldbach18.Mirror41.Shift.notB
