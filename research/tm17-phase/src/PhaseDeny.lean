import PhaseRows
import Mathlib.Data.Nat.Find
/-! Verified negative reachability on exact finite zippers. Width growth,
a wrong halt or repetition can close a branch. Fuel exhaustion cannot. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Phase
variable {k : ℕ} {M : Machine k} {x y z : Tape k} {n : ℕ}

def span (x : Tape k) := x.left.length + x.right.length

theorem nondec (x : Tape k) (a : Move k) : span x ≤ span (moveTape x a) := by
  unfold moveTape
  split <;> simp only [span, List.length_cons, List.length_tail] <;> omega

theorem dropStep (g : Go M (n+1) x z) :
    ∃ y, finiteStep M x = some y ∧ Go M n y z := by
  have e (t : ℕ) : iterate M x (t+1) = (finiteStep M x).bind (fun w => iterate M w t) := by
    induction t with
    | zero =>
      change finiteStep M x = (finiteStep M x).bind (fun w => some w)
      cases finiteStep M x <;> rfl
    | succ t ih =>
      change (iterate M x (t+1)).bind (finiteStep M) =
        (finiteStep M x).bind (fun w => (iterate M w t).bind (finiteStep M))
      rw [ih]
      cases finiteStep M x <;> rfl
  unfold Go at g
  rw [e] at g
  cases h : finiteStep M x <;> rw [h] at g
  · contradiction
  exact ⟨_,rfl,g⟩

theorem fit (g : Go M n x z) : span x ≤ span z := by
  induction n generalizing x with
  | zero =>
    obtain rfl : x = z := Option.some.inj g
    exact le_rfl
  | succ n ih =>
    obtain ⟨y,h,b⟩ := dropStep g
    unfold finiteStep at h
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (nondec x a).trans (ih b)

def deny (m : Machine k) (goal : Tape k) : ℕ → Tape k → Tape k → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel+1, x, anchor, rem, period =>
    if x = goal then false
    else if span goal < span x then true
    else match finiteStep m x with
      | none => true
      | some y =>
        if y = anchor then true
        else if rem = 0 then deny m goal fuel y y period (period+period)
        else deny m goal fuel y anchor (rem-1) period

theorem denySound {a : Tape k} {fuel rem period : ℕ}
    (g : Go M n x z) (hx : ∀ i, Go M i x z → n≤i) (ha : ∀ i, Go M i a z → n≤i) :
    deny M z fuel x a rem period = false := by
  induction fuel generalizing x a n rem period with
  | zero => rfl
  | succ fuel ih =>
    rw [deny]
    cases n with
    | zero =>
      obtain rfl : x=z := Option.some.inj g
      exact ite_eq_left rfl
    | succ n =>
      have d : x ≠ z := by
        rintro rfl
        have := hx 0 (Go.refl _ _)
        omega
      rw [ite_eq_right d,ite_eq_right (not_lt.mpr (fit g))]
      obtain ⟨y,h,b⟩ := dropStep g
      have neq : y ≠ a := by
        rintro rfl
        have := ha n b
        omega
      have hy : ∀ i, Go M i y z → n≤i := by
        intro i u
        have := hx _ ((show Go M 1 x y from h).plus u)
        omega
      rw [h]
      simp only [ite_eq_right neq]
      split
      · exact ih b hy hy
      · exact ih b hy (fun i h' => Nat.le_of_succ_le (ha i h'))

theorem noPath {fuel rem period : ℕ} (h : deny M z fuel x x rem period = true) :
    ¬Run M x z := by
  intro p
  classical
  let e : ∃ n, Go M n x z := p
  let g := Nat.find_spec e
  let f : ∀ i, Go M i x z → Nat.find e ≤ i := fun _ v => Nat.find_min' e v
  rw [denySound g f f] at h
  contradiction

end TM17.Phase
#print axioms TM17.Phase.noPath
