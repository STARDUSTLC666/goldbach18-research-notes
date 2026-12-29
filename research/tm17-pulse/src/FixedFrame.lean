import Tape68
/-!
A same-length finite-tape path never crosses either outside boundary.
It can be run with arbitrary constant exterior symbols on each side.
Adapted from Tape68.moveTape_view and iterate_sound.
-/
set_option autoImplicit false
namespace TM17.Window
variable {k : ℕ}

def width (x : Tape k) := x.left.length+x.right.length

theorem expands (x : Tape k) (m : Move k) : width x ≤ width (moveTape x m) := by
  rcases m with ⟨w,d,q⟩
  cases d <;> simp [moveTape,width] <;> omega

theorem monotone {M : Machine k} {n : ℕ} {x y : Tape k} (h : Go M n x y) :
    width x ≤ width y := by
  induction n generalizing y with
  | zero =>
    change some x = some y at h
    cases h
    exact le_rfl
  | succ n ih =>
    change (iterate M x n).bind (finiteStep M) = some y at h
    cases hx : iterate M x n with
    | none => rw [hx] at h; contradiction
    | some u =>
      rw [hx] at h
      change finiteStep M u = some y at h
      obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (ih hx).trans (expands u m)

variable (a b : Bool)
def outside (x : Tape k) : Config k :=
  (x.s, fun i => match i with
  | .ofNat 0 => x.here
  | .ofNat (j + 1) => x.right[j]?.getD b
  | .negSucc j => x.left[j]?.getD a)

theorem moveOutside (x : Tape k) (m : Move k) (eqw : width x = width (moveTape x m)) :
    outside a b (moveTape x m) =
    (m.2.2, fun i : ℤ =>
      let j := i + (if m.2.1 then (1 : ℤ) else -1)
      if j = 0 then m.1 else (outside a b x).2 j) := by
  obtain ⟨bit, dir, s⟩ := m
  cases dir <;> apply Prod.ext
  · rfl
  · funext i
    cases i with
    | ofNat j =>
      cases j with
      | zero =>
        cases h : x.left with
        | nil => simp [width,moveTape,h] at eqw
        | cons z zs => simp [moveTape,outside,h];rfl
      | succ j =>
        have eq : (Int.ofNat (j + 1)) + (-1) = Int.ofNat j := by
          change ((j + 1 : ℕ) : ℤ) + (-1) = (j : ℤ); omega
        change (bit :: x.right)[j]?.getD b =
          (if Int.ofNat (j + 1) + (-1) = 0 then bit else (outside a b x).2 (Int.ofNat (j + 1) + (-1)))
        rw [eq]
        cases j with
        | zero => rfl
        | succ j =>
          have ne : Int.ofNat (j + 1) ≠ 0 := by
            change ((j + 1 : ℕ) : ℤ) ≠ 0; omega
          rw [ite_eq_right ne, List.getElem?_cons_succ]; rfl
    | negSucc j =>
      have eq : Int.negSucc j + (-1) = Int.negSucc (j + 1) := by omega
      simp [outside, moveTape, eq, List.getElem?_tail]
  · rfl
  · funext i
    cases i with
    | ofNat j =>
      change _ = (if Int.ofNat (j + 1) = 0 then bit else (outside a b x).2 (Int.ofNat (j + 1)))
      have ne : Int.ofNat (j + 1) ≠ 0 := by
        change ((j + 1 : ℕ) : ℤ) ≠ 0; omega
      rw [ite_eq_right ne]
      cases j with
      | zero =>
        cases h : x.right with
        | nil => simp [width,moveTape,h] at eqw
        | cons z zs => simp [moveTape,outside,h]
      | succ j =>
        change x.right.tail[j]?.getD b = x.right[j + 1]?.getD b
        rw [List.getElem?_tail]
    | negSucc j =>
      cases j with
      | zero => rfl
      | succ j =>
        have eq : Int.negSucc (j + 1) + 1 = Int.negSucc j := by omega
        simp [outside, moveTape, eq]

theorem transport {M : Machine k} {x y : Tape k} {n : ℕ}
    (h : Go M n x y) (eqw : width x=width y) : run M (outside a b x) n = some (outside a b y) := by
  induction n generalizing y with
  | zero =>
    change some x = some y at h
    cases h; rfl
  | succ n ih =>
    change (iterate M x n).bind (finiteStep M) = some y at h
    change (run M (outside a b x) n).bind (step M) = some (outside a b y)
    cases hx : iterate M x n with
    | none => rw [hx] at h; contradiction
    | some x' =>
      rw [hx] at h
      change finiteStep M x' = some y at h
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      have bound := monotone (show Go M n x x' from hx)
      have more := expands x' m
      rw [ih hx (by omega)]
      change step M (outside a b x') = some (outside a b (moveTape x' m))
      unfold step
      apply Option.map_eq_some_iff.mpr
      exact ⟨m, hm, (moveOutside a b x' m (by omega)).symm⟩



end TM17.Window
#print axioms TM17.Window.transport
