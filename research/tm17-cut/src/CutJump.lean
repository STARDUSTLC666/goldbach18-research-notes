import CutPair
import Mathlib.Data.Nat.Factorial.Basic
/-! No choice of one prime representation per consecutive even row
can have uniformly bounded upward jumps of a fixed coordinate.
There is no assumption that the choice is greedy or even computable. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Cut.Jump

def Valid (n q : ℕ) := q.Prime ∧ (n-q).Prime

theorem Valid.le {n q : ℕ} (h : Valid n q) : q≤n := by
  have := h.2.two_le
  omega

def wall (a w : ℕ) := (a+w+2).factorial+2

theorem beyond (a w : ℕ) : a < wall a w := by
  have := Nat.self_le_factorial (a+w+2)
  unfold wall
  omega

theorem gap {a w x : ℕ} (lo : wall a w ≤ x) (hi : x ≤ wall a w+w) : ¬x.Prime := by
  intro p
  let b := a+w+2
  let d := x-b.factorial
  have scale := Nat.self_le_factorial b
  have e : wall a w=b.factorial+2 := rfl
  have small : 2≤d ∧ d≤b := by unfold d; unfold b at *;omega
  have eq : x=b.factorial+d := by unfold d;omega
  have div : d∣x := by
    rw [eq]
    exact Nat.dvd_add (Nat.dvd_factorial (by omega) small.2) dvd_rfl
  have := p.eq_one_or_self_of_dvd _ div
  omega

/-- A finite run of rows. Only positions up to the given index matter. -/
def Rows (n last : ℕ) (q : ℕ → ℕ) := ∀ i≤last, Valid (n+2*i) (q i)
def Bounded (c last : ℕ) (q : ℕ → ℕ) := ∀ i<last, q (i+1) ≤ q i+c

variable {n last a c : ℕ} {q : ℕ → ℕ}

theorem trapped (v : Rows n last q) (r : Bounded c last q) (start : q 0 < a)
    (barrier : ∀ b, a≤b → b<a+c → ¬b.Prime) :
    ∀ i≤last, q i < a := by
  intro i
  induction i with
  | zero => exact fun _ => start
  | succ i ih =>
    intro le
    have u := ih (by omega)
    have t := r i (by omega)
    by_contra! h
    exact barrier (q (i+1)) h (by omega) (v (i+1) le).1

/-- Explicit finite witness, often much larger than the first obstruction. -/
def horizon (n c : ℕ) :=
  let w := wall n c
  (wall n (w+1) + w + 1 - n)/2

theorem impossible (v : Rows n (horizon n c) q) (r : Bounded c (horizon n c) q) : False := by
  let w := wall n c
  let m := wall n (w+1)
  let i := horizon n c
  have low : n<w := beyond _ _
  have hi : n<m := beyond _ _
  have h0 := (v 0 (Nat.zero_le _)).le
  have small : q i < w := trapped v r (by omega)
    (fun b lo up => gap (a:=n) (w:=c) lo (by omega)) i le_rfl
  have eq : i=(m+w+1-n)/2 := rfl
  exact gap (a:=n) (w:=w+1) (x:=n+2*i-q i) (by change m≤_;omega)
    (by change _≤m+(w+1);omega) (v i le_rfl).2

theorem forcedJump (v : Rows n (horizon n c) q) :
    ∃ i<horizon n c, q i+c < q (i+1) := by
  by_contra! bad
  exact impossible v bad

theorem unbounded (h : ∀ i, Valid (n+2*i) (q i)) (c t : ℕ) :
    ∃ i≥t, q i+c < q (i+1) := by
  have s : Rows (n+2*t) (horizon (n+2*t) c) (fun i => q (t+i)) := by
    intro i _
    rw [show n+2*t+2*i=n+2*(t+i) by omega]
    exact h _
  obtain ⟨i,_,lt⟩ := forcedJump s
  exact ⟨t+i,by omega,by simpa only [←Nat.add_assoc] using lt⟩

theorem both {p : ℕ → ℕ} (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    (sum : ∀ i, p i + q i = n+2*i) (c t : ℕ) :
    (∃ i≥t, q i+c+2 < q (i+1) ∧ p (i+1)+c < p i) ∧
    (∃ i≥t, p i+c+2 < p (i+1) ∧ q (i+1)+c < q i) := by
  have vp (i) : Valid (n+2*i) (p i) := by
    rw [←sum i]
    exact ⟨hp i,by simpa using hq i⟩
  have vq (i) : Valid (n+2*i) (q i) := by
    rw [←sum i]
    exact ⟨hq i,by simpa using hp i⟩
  obtain ⟨i,u,x⟩ := unbounded vq (c+2) t
  obtain ⟨j,v,y⟩ := unbounded vp (c+2) t
  have := sum i
  have := sum (i+1)
  have := sum j
  have := sum (j+1)
  exact ⟨⟨i,u,by omega,by omega⟩,⟨j,v,by omega,by omega⟩⟩

end TM17.Cut.Jump
#print axioms TM17.Cut.Jump.gap
#print axioms TM17.Cut.Jump.forcedJump
#print axioms TM17.Cut.Jump.both
