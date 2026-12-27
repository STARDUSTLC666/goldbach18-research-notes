import Shift41

/-! Boot traces in the exact infinite-tape semantics. A single
absent mark can rule out success before a justified transition.
The tape zipper keeps only a finite description of the two sides. -/
set_option autoImplicit false
namespace Goldbach18.Mirror41.Shift.Trace
variable {k : ℕ} {M : Machine k} {s t : Fin k} {a b d : Bool} {l r : Bits}
variable {x y : Config k}

theorem step_tail {n : ℕ} {z : Config k} (e : run M x (n+1) = some y)
    (f : step M x = some z) : run M z n = some y := by
  rw [Nat.add_comm,run_add] at e
  change (step M x).bind _ = _ at e
  rw [f] at e
  exact e

def box (s : Fin k) (l : Bits) (a : Bool) (r : Bits) : Config k :=
  view ⟨s,l,a,r⟩

def push (b : Bool) (l : Bits) : Bits :=
  if b = false ∧ l = [] then [] else b::l

theorem push_left (s : Fin k) (l : Bits) (a : Bool) (r : Bits) (b : Bool) :
    box s (push b l) a r = box s (b::l) a r := by
  unfold push
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    apply Prod.ext
    · rfl
    funext i
    cases i with
    | ofNat i => cases i <;> rfl
    | negSucc i => exact (allZero_cons allZero_nil i).symm
  · rfl

theorem push_right (s : Fin k) (l : Bits) (a : Bool) (r : Bits) (b : Bool) :
    box s l a (push b r) = box s l a (b::r) := by
  unfold push
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    apply Prod.ext
    · rfl
    funext i
    cases i with
    | ofNat i =>
      cases i with
      | zero => rfl
      | succ i => exact (allZero_cons allZero_nil i).symm
    | negSucc i => rfl
  · rfl

variable (core : Shift M)

def Goal := pair core.qO 2 2
def Lost (x : Config k) := ∀ n, run M x n ≠ some (Goal core)

theorem back (f : step M x = some y) (i : ℤ)
    (h : x.2 i ≠ (Goal core).2 i) (miss : Lost core y) : Lost core x := by
  intro n t
  cases n with
  | zero =>
    change some _ = some _ at t
    exact h (congrArg (fun u : Config k => u.2 i) (Option.some.inj t))
  | succ m => exact miss m (step_tail t f)

theorem left (g : act M s a = some (b,false,t)) (l r : Bits) (i : ℤ)
    (h : (box s l a r).2 i ≠ (Goal core).2 i)
    (miss : Lost core (box t l.tail (l[0]?.getD false) (push b r))) :
    Lost core (box s l a r) := by
  rw [push_right] at miss
  exact back core (iterate_sound (Go.stepL g l r)) i h miss

theorem right (g : act M s a = some (b,true,t)) (l r : Bits) (i : ℤ)
    (h : (box s l a r).2 i ≠ (Goal core).2 i)
    (miss : Lost core (box t (push b l) (r[0]?.getD false) r.tail)) :
    Lost core (box s l a r) := by
  rw [push_left] at miss
  exact back core (iterate_sound (Go.stepR g l r)) i h miss

theorem stuck (h : act M s false = none) (l r : Bits) :
    Lost core (box s l false r) := by
  intro n e
  cases n with
  | zero =>
    change some _ = some _ at e
    have z := congrArg (fun x : Config k => x.2 0) (Option.some.inj e)
    change false = true at z
    contradiction
  | succ n =>
    rw [Nat.add_comm,run_add] at e
    have halt : step M (box s l false r) = none := by
      change (act M s false).map _ = none
      rw [h]; rfl
    change (step M (box s l false r)).bind _ = _ at e
    rw [halt] at e
    contradiction

theorem ray (u : act M s false = some (b,d,s)) (q : Bits) :
    Lost core (if d then box s q false [] else box s [] false q) := by
  intro n
  induction n generalizing q with
  | zero =>
    intro f
    change some _ = some _ at f
    have e := congrArg (fun x : Config k => x.2 0) (Option.some.inj f)
    cases d <;> change false = true at e <;> contradiction
  | succ n ih =>
    cases d with
    | true =>
      have t := Go.stepR u q []
      intro f
      have v := step_tail (M:=M) (n:=n) (x:=box s q false []) (y:=Goal core) f (iterate_sound t)
      exact ih (b::q) v
    | false =>
      have t := Go.stepL u [] q
      intro f
      have v := step_tail (M:=M) (n:=n) (x:=box s [] false q) (y:=Goal core) f (iterate_sound t)
      exact ih (b::q) v

theorem blank_eq (s : Fin k) : box s [] false [] = (s,fun _ => false) := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc i => exact allZero_nil i
  | ofNat i => cases i <;> rfl

end Goldbach18.Mirror41.Shift.Trace
#print axioms Goldbach18.Mirror41.Shift.Trace.left
#print axioms Goldbach18.Mirror41.Shift.Trace.ray
