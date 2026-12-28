import Force56
/-! A finite control can spend unbounded time on one input cell and
can call all eighteen states, so long as it restores the tape at
successive cuts. The same intermediate configurations need not occur
in successive calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Goldbach18.Port56
variable {k : ℕ} {f : Plug}

structure Reader (f : Plug) (k : ℕ) where
  code : Fin k → Fin 18
  first : Fin k
  next : Fin k → Fin k
  take : Fin k → Bool
  firstAt : code first = 6
  read : ∀ i l r, Run (board f) (R (code i) l (true::r))
    (R (code (next i)) (true::l) r)
  finish : ∀ i a l r, Run (board f) (R (code i) (one (a+3) (false::l)) (false::r))
    (if take i then good a l r else bad a l r)

/-- An ordinary single-pass transition table is a special case. -/
def direct (f : Plug) (code : Fin k → Fin 18) (first : Fin k)
    (next : Fin k → Fin k) (take : Fin k → Bool) (atSix : code first=6)
    (on : ∀ i, act (board f) (code i) true = some (true,true,code (next i)))
    (off : ∀ i, act (board f) (code i) false =
      if take i then some (false,true,14) else some (false,false,2)) :
    Reader f k where
  code := code
  first := first
  next := next
  take := take
  firstAt := atSix
  read i l r := Run.ofGo (Go.stepR (on i) l r)
  finish i a l r := by
    have h := off i
    cases c : take i <;> rw [c] at h
    · have x := Go.stepL (show act (board f) (code i) false=some (false,false,2) from h)
        (one (a+3) (false::l)) r
      have y := Go.sweepL (show act (board f) 2 true=some (true,false,2) from rfl)
        (a+3) (false::l) (false::r)
      have z := Go.stepL (show act (board f) 2 false=some (false,false,15) from rfl)
        l (one (a+3) (false::r))
      exact Run.ofGo ((x.plus y).plus z)
    exact Run.ofGo (Go.stepR
      (show act (board f) (code i) false=some (false,true,14) from h)
      (one (a+3) (false::l)) r)

namespace Reader
variable (d : Reader f k)
def slot : ℕ → Fin k
  | 0 => d.first
  | a+1 => d.next (slot a)

def language (p : ℕ) := d.take (d.slot (p-2))=true

theorem travel (n i : ℕ) (l r : Bits) :
    Run (board f) (R (d.code (d.slot i)) l (one n r))
      (R (d.code (d.slot (i+n))) (one n l) r) := by
  induction n generalizing i l with
  | zero => exact Run.refl _
  | succ n ih =>
    have x := d.read (d.slot i) l (one n r)
    have y := x.trans (ih (i+1) (true::l))
    unfold one at y
    rw [rep_push,show i+1+n=i+(n+1) by omega] at y
    exact y

theorem resolve (a : ℕ) (l r : Bits) :
    Run (board f) (start a l r)
      (if d.take (d.slot a) then good a l r else bad a l r) := by
  have x := d.travel a 0 (one 3 (false::l)) (false::r)
  unfold one at x
  rw [slot,d.firstAt,Nat.zero_add,rep_add] at x
  exact x.trans (d.finish (d.slot a) a l r)

theorem test : Test f d.language where
  yes a l r h := by
    change d.take (d.slot a)=true at h
    have x := d.resolve a l r
    rwa [ite_eq_left h] at x
  no a l r h := by
    change ¬d.take (d.slot a)=true at h
    have x := d.resolve a l r
    rwa [ite_eq_right h] at x

theorem congr (i j : ℕ) (h : d.slot i=d.slot j) (t : ℕ) :
    d.slot (i+t) = d.slot (j+t) := by
  induction t with
  | zero => exact h
  | succ n ih => exact congrArg d.next ih

theorem distinguish (m : ℕ) (real : ∀ q, 2≤q → q ≤ m → RightAtTwo f q)
    (i j : ℕ) (h : d.slot i=d.slot j) (t : ℕ)
    (u : i+t+2 ≤ m) (v : j+t+2 ≤ m) :
    (i+t+2).Prime ↔ (j+t+2).Prime := by
  have a := (d.test.exact (q:=i+t+2) (by omega)).mp (real _ (by omega) u)
  have b := (d.test.exact (q:=j+t+2) (by omega)).mp (real _ (by omega) v)
  rw [←a,←b]
  simp only [language,Nat.add_sub_cancel,d.congr i j h t]

end Reader
end Goldbach18.Port56
#print axioms Goldbach18.Port56.Reader.test
#print axioms Goldbach18.Port56.Reader.distinguish
