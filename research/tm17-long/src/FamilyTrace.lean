import FamilyCore
/-! Short ordinary runs interleaved with certified trial-division calls. -/
set_option autoImplicit false
namespace TM17.Long.Family
open Split (trial testTime mark)
open Checked (start lastCell startView haltLowerBound haltUnique)

structure Clock where
  n : ℕ
  time : ℕ
  flag : ℕ
  lower : 2≤n
  exactTime : testTime n=time
  exactFlag : mark n=flag

structure Call where
  wait : ℕ
  clock : Clock
  l : Bits
  r : Bits

namespace Call
def before (a : Call) := trial (a.clock.n-2) 0 a.l a.r
def after (a : Call) := gate a.clock.n a.clock.flag a.l a.r
def cost (a : Call) := a.wait+a.clock.time

theorem correct (c : Controller) (a : Call) (x : Tape 17)
    (h : iterate (fill c) x a.wait=some a.before) :
    Go (fill c) a.cost x a.after := by
  have g := (check c a.clock.lower a.l a.r).2
  rw [a.clock.exactTime,a.clock.exactFlag] at g
  exact Go.plus h g
end Call

def verify (c : Controller) (y : Tape 17) (tail : ℕ) : Tape 17 → List Call → Bool
  | x,[] => decide (iterate (fill c) x tail=some y)
  | x,a::rest => decide (iterate (fill c) x a.wait=some a.before) &&
      verify c y tail a.after rest

def cost (tail : ℕ) : List Call → ℕ
  | [] => tail
  | a::rest => a.cost+cost tail rest

theorem sound {c : Controller} {x y : Tape 17} {tail : ℕ} {w : List Call}
    (h : verify c y tail x w=true) : Go (fill c) (cost tail w) x y := by
  induction w generalizing x with
  | nil => rw [verify,decide_eq_true_eq] at h; exact h
  | cons a w ih =>
    rw [verify,Bool.and_eq_true] at h
    exact (a.correct c x (of_decide_eq_true h.1)).plus (ih h.2)

def certified (c : Controller) (t tail : ℕ) (w : List Call) : Bool :=
  verify c lastCell tail start w && decide (cost tail w = t)

def Reject (M : Machine 17) (t : ℕ) : Prop :=
  (∀ u, Rows.HaltAt M (blank 0) u ↔ u=t) ∧ ¬Rows.BlankSpec M 0

theorem reject {c : Controller} {t tail : ℕ} {w : List Call}
    (h : certified c t tail w=true) (early : t<18666048) :
    Reject (fill c) t := by
  rw [certified,Bool.and_eq_true,decide_eq_true_eq] at h
  have a := iterate_sound (sound h.1)
  rw [startView,h.2] at a
  have halt : Rows.HaltAt (fill c) (blank 0) t := ⟨_,a,rfl⟩
  exact ⟨fun _ => ⟨fun b => haltUnique b halt,fun e => e.symm ▸ halt⟩,
    fun spec => (Nat.not_lt_of_ge (haltLowerBound spec halt)) early⟩

end TM17.Long.Family
#print axioms TM17.Long.Family.sound
#print axioms TM17.Long.Family.reject
