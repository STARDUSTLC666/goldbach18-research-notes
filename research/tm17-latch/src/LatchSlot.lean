import LatchSpec
/-! Two completions of O0. The second one performs the whole
backward sweep in O and corrects the turn in two extra steps. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace TM17.Latch
variable {t p q : ℕ} {x y : Tape 17}

def old : Free := some (true,false,9)
def alt : Free := some (true,false,14)
def Repair (f : Free) := f=old ∨ f=alt

theorem inheritGo (f : Free) (h : Go machine t x y) : Go (fill f) t x y := by
  induction t generalizing y with
  | zero => exact h
  | succ t ih =>
    change (iterate machine x t).bind (finiteStep machine)=some y at h
    cases e : iterate machine x t with
    | none => rw [e] at h;contradiction
    | some z =>
      rw [e,Option.bind_some] at h
      change (iterate (fill f) x t).bind (finiteStep (fill f))=some y
      rw [show iterate (fill f) x t=some z from ih e,Option.bind_some]
      unfold finiteStep fill
      unfold finiteStep at h
      by_cases a : z.s=14
      · rw [ite_eq_left a]
        rw [a] at h
        cases b : z.here
        · rw [b] at h; contradiction
        rwa [b] at h
      rw [ite_eq_right a]
      exact h

theorem ordinary (p q : ℕ) (l r : Bits) :
    Go (fill old) (p+1) (output p q l r) (home p q l r) := by
  let y := false::one (q+1) (false::false::r)
  have u : Go (fill old) 1 (output p q l r)
      (L 9 (zero p (true::true::l)) (true::y)) := rfl
  have v := Go.sweepL (show act (fill old) 9 false=some (true,false,9) from rfl)
    p (true::true::l) (true::y)
  rw [rep_push] at v
  exact (u.plus v).time (by omega)

theorem diverted (p q : ℕ) (l r : Bits) :
    Go (fill alt) (p+3) (output p q l r) (home p q l r) := by
  let y := false::one (q+1) (false::false::r)
  have v := Go.sweepL (show act (fill alt) 14 false=some (true,false,14) from rfl)
    (p+1) (true::true::l) y
  have w : Go (fill alt) 2 (L 14 (true::true::l) (one (p+1) y))
      (home p q l r) := rfl
  exact v.plus w

def extra (f : Free) := if f=old then 0 else 2
theorem cross {f : Free} (ok : Repair f) (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go (fill f) (2*p+8+extra f) (output p q l r) (point (p-1) (q+1) l r) := by
  have tail := inheritGo f (retract hp q l r)
  rcases ok with rfl|rfl
  · exact ((ordinary p q l r).plus tail).time (by rw [show extra old=0 by decide];omega)
  exact ((diverted p q l r).plus tail).time (by rw [show extra alt=2 by decide];omega)

theorem rightRepair {f : Free} (ok : Repair f) (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime)
    (l r : Bits) :
    Go (fill f) (stopTime p q+(2*p+8+extra f)) (point p q l r)
      (point (p-1) (q+1) l r) :=
  (inheritGo f (rightStop hp hq bad l r)).plus (cross ok hp.two_le _ _ _)

theorem noTerminal {f : Free} (ok : Repair f) (q : ℕ) (l r : Bits) :
    Go (fill f) 2 (point 1 q l r) (point 1 q l r) := by rcases ok with rfl|rfl <;> rfl

theorem total {f : Free} (ok : Repair f) : ∀ s b, act (fill f) s b≠none := by
  rcases ok with rfl|rfl <;> decide +kernel

end TM17.Latch
#print axioms TM17.Latch.inheritGo
#print axioms TM17.Latch.rightRepair
#print axioms TM17.Latch.noTerminal
#print axioms TM17.Latch.total
