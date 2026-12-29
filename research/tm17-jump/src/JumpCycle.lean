import JumpPath
/-! At p=1 the short word makes F inspect the delimiter. M0 then
joins the two numbers and establishes a test on n+2. Since this
number is even, the trial always returns to the same tape. -/
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
namespace TM17.Jump
open Turn (point trial gate)
open Split (mark testTime)
variable (j : Variant) (f : Free) {p q n : ℕ}

def single (n : ℕ) (l r : Bits) := march n l (false::r)
def period (j : Variant) (n : ℕ) := home j n+testTime n+(mark n+3)

theorem isolated (n a : ℕ) (ha : 0<a) (le : a≤n) (l r : Bits) :
    Go (table j f) (a+3) (gate n a (false::l) (false::r)) (single n l r) := by
  have g := toEnd j f n a ha le (false::l) (false::r)
  exact g.plus (show Go (table j f) 3
    (R 2 (one (n+1) (false::false::l)) (false::false::r)) (single n l r) from rfl)

theorem boundary (q : ℕ) (l r : Bits) :
    Go (table j f) (launchCost j+9+(q+1+3)) (pair 1 q l r) (single (q+3) l r) := by
  have g : Go (table j f) (launchCost j+9) (pair 1 q l r)
      (gate (q+3) (q+1) (false::l) (false::r)) := by
    unfold gate
    rw [show q+3-(q+1)+1=3 by omega]
    fin_cases j <;> rfl
  exact g.plus (isolated j f (q+3) (q+1) (by omega) (by omega) l r)

theorem loop (big : 4≤n) (even : 2∣n) (l r : Bits) :
    Go (table j f) (period j n) (single n l r) (single n l r) := by
  obtain ⟨m,h⟩ := test j f (n:=n) (by omega) (false::l) (false::r)
  have pos : 0<mark n := by
    by_contra! z
    exact m.maximal 2 (by omega) (by omega) even
  have le := m.proper
  exact ((launch j f (p:=n) (by omega) l (false::r)).plus h).plus
    (isolated j f n (mark n) pos (by omega) l r)

def Halts (m : Machine 17) (x : Config 17) :=
  ∃ t z, run m x t=some z ∧ step m z=none

theorem noHaltAfter {m : Machine 17} {x y : Tape 17} {t : ℕ} (h : Run m x y)
    (pos : 0<t) (cyc : Go m t y y) : ¬Halts m (view x) := by
  obtain ⟨k,g⟩ := h
  have repeated (i : ℕ) : Go m (k+t*i) x y := by
    induction i with
    | zero => exact g
    | succ i ih => rw [Nat.mul_succ,←Nat.add_assoc]; exact ih.plus cyc
  rintro ⟨v,z,w,d⟩
  have stop : run m (view x) (v+1)=none := by
    rw [run_add,w,Option.bind_some]
    exact d
  have alive := iterate_sound (repeated (v+1))
  have le : v+1≤t*(v+1) := by simpa using Nat.mul_le_mul_right (v+1) pos
  obtain ⟨a,e⟩ : ∃ a, k+t*(v+1)=v+1+a := ⟨k+t*(v+1)-(v+1),by omega⟩
  rw [e,run_add,stop] at alive
  contradiction

theorem loops {x : Tape 17} (even : 2∣1+q) (l r : Bits)
    (h : Run (table j f) x (pair 1 q l r)) :
    ¬Halts (table j f) (view x) := by
  have cyclic := loop j f (n:=q+3) (by omega) (by omega) l r
  exact noHaltAfter (h.trans (Run.ofGo (boundary j f q l r)))
    (by unfold period;omega) cyclic

end TM17.Jump
#print axioms TM17.Jump.boundary
#print axioms TM17.Jump.loop
#print axioms TM17.Jump.loops
