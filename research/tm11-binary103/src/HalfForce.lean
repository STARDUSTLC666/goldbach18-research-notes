import HalfClock
/-! Any successful escape from the core on a ten-state machine
forces the same timed halt on an entire parity class. -/
set_option autoImplicit false
namespace TM103.Half
open ZeroStart TM16.Nine TM16.Port
variable {σ : Type} {P : Rules σ} {q : Labels σ} {c : Code}

theorem Go.halt {x y : Zipper σ} {t : ℕ} (g : Go P t x y) :
    Stops (tick P) x t ↔ tick P y = none := by
  unfold Go at g
  simp [Stops,g]

theorem evenExact (h : Bare P q c) (k : ℕ) (pos : 1 ≤ k) (l r : Bits) :
    Stops (tick P) (probe q c (2*k) l r) (Eclock k) ↔ P q.k (!c.v) = none := by
  rw [(evenTime h k pos l r).halt]
  simp [tick,front,evenEnd,atK,pad]

theorem oddExact (h : Bare P q c) (k : ℕ) (pos : 1 ≤ k) (l r : Bits) :
    Stops (tick P) (probe q c (2*k+1) l r) (Oclock k) ↔ P q.m c.w = none := by
  rw [(oddTime h k pos l r).halt]
  simp [tick,front,oddEnd]

theorem dichotomy [Fintype σ] (h : Bare P q c) (cap : Fintype.card σ ≤ 10)
    {s : Gate} {x y : Bits} (ok : Clean c s x y) {t : ℕ}
    (halt : Stops (tick P) ⟨port q s,x,y⟩ t) :
    (∀ k : ℕ, 1 ≤ k → ∀ l r, Stops (tick P) (probe q c (2*k) l r) (Eclock k)) ∨
    (∀ k : ℕ, 1 ≤ k → ∀ l r, Stops (tick P) (probe q c (2*k+1) l r) (Oclock k)) := by
  by_cases b : P q.k (!c.v) = none
  · exact Or.inl fun k pos l r => (evenExact h k pos l r).mpr b
  right
  intro k pos l r
  rw [oddExact h k pos l r]
  by_contra miss
  have := rank11 h miss b s x y ok t halt
  omega

/-- Arbitrary sizes and backgrounds suffice. There is no assumption on
the probes 2 or 3, on the wrap, or on the final exit instruction. -/
theorem escapeRank [Fintype σ] (h : Bare P q c)
    (a b : ℕ) (pa : 1 ≤ a) (pb : 1 ≤ b) (u v w z : Bits)
    (liveA : ¬ Stops (tick P) (probe q c (2*a) u v) (Eclock a))
    (liveB : ¬ Stops (tick P) (probe q c (2*b+1) w z) (Oclock b))
    (n t : ℕ) (l r : Bits) (hit : Stops (tick P) (probe q c n l r) t) :
    11 ≤ Fintype.card σ := by
  by_contra! small
  have alt := dichotomy h (by omega) (s:=.b) (t:=t)
    (x:=pad (!c.w) (n-2+1) (c.w::c.z::ZeroStart.guard c 0 l)) (y:=(!c.u)::r)
    (by rw [pad_s];simp [Clean,front]) hit
  exact alt.elim (fun e => liveA (e a pa u v)) (fun d => liveB (d b pb w z))

end TM103.Half
#print axioms TM103.Half.dichotomy
#print axioms TM103.Half.escapeRank
