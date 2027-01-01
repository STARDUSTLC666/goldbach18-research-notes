import NineFold
/-!
# Why the odd-row machine needs the reset through N

Among core destinations, B and N are the only possibilities for the
delayed return when C=M and K dispatches outside. In the B case,
the two-symbol pattern w,!u is an exact two-cycle, on arbitrary outer
tapes. In the N case the next digit can be processed instead.
-/
set_option autoImplicit false
namespace TM16.Nine
open ZeroStart
variable {σ : Type} {P : Rules σ} {q : Labels σ} {c : Code}

theorem targetB (h : Bare P q c) (tag : Gate) (eq : port q tag = q.b) : tag = .b := by
  cases tag
  · have h1 := aliases h 0 1 eq; simp [same,twin] at h1
  · rfl
  · have h1 := aliases h 2 1 eq; simp [same,twin] at h1
  · have h1 := aliases h 3 1 eq; simp [same,twin] at h1
  · have h1 := aliases h 4 1 eq; simp [same,twin] at h1
  · have h1 := aliases h 5 1 eq; simp [same,twin] at h1
  · have h1 := aliases h 6 1 eq; simp [same,twin] at h1
  · have h1 := aliases h 7 1 eq; simp [same,twin] at h1
  · have h1 := aliases h 8 1 eq; simp [same,twin] at h1
  · have h1 := aliases h 9 1 eq; simp [same,twin] at h1
  · have h1 := aliases h 10 1 eq; simp [same,twin] at h1

theorem canB (s : Gate) (e : spec c s c.u = some (!c.w,true,.b)) :
    s = .b ∨ s = .n ∧ c.u = !c.v := by
  cases s <;> simp [spec] at e ⊢
  case n => cases hu : c.u <;> cases hv : c.v <;> simp_all
  all_goals split at e <;> simp_all

theorem openCell (s : Gate) (b : Bool) (he : spec c s b = none) :
    (s = .entry ∧ b = c.w) ∨ (s = .m ∧ b = c.w) ∨ (s = .k ∧ b = !c.v) := by
  cases s <;> simp [spec] at he ⊢
  case entry => exact he
  case m => exact he
  case k => cases hb : c.v <;> cases b <;> simp_all
  all_goals split at he <;> cases he

/-- One hypothesis on the dispatch is enough: the K output is not
the instruction that directly consumes this digit and returns to B. -/
theorem route (h : Bare P q c) (fold : q.entry = q.m)
    (dispatch : P q.k (!c.v) ≠ some (!c.w,true,q.b)) (s : Gate)
    (first : P q.m c.w = some (c.w,true,port q s))
    (second : P (port q s) c.u = some (!c.w,true,q.b)) :
    s = .b ∨ s = .n ∧ c.u = !c.v := by
  have hf := forced h s c.u
  cases he : spec c s c.u with
  | none =>
    rcases openCell s c.u he with ⟨rfl,u⟩ | ⟨rfl,u⟩ | ⟨rfl,u⟩
    · change P q.entry c.u = _ at second
      rw [fold,u,first] at second
      simp at second
    · change P q.m c.u = _ at second
      rw [u,first] at second
      simp at second
    · change P q.k c.u = _ at second
      rw [u] at second
      exact False.elim (dispatch second)
  | some a =>
    obtain ⟨w,z,t⟩ := a
    simp only [he,conforms] at hf
    obtain ⟨rfl,rfl,eq⟩ : w = !c.w ∧ z = true ∧ port q t = q.b := by
      simpa using hf.symm.trans second
    rw [targetB h t eq] at he
    exact canB s he

def edgePos (q : Labels σ) (c : Code) (l r : Bits) : Zipper σ :=
  ⟨q.m,l,c.w::(!c.u)::r⟩

theorem twoCycle (h : Bare P q c) (fold : q.entry = q.m)
    (wrap : P q.m c.w = some (c.w,true,q.b)) (l r : Bits) :
    iter (tick P) (edgePos q c l r) 2 = some (edgePos q c l r) := by
  have start := h.beginTrial
  rw [fold] at start
  change (tick P (edgePos q c l r)).bind (tick P) = _
  have move : tick P (edgePos q c l r) = some ⟨q.b,c.w::l,(!c.u)::r⟩ := by
    change (P q.m c.w).map _ = _
    rw [wrap]
    rfl
  rw [move]
  change (P q.b (!c.u)).map _ = _
  rw [start]
  rfl

theorem forcedN (h : Bare P q c) (fold : q.entry = q.m)
    (dispatch : P q.k (!c.v) ≠ some (!c.w,true,q.b)) (s : Gate)
    (first : P q.m c.w = some (c.w,true,port q s))
    (second : P (port q s) c.u = some (!c.w,true,q.b))
    (live : ∃ l r, iter (tick P) (edgePos q c l r) 2 ≠ some (edgePos q c l r)) :
    s = .n ∧ c.u = !c.v := by
  rcases route h fold dispatch s first second with rfl | e
  · obtain ⟨l,r,ne⟩ := live
    exact False.elim (ne (twoCycle h fold first l r))
  · exact e

theorem gather (h : Bare P q c) (uv : c.u = !c.v)
    (wrap : P q.m c.w = some (c.w,true,q.n)) (l r : Bits) (k : Nat) :
    ZeroStart.Path (tick P) (edgePos q c l (pad c.u (k+1) r))
      ⟨q.b,pad (!c.w) (k+2) (c.w::l),r⟩ := by
  have clear : P q.n (!c.u) = some (!c.w,true,q.n) := by
    simpa [uv] using h.clear
  have last : P q.n c.u = some (!c.w,true,q.b) := by
    simpa [uv] using h.last
  unfold edgePos
  rw [pad_s c.u k]
  apply (right1 wrap _ _).trans
  apply (right1 clear _ _).trans
  apply (right1 last _ _).trans
  apply (across h.erase k _ _).trans
  rw [pad_append,pad_append]
  exact ZeroStart.Path.refl _ _

end TM16.Nine
#print axioms TM16.Nine.route
#print axioms TM16.Nine.forcedN
#print axioms TM16.Nine.gather

namespace TM16.Nine
open ZeroStart
variable {σ : Type} {P : Rules σ} {q : Labels σ} {c : Code}

/-- A single halting orbit that enters the core requires at least ten states,
whatever the chosen return path might be. -/
theorem tenRequired [Fintype σ] (h : Bare P q c) (s : Gate) (l r : Bits) (n : Nat)
    (halt : Stops (tick P) ⟨port q s,l,r⟩ n) : 10 ≤ Fintype.card σ := by
  by_contra bad
  have h9 := nine h
  obtain ⟨e,f,_⟩ := forcedTriple h (by omega)
  exact noStop h e f s l r n halt

/-- The ten-state table supplies a genuine exit for each code. This
statement concerns a local edge only, not global reachability. -/
theorem explicitExit (c : Code) :
    Counter (separate c 1) full c ∧ separate c 1 full.k (!c.v) = none := by
  exact ⟨sharp10 c,by simp [separate,table,full]⟩

end TM16.Nine
#print axioms TM16.Nine.tenRequired
#print axioms TM16.Nine.explicitExit
