import Exit41
/-! A three-state invariant. If u0 leaves the controller and w0 halts,
the cell immediately to the left of a halting head cannot be one. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Goldbach18.Mirror41.Shift
variable {k : ℕ} {M : Machine k} {start stop : Fin k} (s : Shift M)

def label (a : Fin 18) : Fin k := s.names.active.get ⟨a.val,a.isLt⟩

theorem distinct : Function.Injective s.label := by
  intro a b eq
  have e : (⟨a.val, a.isLt⟩ : Fin s.names.active.length) = ⟨b.val,b.isLt⟩ :=
    s.known.constraints.1.injective_get eq
  exact Fin.ext (congrArg Fin.val e)

def Outside (x : Fin k) : Prop := x ≠ s.u ∧ x ≠ s.v ∧ x ≠ s.w

theorem outside (a : Fin 18) (h : a ≠ 14 ∧ a ≠ 15 ∧ a ≠ 16) :
    s.Outside (s.label a) :=
  ⟨s.distinct.ne h.1, s.distinct.ne h.2.1, s.distinct.ne h.2.2⟩

inductive Link : Fin k → Bool → Option (Move k) → Prop where
  | clear {p x : Fin k} {r a d : Bool} (h : s.Outside x) :
      Link p r (some (a,d,x))
  | enter : Link s.qO false (some (false,true,s.u))
  | startV : Link s.u true (some (false,true,s.v))
  | goV : Link s.v true (some (true,true,s.v))
  | back : Link s.v false (some (true,false,s.w))
  | openU {m : Option (Move k)} : Link s.u false m
  | openW {m : Option (Move k)} : Link s.w false m

private theorem polar (b x : Bool) : b = x ∨ b = !x := by
  cases b <;> cases x <;> decide

theorem links (cut : k ≤ 18) (merge : s.qC = s.qN) (p : Fin k) (b : Bool) :
    s.Link p b (act M p b) := by
  have h := s.known.covers cut p
  simp only [Names.active, names, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases polar b s.bi with rfl | rfl
    · rw [s.cA0]
      exact .clear (s.outside 8 (by decide))
    · rw [s.cA1]
      exact .clear (s.outside 0 (by decide))
  · cases b
    · rw [s.cM0]
      exact .clear (s.outside 2 (by decide))
    · rw [s.cM1, merge]
      exact .clear (s.outside 9 (by decide))
  · cases b
    · rw [s.cG0]
      exact .clear (s.outside 2 (by decide))
    · rw [s.cG1]
      exact .clear (s.outside 3 (by decide))
  · cases b
    · rw [s.cH0]
      exact .clear (s.outside 4 (by decide))
    · rw [s.cH1]
      exact .clear (s.outside 3 (by decide))
  · cases b
    · rw [s.cI0]
      exact .clear (s.outside 0 (by decide))
    · rw [s.cI1]
      exact .clear (s.outside 5 (by decide))
  · rcases polar b s.bi with rfl | rfl
    · rw [s.cL0]
      exact .clear (s.outside 6 (by decide))
    · rw [s.cL1]
      exact .clear (s.outside 5 (by decide))
  · rcases polar b s.bj with rfl | rfl
    · rw [s.cF0]
      exact .clear (s.outside 1 (by decide))
    · rw [s.cF1]
      exact .clear (s.outside 6 (by decide))
  · cases b
    · rw [s.cB0]
      exact .clear (s.outside 1 (by decide))
    · rw [s.cB1]
      exact .clear (s.outside 7 (by decide))
  · rcases polar b s.bj with rfl | rfl
    · rw [s.cK0]
      exact .clear (s.outside 10 (by decide))
    · rw [s.cK1]
      exact .clear (s.outside 13 (by decide))
  · rcases polar b s.bj with rfl | rfl
    · rw [s.cN0]
      exact .clear (s.outside 7 (by decide))
    · rw [s.cN1]
      exact .clear (s.outside 9 (by decide))
  · cases b
    · rw [s.cX0]
      exact .clear (s.outside 12 (by decide))
    · rw [s.xleft]
      exact .clear (s.outside 11 (by decide))
  · cases b
    · rw [s.zback]
      exact .clear (s.outside 10 (by decide))
    · rw [s.zleft]
      exact .clear (s.outside 11 (by decide))
  · cases b
    · rw [s.o0]
      exact .enter
    · rw [s.cO1]
      exact .clear (s.outside 1 (by decide))
  · cases b
    · rw [s.cY0]
      exact .clear (s.outside 9 (by decide))
    · rw [s.cY1]
      exact .clear (s.outside 13 (by decide))
  · cases b
    · exact .openU
    · rw [s.u1]
      exact .startV
  · cases b
    · rw [s.v0]
      exact .back
    · rw [s.v1]
      exact .goV
  · cases b
    · exact .openW
    · rw [s.w1]
      exact .clear (s.outside 17 (by decide))
  · cases b
    · rw [s.y0]
      exact .clear (s.outside 10 (by decide))
    · rw [s.y1]
      exact .clear (s.outside 17 (by decide))

theorem forcesW (cut : k ≤ 18) (merge : s.qC = s.qN)
    (spec : Spec M start s.qO stop) : stop = s.w ∧ act M s.w false = none := by
  have g : act M stop false = none := by
    have e := spec.halt 3
    change (act M stop false).map _ = none at e
    exact Option.map_eq_none_iff.mp e
  have h := s.links cut merge stop false
  rw [g] at h
  cases h with
  | openU => exact (s.live_u spec.rules g).elim
  | openW => exact ⟨rfl, g⟩

def Safe (c : Config k) : Prop :=
  (c.1 = s.u → c.2 (-1) = false) ∧
  (c.1 = s.v → c.2 (-1) = false → c.2 (-2) = false) ∧
  (c.1 = s.w → c.2 0 = false → c.2 (-1) = false)

theorem safe_out {p : Fin k} (h : s.Outside p) (t : ℤ → Bool) : s.Safe (p,t) :=
  ⟨fun e => (h.1 e).elim, fun e => (h.2.1 e).elim, fun e => (h.2.2 e).elim⟩

def shiftHead (a d : Bool) (t : ℤ → Bool) (i : ℤ) :=
  let j := i + (if d then 1 else -1)
  if j = 0 then a else t j

def leaves : Prop := ∀ a d x, act M s.u false = some (a,d,x) → s.Outside x

theorem stepSafe (cut : k ≤ 18) (merge : s.qC = s.qN) (w0 : act M s.w false = none)
    (out : s.leaves) {c f : Config k} (h : s.Safe c) (st : step M c = some f) :
    s.Safe f := by
  obtain ⟨p,t⟩ := c
  change (act M p (t 0)).map (fun m => (m.2.2,shiftHead m.1 m.2.1 t)) = some f at st
  obtain ⟨⟨a,d,x⟩,e,rfl⟩ := Option.map_eq_some_iff.mp st
  generalize hz : t 0 = b at e
  have link := s.links cut merge p b
  rw [e] at link
  have uv : s.u ≠ s.v := s.distinct.ne (show (14 : Fin 18) ≠ 15 by decide)
  have uw : s.u ≠ s.w := s.distinct.ne (show (14 : Fin 18) ≠ 16 by decide)
  have vw : s.v ≠ s.w := s.distinct.ne (show (15 : Fin 18) ≠ 16 by decide)
  cases link with
  | clear a => exact s.safe_out a _
  | openU => exact s.safe_out (out _ _ _ e) _
  | openW => rw [w0] at e; contradiction
  | enter =>
    exact ⟨fun _ => rfl, fun f => (uv f).elim, fun f => (uw f).elim⟩
  | startV =>
    exact ⟨fun f => (uv.symm f).elim, fun _ _ => h.1 rfl, fun f => (vw f).elim⟩
  | goV =>
    refine ⟨fun f => (uv.symm f).elim, ?_, fun f => (vw f).elim⟩
    intro _ imp
    have bad : true = false := imp
    contradiction
  | back =>
    exact ⟨fun f => (uw.symm f).elim, fun f => (vw.symm f).elim, fun _ => h.2.1 rfl⟩

theorem safe_run (cut : k ≤ 18) (merge : s.qC = s.qN) (w0 : act M s.w false = none)
    (out : s.leaves) (n : ℕ) (f : Config k)
    (hit : run M (pair s.qO 1 2) n = some f) : s.Safe f := by
  induction n generalizing f with
  | zero =>
    change some _ = some _ at hit
    cases hit
    exact s.safe_out (s.outside 12 (by decide)) _
  | succ n ih =>
    change (run M (pair s.qO 1 2) n).bind (step M) = some f at hit
    obtain ⟨c,e,a⟩ := Option.bind_eq_some_iff.mp hit
    exact s.stepSafe cut merge w0 out (ih c e) a

theorem mustReturn (cut : k ≤ 18) (merge : s.qC = s.qN)
    (spec : Spec M start s.qO stop) :
    ∃ a d x, act M s.u false = some (a,d,x) ∧ (x=s.u ∨ x=s.v ∨ x=s.w) := by
  obtain ⟨rfl',w0⟩ := s.forcesW cut merge spec
  by_contra fail
  have out : s.leaves := by
    intro a d x e
    exact ⟨fun h => fail ⟨a,d,x,e,.inl h⟩,
      fun h => fail ⟨a,d,x,e,.inr (.inl h)⟩, fun h => fail ⟨a,d,x,e,.inr (.inr h)⟩⟩
  obtain ⟨t,_,hit⟩ := spec.boundary 2 le_rfl
  have yes := s.safe_run cut merge w0 out t _ hit
  have bad : true = false := yes.2.2 rfl' rfl
  contradiction

end Goldbach18.Mirror41.Shift
#print axioms Goldbach18.Mirror41.Shift.forcesW
#print axioms Goldbach18.Mirror41.Shift.mustReturn
