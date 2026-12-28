import Mathlib.Data.Nat.Prime.Basic
/-! Adapted from the transition and tape semantics in FastCoreSkeleton.lean
(STARDUSTLC666, Apache-2.0, based on Google DeepMind Cryptids).
Changes here use a standalone namespace and a smaller import. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17

abbrev Config (k : ℕ) := Fin k × (ℤ → Bool)
abbrev Move (k : ℕ) := Bool × Bool × Fin k
abbrev Row (k : ℕ) := Option (Move k) × Option (Move k)
abbrev Machine (k : ℕ) := Fin k → Row k

section Semantics
variable {k : ℕ}

def step (M : Machine k) (c : Config k) : Option (Config k) :=
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)

def run (M : Machine k) (c : Config k) (t : ℕ) : Option (Config k) :=
  Nat.rec (motive := fun _ => Option (Config k)) (some c)
    (fun _ previous => previous.bind (step M)) t

def blank (start : Fin k) : Config k := (start, fun _ : ℤ => false)

def pair (entry : Fin k) (p q : ℕ) : Config k :=
  (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
    ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))

def output (stop : Fin k) (n : ℕ) : Config k :=
  (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))

def reaches (M : Machine k) (c d : Config k) : Prop :=
  ∃ t : ℕ, 0 < t ∧ run M c t = some d

def pairRules (M : Machine k) (entry : Fin k) : Prop :=
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
    (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))

structure Spec (M : Machine k) (start entry stop : Fin k) : Prop where
  sep : entry ≠ stop
  boot : reaches M (blank start) (pair entry 2 2)
  rules : pairRules M entry
  boundary : ∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))
  halt : ∀ n : ℕ, step M (output stop n) = none

theorem run_add (M : Machine k) (c : Config k) (a b : ℕ) :
    run M c (a + b) = (run M c a).bind (fun x => run M x b) := by
  induction b with
  | zero =>
    change run M c a = (run M c a).bind (fun x => some x)
    cases run M c a <;> rfl
  | succ b ih =>
    change (run M c (a + b)).bind (step M) =
      (run M c a).bind (fun x => (run M x b).bind (step M))
    rw [ih]
    cases run M c a <;> rfl

theorem reaches.trans {M : Machine k} {c d f : Config k}
    (h : reaches M c d) (g : reaches M d f) : reaches M c f := by
  obtain ⟨a, ha, had⟩ := h
  obtain ⟨b, _, hbf⟩ := g
  refine ⟨a + b, by omega, ?_⟩
  rw [run_add, had]
  exact hbf

theorem two_step {M : Machine k} {e m z : Fin k}
    (h₁ : (M e).2 = some (false, true, m)) (h₂ : (M m).2 = some (true, true, z))
    (q : ℕ) : run M (pair e 1 q) 2 = some (output z (q + 1)) := by
  let mid : Config k := (m, fun i => if i + 1 = 0 then false else (pair e 1 q).2 (i + 1))
  have first : step M (pair e 1 q) = some mid := by
    have r : (pair e 1 q).2 0 = true := by apply decide_eq_true; omega
    unfold step
    rw [r]
    change (M e).2.map _ = _
    rw [h₁]
    rfl
  have second : step M mid = some (output z (q + 1)) := by
    have r : mid.2 0 = true := by
      change (pair e 1 q).2 1 = true
      apply decide_eq_true
      omega
    unfold step
    rw [r]
    change (M m).2.map _ = _
    rw [h₂]
    apply congrArg some
    apply Prod.ext
    · rfl
    funext i
    change (if i + 1 = 0 then true else
        if i + 1 + 1 = 0 then false else (pair e 1 q).2 (i + 1 + 1)) =
        (output z (q + 1)).2 i
    simp only [pair, output]
    split
    · symm; apply decide_eq_true; omega
    split
    · symm; apply decide_eq_false; omega
    rw [decide_eq_decide]
    omega
  change (step M (pair e 1 q)).bind (step M) = _
  rw [first]
  exact second

theorem output_halt {M : Machine k} {z : Fin k} (h : (M z).1 = none) (n : ℕ) :
    step M (output z n) = none := by
  simp [step, output, h]

/-! ### Finite zipper tape -/

abbrev Bits := List Bool

structure Tape (k : ℕ) where
  s : Fin k
  left : Bits
  here : Bool
  right : Bits
  deriving DecidableEq

def view (x : Tape k) : Config k :=
  (x.s, fun i => match i with
  | .ofNat 0 => x.here
  | .ofNat (j + 1) => x.right[j]?.getD false
  | .negSucc j => x.left[j]?.getD false)

def moveTape (x : Tape k) (m : Move k) : Tape k :=
  if m.2.1 then
    ⟨m.2.2, m.1 :: x.left, x.right[0]?.getD false, x.right.tail⟩
  else
    ⟨m.2.2, x.left.tail, x.left[0]?.getD false, m.1 :: x.right⟩

def finiteStep (M : Machine k) (x : Tape k) : Option (Tape k) :=
  ((if x.here then (M x.s).2 else (M x.s).1)).map (moveTape x)

def iterate (M : Machine k) (x : Tape k) (n : ℕ) : Option (Tape k) :=
  Nat.rec (motive := fun _ => Option (Tape k)) (some x)
    (fun _ prev => prev.bind (finiteStep M)) n

theorem moveTape_view (x : Tape k) (m : Move k) :
    view (moveTape x m) =
    (m.2.2, fun i : ℤ =>
      let j := i + (if m.2.1 then (1 : ℤ) else -1)
      if j = 0 then m.1 else (view x).2 j) := by
  obtain ⟨bit, dir, s⟩ := m
  cases dir <;> apply Prod.ext
  · rfl
  · funext i
    cases i with
    | ofNat j =>
      cases j with
      | zero => rfl
      | succ j =>
        have eq : (Int.ofNat (j + 1)) + (-1) = Int.ofNat j := by
          change ((j + 1 : ℕ) : ℤ) + (-1) = (j : ℤ); omega
        change (bit :: x.right)[j]?.getD false =
          (if Int.ofNat (j + 1) + (-1) = 0 then bit else (view x).2 (Int.ofNat (j + 1) + (-1)))
        rw [eq]
        cases j with
        | zero => rfl
        | succ j =>
          have ne : Int.ofNat (j + 1) ≠ 0 := by
            change ((j + 1 : ℕ) : ℤ) ≠ 0; omega
          rw [ite_eq_right ne, List.getElem?_cons_succ]; rfl
    | negSucc j =>
      have eq : Int.negSucc j + (-1) = Int.negSucc (j + 1) := by omega
      simp [view, moveTape, eq, List.getElem?_tail]
  · rfl
  · funext i
    cases i with
    | ofNat j =>
      change _ = (if Int.ofNat (j + 1) = 0 then bit else (view x).2 (Int.ofNat (j + 1)))
      have ne : Int.ofNat (j + 1) ≠ 0 := by
        change ((j + 1 : ℕ) : ℤ) ≠ 0; omega
      rw [ite_eq_right ne]
      cases j with
      | zero => rfl
      | succ j =>
        change x.right.tail[j]?.getD false = x.right[j + 1]?.getD false
        rw [List.getElem?_tail]
    | negSucc j =>
      cases j with
      | zero => rfl
      | succ j =>
        have eq : Int.negSucc (j + 1) + 1 = Int.negSucc j := by omega
        simp [view, moveTape, eq]

theorem iterate_sound {M : Machine k} {x y : Tape k} {n : ℕ}
    (h : iterate M x n = some y) : run M (view x) n = some (view y) := by
  induction n generalizing y with
  | zero =>
    change some x = some y at h
    cases h; rfl
  | succ n ih =>
    change (iterate M x n).bind (finiteStep M) = some y at h
    change (run M (view x) n).bind (step M) = some (view y)
    cases hx : iterate M x n with
    | none => rw [hx] at h; contradiction
    | some x' =>
      rw [hx] at h
      rw [ih hx]
      change finiteStep M x' = some y at h
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      change step M (view x') = some (view (moveTape x' m))
      unfold step
      apply Option.map_eq_some_iff.mpr
      exact ⟨m, hm, (moveTape_view x' m).symm⟩

/-! ### Bit-list helpers and sweeps -/

def rep (b : Bool) : ℕ → Bits → Bits
  | 0, t => t
  | n + 1, t => b :: rep b n t

abbrev one := rep true
abbrev zero := rep false

theorem rep_zero (b : Bool) (t : Bits) : rep b 0 t = t := rfl
theorem rep_succ (b : Bool) (n : ℕ) (t : Bits) : rep b (n + 1) t = b :: rep b n t := rfl

theorem rep_push (b : Bool) (n : ℕ) (t : Bits) : rep b n (b :: t) = rep b (n + 1) t := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons b) ih

theorem rep_add (b : Bool) (n m : ℕ) (t : Bits) : rep b n (rep b m t) = rep b (n + m) t := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add]; exact congrArg (List.cons b) ih

def L (s : Fin k) (l r : Bits) : Tape k := ⟨s, l.tail, l[0]?.getD false, r⟩
def R (s : Fin k) (l r : Bits) : Tape k := ⟨s, l, r[0]?.getD false, r.tail⟩

def act (M : Machine k) (s : Fin k) (x : Bool) : Option (Move k) :=
  if x then (M s).2 else (M s).1

def Go (M : Machine k) (n : ℕ) (a b : Tape k) : Prop := iterate M a n = some b

theorem Go.refl (M : Machine k) (a : Tape k) : Go M 0 a a := rfl

theorem Go.plus {M : Machine k} {n m : ℕ} {a b d : Tape k}
    (h : Go M n a b) (g : Go M m b d) : Go M (n + m) a d := by
  have eq (t : ℕ) : iterate M a (n + t) = iterate M b t := by
    induction t with
    | zero => exact h
    | succ t ih =>
      change (iterate M a (n + t)).bind _ = (iterate M b t).bind _
      rw [ih]
  unfold Go
  rw [eq]
  exact g

theorem Go.time {M : Machine k} {n m : ℕ} {a b : Tape k}
    (h : Go M n a b) (e : n = m) : Go M m a b := e ▸ h

theorem Go.stepR {M : Machine k} {s s' : Fin k} {a b : Bool}
    (h : act M s a = some (b, true, s')) (l r : Bits) :
    Go M 1 (R s l (a :: r)) (R s' (b :: l) r) := by
  change (act M s a).map (moveTape _) = _
  rw [h]; rfl

theorem Go.stepL {M : Machine k} {s s' : Fin k} {a b : Bool}
    (h : act M s a = some (b, false, s')) (l r : Bits) :
    Go M 1 (L s (a :: l) r) (L s' l (b :: r)) := by
  change (act M s a).map (moveTape _) = _
  rw [h]; rfl

theorem Go.sweepL {M : Machine k} {s : Fin k} {x y : Bool}
    (h : act M s x = some (y, false, s)) (n : ℕ) (l r : Bits) :
    Go M n (L s (rep x n l) r) (L s l (rep y n r)) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have st : Go M 1 (L s (rep x (n + 1) l) r) (L s (rep x n l) (y :: r)) := Go.stepL h _ _
    have g := st.plus (ih (y :: r))
    rw [rep_push, Nat.add_comm 1 n] at g
    exact g

theorem Go.sweepR {M : Machine k} {s : Fin k} {x y : Bool}
    (h : act M s x = some (y, true, s)) (n : ℕ) (l r : Bits) :
    Go M n (R s l (rep x n r)) (R s (rep y n l) r) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have st : Go M 1 (R s l (rep x (n + 1) r)) (R s (y :: l) (rep x n r)) := Go.stepR h _ _
    have g := st.plus (ih (y :: l))
    rw [rep_push, Nat.add_comm 1 n] at g
    exact g

/-- Existential tape reachability in `≥ 0` steps. -/
def Run (M : Machine k) (a b : Tape k) : Prop := ∃ n, Go M n a b

/-- Existential tape reachability in `≥ 1` step. -/
def Run1 (M : Machine k) (a b : Tape k) : Prop := ∃ n, 0 < n ∧ Go M n a b

theorem Run.refl {M : Machine k} (a : Tape k) : Run M a a := ⟨0, rfl⟩
theorem Run.trans {M : Machine k} {a b d : Tape k} (h : Run M a b) (g : Run M b d) : Run M a d := by
  obtain ⟨n, hn⟩ := h; obtain ⟨m, hm⟩ := g; exact ⟨n + m, hn.plus hm⟩
theorem Run.ofGo {M : Machine k} {n : ℕ} {a b : Tape k} (h : Go M n a b) : Run M a b := ⟨n, h⟩
theorem Run.eq {M : Machine k} {a b : Tape k} (h : a = b) : Run M a b := h ▸ Run.refl a
theorem Run1.ofGo {M : Machine k} {n : ℕ} {a b : Tape k} (hn : 0 < n) (h : Go M n a b) : Run1 M a b :=
  ⟨n, hn, h⟩
theorem Run1.run {M : Machine k} {a b : Tape k} (h : Run1 M a b) : Run M a b :=
  let ⟨n, _, hn⟩ := h; ⟨n, hn⟩
theorem Run1.trans_run {M : Machine k} {a b d : Tape k} (h : Run1 M a b) (g : Run M b d) : Run1 M a d := by
  obtain ⟨n, hn, h1⟩ := h; obtain ⟨m, h2⟩ := g; exact ⟨n + m, by omega, h1.plus h2⟩
theorem Run.trans_run1 {M : Machine k} {a b d : Tape k} (h : Run M a b) (g : Run1 M b d) : Run1 M a d := by
  obtain ⟨n, h1⟩ := h; obtain ⟨m, hm, h2⟩ := g; exact ⟨n + m, by omega, h1.plus h2⟩
theorem Run1.reaches {M : Machine k} {a b : Tape k} (h : Run1 M a b) :
    reaches M (view a) (view b) := by
  obtain ⟨n, hn, hgo⟩ := h
  exact ⟨n, hn, iterate_sound hgo⟩

/-! ### All-zero padding and canonical tape views -/

def AllZero (l : Bits) : Prop := ∀ j : ℕ, l[j]?.getD false = false

theorem allZero_nil : AllZero [] := fun _ => rfl

theorem allZero_cons {l : Bits} (h : AllZero l) : AllZero (false :: l) := by
  intro j; cases j with
  | zero => rfl
  | succ j => exact h j

theorem allZero_zero {l : Bits} (n : ℕ) (h : AllZero l) : AllZero (zero n l) := by
  induction n with
  | zero => exact h
  | succ n ih => exact allZero_cons ih

theorem read_rep (b : Bool) (n i : ℕ) (l : Bits) :
    (rep b n l)[i]?.getD false = true ↔
      (i < n ∧ b = true) ∨ (n ≤ i ∧ l[i - n]?.getD false = true) := by
  induction n generalizing i with
  | zero => simp [rep]
  | succ n ih =>
    cases i with
    | zero => simp [rep]
    | succ i =>
      change (rep b n l)[i]?.getD false = true ↔ _
      simpa only [Nat.succ_sub_succ, Nat.succ_lt_succ_iff, Nat.succ_le_succ_iff] using ih i

def vacant (s : Fin k) : Tape k := ⟨s, [], false, []⟩

theorem view_vacant (s : Fin k) : view (vacant s) = blank s := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc j => simp [vacant, view, blank]
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      change ([] : Bits)[j]?.getD false = false
      simp

def pairTape (e : Fin k) (p q : ℕ) (l r : Bits) : Tape k :=
  R e (false :: l) (one (p + 1) (false :: one (q + 1) (false :: r)))

theorem view_pairTape {e : Fin k} {p q : ℕ} {l r : Bits}
    (hl : AllZero l) (hr : AllZero r) : view (pairTape e p q l r) = pair e p q := by
  apply Prod.ext
  · rfl
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [pair, decide_eq_true_eq]
  cases i with
  | negSucc j =>
    have h0 : (view (pairTape e p q l r)).2 (.negSucc j) = false := allZero_cons hl j
    rw [h0]
    exact iff_of_false (by decide) (by omega)
  | ofNat j =>
    rw [show Int.ofNat j = (j : ℤ) from rfl]
    cases j with
    | zero => exact iff_of_true rfl (by omega)
    | succ j =>
      change (rep true p (rep false 1 (rep true (q + 1) (false :: r))))[j]?.getD false = true ↔ _
      have hr0 : ∀ m, (false :: r)[m]?.getD false = false := allZero_cons hr
      simp [read_rep, hr0]
      omega

end Semantics
end TM17
#print axioms TM17.two_step
#print axioms TM17.iterate_sound
#print axioms TM17.Go.sweepL
#print axioms TM17.Go.sweepR
#print axioms TM17.view_pairTape
