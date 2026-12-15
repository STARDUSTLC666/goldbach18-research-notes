import Mathlib

/-!
# F13BoundaryAndIso.lean (Apache-2.0 Research Note)

Standalone, zero-`sorry`, zero-`native_decide` Lean 4.36.0 formalization of two structural
results for the 18-state binary Goldbach Turing machine challenge
(`L-goldbach-tm-goldbach18-behavior-challenge`):

1. **Exact Isomorphism `M_prim11_ZH ≅ Keep14Core` and `Keep13` Boundary Obstruction**:
   - Credits: `M_prim11_ZH` is the 11-state zero-hole primality core from public Apache-2.0
     `CGandGameEngineLearner/goldbach-proofs` PR #10822 (`sdasdwcccs`); `Keep14` is the 14-state
     downward zero-hole core derived from Cryptids `Core12` / `Goldbach19` (Google LLC, Apache-2.0)
     and `CGandGameEngineLearner/goldbach-proofs` PR #10349 (`Marscarponetomako`, Apache-2.0).
   - We prove exact step-by-step and multi-step bisimulation (`m_prim11_zh_step_bisim`,
     `m_prim11_zh_run_bisim`) between `M_prim11_ZH` and `Keep14Core` (the 11-state inner core of
     `Keep14` with `M1 = 1RB`) under left-right tape reflection and an explicit state bijection
     `stateIso : Fin 12 ≃ Fin 12`.
   - We prove (`keep13_boundary_loop_odd`, `keep13_boundary_loop_even`,
     `keep13_boundary_never_halts`) that adding Goldbach two-block entry `O1 = 0RM` without a
     14th halt-guard state `C` (`Keep13`) enters a period-2 cycle `M@1 ↔ B@2` on `pair O 1 q`
     for every `q : ℕ`, regardless of the remaining transitions `O0, P0, P1`, so it can never
     reach any halting configuration.

2. **Parameterized `f13m1c1_b3e` (`bk : Bool`, `f : Free9`) — 8-Step Boundary, Halt, and
   Universal Clean-Tape/Single-Hole Primality Core Exits**:
   - Defines `f13m1c1_b3e (bk : Bool) (f : Free9) : Machine 18` fixing the 13-state `f13m1c1`
     core (`M1 = 0RC, C1 = 1LK, K1 = bk RP`) plus the unique 3-cell boundary gadget `b3e`
     (`C0 = 1RD, D0 = ---, D1 = 1LE, E1 = 0LB`), while leaving all **9** free non-halt cells
     (`O0, P1, E0, J0, J1, Q0, Q1, R0, R1`) completely arbitrary.
   - Proves universally over all `bk : Bool`, all `f : Free9`, and all `q : ℕ`:
     * `f13m1c1_b3e_boundary_run`: `run (f13m1c1_b3e bk f) (pair sO 1 q) 8 = some (output sD (q + 1))`
     * `f13m1c1_b3e_boundary`: `reaches (f13m1c1_b3e bk f) (pair sO 1 q) (output sD (q + 1))`
     * `f13m1c1_b3e_halt`: `step (f13m1c1_b3e bk f) (output sD n) = none`
   - Uses finite-zipper downward trial-division infrastructure (adapted from Cryptids `Core12` /
     `Goldbach19`, Google LLC, Apache-2.0) to prove the universal `DP`, `LC`, and `RC` primality core exit
     theorems (`f13m1c1_b3e_dp_exit`, `f13m1c1_b3e_lc_exit`, `f13m1c1_b3e_rc_exit`) and
     `f13m1c1_b3e_pairRules_of_ports` for all `p, q ≥ 2`, completely independent of `f : Free9`.

Open research note (Apache-2.0, NOT a full 18-state solution); uses `import Mathlib` only and standard axioms only.
-/

namespace Goldbach18Arch

/-! ## 1. Official Challenge Semantics & Finite Zipper Infrastructure -/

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

theorem output_halt {M : Machine k} {z : Fin k} (h : (M z).1 = none) (n : ℕ) :
    step M (output z n) = none := by
  simp [step, output, h]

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

def rep (b : Bool) : ℕ → Bits → Bits
  | 0, t => t
  | n + 1, t => b :: rep b n t

abbrev one := rep true
abbrev zero := rep false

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

theorem Go.stepRL {M : Machine k} {s s' : Fin k} {a b : Bool}
    (h : act M s a = some (b, false, s')) (c : Bool) (l r : Bits) :
    Go M 1 (R s (c :: l) (a :: r)) (R s' l (c :: b :: r)) := by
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

def Run (M : Machine k) (a b : Tape k) : Prop := ∃ n, Go M n a b
def Run1 (M : Machine k) (a b : Tape k) : Prop := ∃ n, 0 < n ∧ Go M n a b

theorem Run.refl {M : Machine k} (a : Tape k) : Run M a a := ⟨0, rfl⟩
theorem Run.trans {M : Machine k} {a b d : Tape k} (h : Run M a b) (g : Run M b d) : Run M a d := by
  obtain ⟨n, hn⟩ := h; obtain ⟨m, hm⟩ := g; exact ⟨n + m, hn.plus hm⟩
theorem Run.ofGo {M : Machine k} {n : ℕ} {a b : Tape k} (h : Go M n a b) : Run M a b := ⟨n, h⟩
theorem Run.eq {M : Machine k} {a b : Tape k} (h : a = b) : Run M a b := h ▸ Run.refl a
theorem Run1.run {M : Machine k} {a b : Tape k} (h : Run1 M a b) : Run M a b :=
  let ⟨n, _, hn⟩ := h; ⟨n, hn⟩
theorem Run1.trans_run {M : Machine k} {a b d : Tape k} (h : Run1 M a b) (g : Run M b d) : Run1 M a d := by
  obtain ⟨n, hn, h1⟩ := h; obtain ⟨m, h2⟩ := g; exact ⟨n + m, by omega, h1.plus h2⟩
theorem Run1.reaches {M : Machine k} {a b : Tape k} (h : Run1 M a b) :
    reaches M (view a) (view b) := by
  obtain ⟨n, hn, hgo⟩ := h
  exact ⟨n, hn, iterate_sound hgo⟩

def AllZero (l : Bits) : Prop := ∀ j : ℕ, l[j]?.getD false = false
theorem allZero_nil : AllZero [] := fun _ => rfl
theorem allZero_cons {l : Bits} (h : AllZero l) : AllZero (false :: l) := by
  intro j; cases j with
  | zero => rfl
  | succ j => exact h j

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

def outputTape (z : Fin k) (n : ℕ) (l r : Bits) : Tape k :=
  R z (true :: l) (false :: one n (false :: r))

theorem view_outputTape {z : Fin k} {n : ℕ} {l r : Bits}
    (hl : AllZero l) (hr : AllZero r) : view (outputTape z n l r) = output z n := by
  apply Prod.ext
  · rfl
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [output, decide_eq_true_eq]
  cases i with
  | negSucc j =>
    cases j with
    | zero => exact iff_of_true rfl (Or.inl rfl)
    | succ j =>
      have h0 : (view (outputTape z n l r)).2 (.negSucc (j + 1)) = false := hl j
      rw [h0]
      exact iff_of_false (by decide) (by omega)
  | ofNat j =>
    rw [show Int.ofNat j = (j : ℤ) from rfl]
    cases j with
    | zero =>
      change false = true ↔ _
      exact iff_of_false (by decide) (by omega)
    | succ j =>
      change (rep true n (false :: r))[j]?.getD false = true ↔ _
      have hr0 : ∀ m, (false :: r)[m]?.getD false = false := allZero_cons hr
      simp [read_rep, hr0]
      omega

private theorem succ_mod_lt {m e : ℕ} (h : m % e + 1 < e) : (m + 1) % e = m % e + 1 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < e by omega), Nat.mod_eq_of_lt h]

private theorem succ_mod_eq {m e : ℕ} (h : m % e + 1 = e) : (m + 1) % e = 0 := by
  rcases Nat.lt_or_ge 1 e with h1 | h1
  · rw [Nat.add_mod, Nat.mod_eq_of_lt h1, h, Nat.mod_self]
  · have he : e = 1 := by omega
    subst he
    exact Nat.mod_one _

private theorem dvd_iff_mod (e t : ℕ) : (e + 1) ∣ (e + t + 2) ↔ t % (e + 1) = e := by
  have h1 : e + t + 2 = (t + 1) + (e + 1) := by omega
  rw [h1, Nat.dvd_add_self_right]
  have hlt : t % (e + 1) < e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  constructor
  · intro h
    have h0 : (t + 1) % (e + 1) = 0 := Nat.mod_eq_zero_of_dvd h
    rcases Nat.lt_or_ge (t % (e + 1)) e with hl | hl
    · have hm : (t + 1) % (e + 1) = t % (e + 1) + 1 := succ_mod_lt (by omega)
      omega
    · omega
  · intro h
    exact Nat.dvd_of_mod_eq_zero (succ_mod_eq (by omega))

private theorem mod_lt_of_not_dvd (e t : ℕ) (h : ¬ (e + 1) ∣ (e + t + 2)) : t % (e + 1) < e := by
  have hlt : t % (e + 1) < e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  have hne : t % (e + 1) ≠ e := fun h' => h ((dvd_iff_mod e t).2 h')
  omega

end Semantics

/-! ## 2. Exact Isomorphism `M_prim11_ZH ≅ Keep14Core` and `Keep13` Boundary Obstruction -/

section MirrorBisim
variable {k : ℕ}

def mirrorMove (e : Fin k ≃ Fin k) (m : Move k) : Move k :=
  (m.1, !m.2.1, e m.2.2)

def mirrorRow (e : Fin k ≃ Fin k) (r : Row k) : Row k :=
  (r.1.map (mirrorMove e), r.2.map (mirrorMove e))

def reflectConfig (e : Fin k ≃ Fin k) (c : Config k) : Config k :=
  (e c.1, fun i => c.2 (-i))

theorem step_mirror {M₁ M₂ : Machine k} (e : Fin k ≃ Fin k)
    (hrow : ∀ s : Fin k, M₂ (e s) = mirrorRow e (M₁ s))
    (c : Config k) :
    step M₂ (reflectConfig e c) = (step M₁ c).map (reflectConfig e) := by
  rcases c with ⟨s, t⟩
  unfold step reflectConfig
  simp only [neg_zero, hrow s, mirrorRow]
  have hcond :
      (if t 0 then (M₁ s).2.map (mirrorMove e) else (M₁ s).1.map (mirrorMove e)) =
      (if t 0 then (M₁ s).2 else (M₁ s).1).map (mirrorMove e) := by
    cases t 0 <;> rfl
  rw [hcond, Option.map_map, Option.map_map]
  apply congrArg (fun f => Option.map f (if t 0 then (M₁ s).2 else (M₁ s).1))
  funext ⟨bit, right, q⟩
  cases right <;> apply Prod.ext
  · rfl
  · funext i
    simp only [Function.comp_apply, mirrorMove, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    have hneg : -(i + 1) = -i + -1 := by omega
    have hzero : (i + 1 = 0) ↔ (-i + -1 = 0) := by omega
    by_cases h : i + 1 = 0
    · simp [h, hzero.mp h]
    · simp [h, mt hzero.mpr h, hneg]
  · rfl
  · funext i
    simp only [Function.comp_apply, mirrorMove, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hneg : -(i + -1) = -i + 1 := by omega
    have hzero : (i + -1 = 0) ↔ (-i + 1 = 0) := by omega
    by_cases h : i + -1 = 0
    · simp [h, hzero.mp h]
    · simp [h, mt hzero.mpr h, hneg]

theorem run_mirror {M₁ M₂ : Machine k} (e : Fin k ≃ Fin k)
    (hrow : ∀ s : Fin k, M₂ (e s) = mirrorRow e (M₁ s))
    (c : Config k) (t : ℕ) :
    run M₂ (reflectConfig e c) t = (run M₁ c t).map (reflectConfig e) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run M₂ (reflectConfig e c) t).bind (step M₂) =
      ((run M₁ c t).bind (step M₁)).map (reflectConfig e)
    rw [ih]
    cases run M₁ c t with
    | none => rfl
    | some d =>
      exact step_mirror e hrow d

end MirrorBisim

/--
`M_prim11_ZH` (states `0..10`, plus halt port `11`), from public Apache-2.0
`CGandGameEngineLearner/goldbach-proofs` PR #10822.
-/
def M_prim11_ZH : Machine 12 := fun s =>
  match s.val with
  | 0  => (some (false, false, ⟨8,  by decide⟩), some (true,  false, ⟨0,  by decide⟩)) -- 0L8  1L0
  | 1  => (some (false, true,  ⟨2,  by decide⟩), some (true,  false, ⟨7,  by decide⟩)) -- 0R2  1L7
  | 2  => (some (true,  true,  ⟨2,  by decide⟩), some (false, true,  ⟨3,  by decide⟩)) -- 1R2  0R3
  | 3  => (some (true,  true,  ⟨4,  by decide⟩), some (true,  true,  ⟨3,  by decide⟩)) -- 1R4  1R3
  | 4  => (some (false, false, ⟨0,  by decide⟩), some (false, false, ⟨5,  by decide⟩)) -- 0L0  0L5
  | 5  => (some (true,  false, ⟨6,  by decide⟩), some (true,  false, ⟨5,  by decide⟩)) -- 1L6  1L5
  | 6  => (some (true,  true,  ⟨1,  by decide⟩), some (false, false, ⟨6,  by decide⟩)) -- 1R1  0L6
  | 7  => (some (false, true,  ⟨1,  by decide⟩), some (false, false, ⟨7,  by decide⟩)) -- 0R1  0L7
  | 8  => (some (true,  true,  ⟨10, by decide⟩), some (true,  false, ⟨9,  by decide⟩)) -- 1R10 1L9
  | 9  => (some (false, false, ⟨7,  by decide⟩), some (false, false, ⟨9,  by decide⟩)) -- 0L7  0L9
  | 10 => (some (true,  false, ⟨10, by decide⟩), some (true,  false, ⟨11, by decide⟩)) -- 1L10 1L11
  | _  => (none, none)                                                                 -- 11: halt port

-- Named states of `Keep14Core` (11 active states A,B,D,F,G,H,I,K,L,M,N + port P):
private abbrev kcA : Fin 12 := ⟨0,  by decide⟩
private abbrev kcB : Fin 12 := ⟨1,  by decide⟩
private abbrev kcD : Fin 12 := ⟨2,  by decide⟩
private abbrev kcF : Fin 12 := ⟨3,  by decide⟩
private abbrev kcG : Fin 12 := ⟨4,  by decide⟩
private abbrev kcH : Fin 12 := ⟨5,  by decide⟩
private abbrev kcI : Fin 12 := ⟨6,  by decide⟩
private abbrev kcK : Fin 12 := ⟨7,  by decide⟩
private abbrev kcL : Fin 12 := ⟨8,  by decide⟩
private abbrev kcM : Fin 12 := ⟨9,  by decide⟩
private abbrev kcN : Fin 12 := ⟨10, by decide⟩
private abbrev kcP : Fin 12 := ⟨11, by decide⟩

/--
`Keep14Core`: the 11-state inner primality core of `Keep14` (`Goldbach18/tables.json`,
Apache-2.0) with `M1 = 1RB` (before splitting `M1` through halt-guard state `C`),
plus exit port `P`.
-/
def Keep14Core : Machine 12 := fun s =>
  match s.val with
  | 0  => (some (false, true,  kcK), some (true,  true,  kcA)) -- A: 0RK 1RA
  | 1  => (some (false, false, kcM), some (false, true,  kcB)) -- B: 0LM 0RB
  | 2  => (some (true,  true,  kcD), some (true,  true,  kcP)) -- D: 1RD 1RP
  | 3  => (some (true,  false, kcM), some (false, true,  kcF)) -- F: 1LM 0RF
  | 4  => (some (true,  false, kcG), some (false, false, kcH)) -- G: 1LG 0LH
  | 5  => (some (true,  false, kcI), some (true,  false, kcH)) -- H: 1LI 1LH
  | 6  => (some (false, true,  kcA), some (false, true,  kcL)) -- I: 0RA 0RL
  | 7  => (some (true,  false, kcD), some (true,  true,  kcN)) -- K: 1LD 1RN
  | 8  => (some (true,  true,  kcF), some (true,  true,  kcL)) -- L: 1RF 1RL
  | 9  => (some (false, false, kcG), some (true,  true,  kcB)) -- M: 0LG 1RB
  | 10 => (some (false, true,  kcB), some (false, true,  kcN)) -- N: 0RB 0RN
  | _  => (none, none)                                         -- P: exit port

/-- Explicit state bijection `0↦A, 1↦M, 2↦G, 3↦H, 4↦I, 5↦L, 6↦F, 7↦B, 8↦K, 9↦N, 10↦D, 11↦P`. -/
def stateIso : Fin 12 ≃ Fin 12 where
  toFun s := match s.val with
    | 0  => kcA | 1  => kcM | 2  => kcG | 3  => kcH
    | 4  => kcI | 5  => kcL | 6  => kcF | 7  => kcB
    | 8  => kcK | 9  => kcN | 10 => kcD | _  => kcP
  invFun s := match s.val with
    | 0  => ⟨0,  by decide⟩ | 1  => ⟨7,  by decide⟩ | 2  => ⟨10, by decide⟩ | 3  => ⟨6,  by decide⟩
    | 4  => ⟨2,  by decide⟩ | 5  => ⟨3,  by decide⟩ | 6  => ⟨4,  by decide⟩ | 7  => ⟨8,  by decide⟩
    | 8  => ⟨5,  by decide⟩ | 9  => ⟨1,  by decide⟩ | 10 => ⟨9,  by decide⟩ | _  => ⟨11, by decide⟩
  left_inv s := by fin_cases s <;> rfl
  right_inv s := by fin_cases s <;> rfl

/-- Configuration isomorphism: apply `stateIso` to state and reflect the integer tape `i ↦ -i`. -/
def isoConfig (c : Config 12) : Config 12 := reflectConfig stateIso c

theorem keep14Core_eq_mirror (s : Fin 12) :
    Keep14Core (stateIso s) = mirrorRow stateIso (M_prim11_ZH s) := by
  fin_cases s <;> rfl

/-- Exact 1-step bisimulation: `M_prim11_ZH` is literally the L↔R mirror of `Keep14Core`. -/
theorem m_prim11_zh_step_bisim (c : Config 12) :
    step Keep14Core (isoConfig c) = (step M_prim11_ZH c).map isoConfig :=
  step_mirror stateIso keep14Core_eq_mirror c

/-- Exact multi-step bisimulation lifted to `run`. -/
theorem m_prim11_zh_run_bisim (c : Config 12) (t : ℕ) :
    run Keep14Core (isoConfig c) t = (run M_prim11_ZH c t).map isoConfig :=
  run_mirror stateIso keep14Core_eq_mirror c t

/-! ### `Keep13` Boundary Obstruction (without 14th halt-guard state `C`) -/

private abbrev k13A : Fin 13 := ⟨0,  by decide⟩
private abbrev k13B : Fin 13 := ⟨1,  by decide⟩
private abbrev k13D : Fin 13 := ⟨2,  by decide⟩
private abbrev k13F : Fin 13 := ⟨3,  by decide⟩
private abbrev k13G : Fin 13 := ⟨4,  by decide⟩
private abbrev k13H : Fin 13 := ⟨5,  by decide⟩
private abbrev k13I : Fin 13 := ⟨6,  by decide⟩
private abbrev k13K : Fin 13 := ⟨7,  by decide⟩
private abbrev k13L : Fin 13 := ⟨8,  by decide⟩
private abbrev k13M : Fin 13 := ⟨9,  by decide⟩
private abbrev k13N : Fin 13 := ⟨10, by decide⟩
private abbrev k13P : Fin 13 := ⟨11, by decide⟩
def k13O : Fin 13 := ⟨12, by decide⟩

/--
`Keep13`: adding Goldbach entry state `O` (`O1 = 0RM`) directly to mirrored `M_prim11_ZH`
(`M1 = 1RB`, without adding halt-guard state `C`), parameterized over arbitrary `O0, P0, P1`.
-/
def Keep13 (fO0 fP0 fP1 : Option (Move 13)) : Machine 13 := fun s =>
  match s.val with
  | 0  => (some (false, true,  k13K), some (true,  true,  k13A)) -- A: 0RK 1RA
  | 1  => (some (false, false, k13M), some (false, true,  k13B)) -- B: 0LM 0RB
  | 2  => (some (true,  true,  k13D), some (true,  true,  k13P)) -- D: 1RD 1RP
  | 3  => (some (true,  false, k13M), some (false, true,  k13F)) -- F: 1LM 0RF
  | 4  => (some (true,  false, k13G), some (false, false, k13H)) -- G: 1LG 0LH
  | 5  => (some (true,  false, k13I), some (true,  false, k13H)) -- H: 1LI 1LH
  | 6  => (some (false, true,  k13A), some (false, true,  k13L)) -- I: 0RA 0RL
  | 7  => (some (true,  false, k13D), some (true,  true,  k13N)) -- K: 1LD 1RN
  | 8  => (some (true,  true,  k13F), some (true,  true,  k13L)) -- L: 1RF 1RL
  | 9  => (some (false, false, k13G), some (true,  true,  k13B)) -- M: 0LG 1RB
  | 10 => (some (false, true,  k13B), some (false, true,  k13N)) -- N: 0RB 0RN
  | 11 => (fP0, fP1)                                             -- P: free
  | _  => (fO0, some (false, true, k13M))                        -- O: ??? 0RM

def keep13_tapeM (q : ℕ) : Tape 13 :=
  R k13M [false, false] (true :: false :: one (q + 1) [false])

def keep13_tapeB (q : ℕ) : Tape 13 :=
  R k13B [true, false, false] (false :: one (q + 1) [false])

def keep13_cM (q : ℕ) : Config 13 := view (keep13_tapeM q)
def keep13_cB (q : ℕ) : Config 13 := view (keep13_tapeB q)

private theorem keep13_iter_even (fO0 fP0 fP1 : Option (Move 13)) (q k : ℕ) :
    iterate (Keep13 fO0 fP0 fP1) (keep13_tapeM q) (2 * k) = some (keep13_tapeM q) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2 : iterate (Keep13 fO0 fP0 fP1) (keep13_tapeM q) 2 = some (keep13_tapeM q) := rfl
    have heq : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [heq]
    exact Go.plus ih h2

private theorem keep13_iter_odd (fO0 fP0 fP1 : Option (Move 13)) (q k : ℕ) :
    iterate (Keep13 fO0 fP0 fP1) (keep13_tapeM q) (2 * k + 1) = some (keep13_tapeB q) := by
  have h1 : Go (Keep13 fO0 fP0 fP1) 1 (keep13_tapeM q) (keep13_tapeB q) := rfl
  exact Go.plus (keep13_iter_even fO0 fP0 fP1 q k) h1

/-- `Keep13` loops at `M@1` on every odd step `2k + 1` from `pair k13O 1 q`. -/
theorem keep13_boundary_loop_odd (fO0 fP0 fP1 : Option (Move 13)) (q k : ℕ) :
    run (Keep13 fO0 fP0 fP1) (pair k13O 1 q) (2 * k + 1) = some (keep13_cM q) := by
  have h0 : Go (Keep13 fO0 fP0 fP1) 1 (pairTape k13O 1 q [] []) (keep13_tapeM q) := rfl
  have hg : Go (Keep13 fO0 fP0 fP1) (1 + 2 * k) (pairTape k13O 1 q [] []) (keep13_tapeM q) :=
    h0.plus (keep13_iter_even fO0 fP0 fP1 q k)
  rw [Nat.add_comm 1 (2 * k)] at hg
  have hr := iterate_sound hg
  rw [view_pairTape allZero_nil allZero_nil] at hr
  exact hr

/-- `Keep13` loops at `B@2` on every even step `2k + 2` from `pair k13O 1 q`. -/
theorem keep13_boundary_loop_even (fO0 fP0 fP1 : Option (Move 13)) (q k : ℕ) :
    run (Keep13 fO0 fP0 fP1) (pair k13O 1 q) (2 * k + 2) = some (keep13_cB q) := by
  have h0 : Go (Keep13 fO0 fP0 fP1) 1 (pairTape k13O 1 q [] []) (keep13_tapeM q) := rfl
  have hg : Go (Keep13 fO0 fP0 fP1) (1 + (2 * k + 1)) (pairTape k13O 1 q [] []) (keep13_tapeB q) :=
    h0.plus (keep13_iter_odd fO0 fP0 fP1 q k)
  have heq : 1 + (2 * k + 1) = 2 * k + 2 := by omega
  rw [heq] at hg
  have hr := iterate_sound hg
  rw [view_pairTape allZero_nil allZero_nil] at hr
  exact hr

/--
Obstruction: without adding halt-guard state `C` (which recovers `Keep14`), `Keep13`
never reaches any halting configuration from `pair k13O 1 q` for any `q : ℕ` or any
completion `(fO0, fP0, fP1)`.
-/
theorem keep13_boundary_never_halts (fO0 fP0 fP1 : Option (Move 13)) (q : ℕ)
    (d : Config 13) (hreach : reaches (Keep13 fO0 fP0 fP1) (pair k13O 1 q) d) :
    step (Keep13 fO0 fP0 fP1) d ≠ none := by
  obtain ⟨t, ht, hrun⟩ := hreach
  rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have heq : (k + 1) + (k + 1) = 2 * k + 2 := by omega
    rw [heq, keep13_boundary_loop_even fO0 fP0 fP1 q k] at hrun
    cases hrun
    have h1 : Go (Keep13 fO0 fP0 fP1) 1 (keep13_tapeB q) (keep13_tapeM q) := rfl
    have hstep : step (Keep13 fO0 fP0 fP1) (keep13_cB q) = some (keep13_cM q) :=
      iterate_sound h1
    rw [hstep]
    exact Option.some_ne_none _
  · rw [keep13_boundary_loop_odd fO0 fP0 fP1 q k] at hrun
    cases hrun
    have h1 : Go (Keep13 fO0 fP0 fP1) 1 (keep13_tapeM q) (keep13_tapeB q) := rfl
    have hstep : step (Keep13 fO0 fP0 fP1) (keep13_cM q) = some (keep13_cB q) :=
      iterate_sound h1
    rw [hstep]
    exact Option.some_ne_none _

/-! ## 3. Parameterized `f13m1c1_b3e` (`bk : Bool`, `f : Free9`) -/

/-- The 9 arbitrary free non-halt transitions of `f13m1c1_b3e`. -/
structure Free9 where
  fO0 : Option (Move 18)
  fP1 : Option (Move 18)
  fE0 : Option (Move 18)
  fJ0 : Option (Move 18)
  fJ1 : Option (Move 18)
  fQ0 : Option (Move 18)
  fQ1 : Option (Move 18)
  fR0 : Option (Move 18)
  fR1 : Option (Move 18)

def sA : Fin 18 := ⟨0,  by decide⟩
def sB : Fin 18 := ⟨1,  by decide⟩
def sC : Fin 18 := ⟨2,  by decide⟩
def sD : Fin 18 := ⟨3,  by decide⟩
def sE : Fin 18 := ⟨4,  by decide⟩
def sF : Fin 18 := ⟨5,  by decide⟩
def sG : Fin 18 := ⟨6,  by decide⟩
def sH : Fin 18 := ⟨7,  by decide⟩
def sI : Fin 18 := ⟨8,  by decide⟩
def sJ : Fin 18 := ⟨9,  by decide⟩
def sK : Fin 18 := ⟨10, by decide⟩
def sL : Fin 18 := ⟨11, by decide⟩
def sM : Fin 18 := ⟨12, by decide⟩
def sN : Fin 18 := ⟨13, by decide⟩
def sO : Fin 18 := ⟨14, by decide⟩
def sP : Fin 18 := ⟨15, by decide⟩
def sQ : Fin 18 := ⟨16, by decide⟩
def sR : Fin 18 := ⟨17, by decide⟩

/--
Parameterized 18-state machine `f13m1c1_b3e bk f`:
- 13-state `f13m1c1` core (`pol_11`, `M1 = 0RC`, `C1 = 1LK`, `K1 = bk RP`):
  `bk = true` yields 100% clean-tape exits; `bk = false` yields single-hole exits.
- Unique 3-cell boundary gadget `b3e`: `C0 = 1RD`, `D0 = ---`, `D1 = 1LE`, `E1 = 0LB`.
- All 9 remaining transitions (`O0, P1, E0, J0, J1, Q0, Q1, R0, R1`) are arbitrary via `f : Free9`.
-/
def f13m1c1_b3e (bk : Bool) (f : Free9) : Machine 18 := fun s =>
  match s.val with
  | 0  => (some (true,  true,  sA), some (true,  true,  sK)) -- A: 1RA 1RK
  | 1  => (some (false, false, sM), some (false, true,  sB)) -- B: 0LM 0RB
  | 2  => (some (true,  true,  sD), some (true,  false, sK)) -- C: 1RD 1LK
  | 3  => (none,                    some (true,  false, sE)) -- D: --- 1LE
  | 4  => (f.fE0,                   some (false, false, sB)) -- E: ??? 0LB
  | 5  => (some (false, true,  sF), some (true,  false, sM)) -- F: 0RF 1LM
  | 6  => (some (false, false, sG), some (true,  false, sH)) -- G: 0LG 1LH
  | 7  => (some (false, false, sH), some (false, false, sI)) -- H: 0LH 0LI
  | 8  => (some (false, true,  sA), some (true,  true,  sL)) -- I: 0RA 1RL
  | 9  => (f.fJ0,                   f.fJ1)                   -- J: ??? ???
  | 10 => (some (true,  true,  sN), some (bk,    true,  sP)) -- K: 1RN bkRP
  | 11 => (some (false, true,  sL), some (true,  true,  sF)) -- L: 0RL 1RF
  | 12 => (some (true,  false, sG), some (false, true,  sC)) -- M: 1LG 0RC
  | 13 => (some (false, true,  sN), some (false, true,  sB)) -- N: 0RN 0RB
  | 14 => (f.fO0,                   some (true,  true,  sM)) -- O: ??? 1RM
  | 15 => (some (false, true,  sO), f.fP1)                   -- P: 0RO ???
  | 16 => (f.fQ0,                   f.fQ1)                   -- Q: ??? ???
  | _  => (f.fR0,                   f.fR1)                   -- R: ??? ???

/-! ### 3A. Universal 8-Step Boundary & Halt Theorems -/

theorem f13m1c1_b3e_boundary_go (bk : Bool) (f : Free9) (q : ℕ) :
    Go (f13m1c1_b3e bk f) 8 (pairTape sO 1 q [] []) (outputTape sD (q + 1) [false, false] []) := by
  let Rq := one q [false]
  have h1 : Go (f13m1c1_b3e bk f) 1
      (R sO [false] (true :: true :: false :: true :: Rq))
      (R sM [true, false] (true :: false :: true :: Rq)) := rfl
  have h2 : Go (f13m1c1_b3e bk f) 1
      (R sM [true, false] (true :: false :: true :: Rq))
      (R sC [false, true, false] (false :: true :: Rq)) := rfl
  have h3 : Go (f13m1c1_b3e bk f) 1
      (R sC [false, true, false] (false :: true :: Rq))
      (R sD [true, false, true, false] (true :: Rq)) := rfl
  have h4 : Go (f13m1c1_b3e bk f) 1
      (R sD [true, false, true, false] (true :: Rq))
      (L sE [true, false, true, false] (true :: Rq)) := rfl
  have h5 : Go (f13m1c1_b3e bk f) 1
      (L sE [true, false, true, false] (true :: Rq))
      (L sB [false, true, false] (false :: true :: Rq)) := rfl
  have h6 : Go (f13m1c1_b3e bk f) 1
      (L sB [false, true, false] (false :: true :: Rq))
      (L sM [true, false] (false :: false :: true :: Rq)) := rfl
  have h7 : Go (f13m1c1_b3e bk f) 1
      (L sM [true, false] (false :: false :: true :: Rq))
      (R sC [false, false] (false :: false :: true :: Rq)) := rfl
  have h8 : Go (f13m1c1_b3e bk f) 1
      (R sC [false, false] (false :: false :: true :: Rq))
      (R sD [true, false, false] (false :: true :: Rq)) := rfl
  exact ((((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7).plus h8

/-- Exact 8-step boundary theorem for `f13m1c1_b3e bk f`, for all `bk`, `f : Free9`, and `q ≥ 2`. -/
theorem f13m1c1_b3e_boundary_run (bk : Bool) (f : Free9) (q : ℕ) (_hq : 2 ≤ q) :
    run (f13m1c1_b3e bk f) (pair sO 1 q) 8 = some (output sD (q + 1)) := by
  have h := iterate_sound (f13m1c1_b3e_boundary_go bk f q)
  rw [view_pairTape allZero_nil allZero_nil,
      view_outputTape (allZero_cons (allZero_cons allZero_nil)) allZero_nil] at h
  exact h

/-- `reaches` form of the boundary theorem for `f13m1c1_b3e bk f`. -/
theorem f13m1c1_b3e_boundary (bk : Bool) (f : Free9) (q : ℕ) (hq : 2 ≤ q) :
    reaches (f13m1c1_b3e bk f) (pair sO 1 q) (output sD (q + 1)) :=
  ⟨8, by decide, f13m1c1_b3e_boundary_run bk f q hq⟩

/-- Universal halt theorem for `f13m1c1_b3e bk f`: `step M (output sD n) = none`. -/
theorem f13m1c1_b3e_halt (bk : Bool) (f : Free9) (n : ℕ) :
    step (f13m1c1_b3e bk f) (output sD n) = none :=
  output_halt rfl n

/-! ### 3B. Universal Downward Trial-Division Primality Core for `f13m1c1` -/

/--
Abstract 13-state `f13m1c1` primality core (`pol_11`, `M1 = 0RC`, `C1 = 1LK`, `K1 = bk RP`),
fixing only the 23 core transitions (independent of `C0, O0, P1` and all other states).
-/
structure F13Core {k : ℕ} (M : Machine k) where
  bk : Bool
  qA : Fin k
  qB : Fin k
  qC : Fin k
  qF : Fin k
  qG : Fin k
  qH : Fin k
  qI : Fin k
  qK : Fin k
  qL : Fin k
  qM : Fin k
  qN : Fin k
  qO : Fin k
  qP : Fin k
  cA0 : act M qA false = some (true,  true,  qA)
  cA1 : act M qA true  = some (true,  true,  qK)
  cB0 : act M qB false = some (false, false, qM)
  cB1 : act M qB true  = some (false, true,  qB)
  cC1 : act M qC true  = some (true,  false, qK)
  cF0 : act M qF false = some (false, true,  qF)
  cF1 : act M qF true  = some (true,  false, qM)
  cG0 : act M qG false = some (false, false, qG)
  cG1 : act M qG true  = some (true,  false, qH)
  cH0 : act M qH false = some (false, false, qH)
  cH1 : act M qH true  = some (false, false, qI)
  cI0 : act M qI false = some (false, true,  qA)
  cI1 : act M qI true  = some (true,  true,  qL)
  cK0 : act M qK false = some (true,  true,  qN)
  cK1 : act M qK true  = some (bk,    true,  qP)
  cL0 : act M qL false = some (false, true,  qL)
  cL1 : act M qL true  = some (true,  true,  qF)
  cM0 : act M qM false = some (true,  false, qG)
  cM1 : act M qM true  = some (false, true,  qC)
  cN0 : act M qN false = some (false, true,  qN)
  cN1 : act M qN true  = some (false, true,  qB)
  cO1 : act M qO true  = some (true,  true,  qM)
  cP0 : act M qP false = some (false, true,  qO)

namespace F13Core
variable {k : ℕ} {M : Machine k} (c : F13Core M)

def ctr (a b : ℕ) (r : Bits) : Bits := zero b (true :: one a (false :: r))
def passR (a b s : ℕ) (r : Bits) : Bits := zero s (true :: ctr a b r)
def entryCfg (b : ℕ) (l r : Bits) : Tape k := R c.qO (false :: l) (one (b + 3) (false :: r))
def roundCfg (a b t : ℕ) (l r : Bits) : Tape k :=
  L c.qB (false :: zero (a + b + 1) (true :: one (t + 1) (false :: l))) r
def passCfg (a b s t : ℕ) (l r : Bits) : Tape k := L c.qI (one t (false :: l)) (passR a b s r)
def exitCfg (a s : ℕ) (l r : Bits) : Tape k :=
  R c.qK (one (s + 1) (false :: l)) (true :: one a (false :: r))
def atP (a s : ℕ) (l r : Bits) : Tape k :=
  R c.qP (c.bk :: one (s + 1) (false :: l)) (one a (false :: r))

/-- Entry into the first downward round via `O1 -> M1 -> C1 -> K0 -> N1 -> B1^b`. -/
theorem entry_run (b : ℕ) (l r : Bits) :
    Run1 M (c.entryCfg b l r) (c.roundCfg 0 b 0 l r) := by
  have h1 := Go.stepR c.cO1 (false :: l) (true :: true :: one b (false :: r))
  have h2 := Go.stepR c.cM1 (true :: false :: l) (true :: one b (false :: r))
  have h3 := Go.stepRL c.cC1 false (true :: false :: l) (one b (false :: r))
  have h4 := Go.stepR c.cK0 (true :: false :: l) (true :: one b (false :: r))
  have h5 := Go.stepR c.cN1 (true :: true :: false :: l) (one b (false :: r))
  have h6 := Go.sweepR c.cB1 b (false :: true :: true :: false :: l) (false :: r)
  have h := ((((h1.plus h2).plus h3).plus h4).plus h5).plus h6
  rw [rep_push] at h
  refine ⟨1 + 1 + 1 + 1 + 1 + b, by omega, ?_⟩
  unfold entryCfg roundCfg
  rw [Nat.zero_add]
  exact h

theorem round_setup (a b t : ℕ) (l r : Bits) :
    Run M (c.roundCfg a b t l r) (c.passCfg 0 (a + b) 1 t l r) := by
  let L0 := true :: one (t + 1) (false :: l)
  have h1 := Go.stepL c.cB0 (false :: zero (a + b) L0) r
  have h2 := Go.stepL c.cM0 (zero (a + b) L0) (false :: r)
  have h3 := Go.sweepL c.cG0 (a + b) L0 (true :: false :: r)
  have h4 := Go.stepL c.cG1 (one (t + 1) (false :: l)) (zero (a + b) (true :: false :: r))
  have h5 := Go.stepL c.cH1 (one t (false :: l)) (true :: zero (a + b) (true :: false :: r))
  exact Run.ofGo ((((h1.plus h2).plus h3).plus h4).plus h5)

theorem pass_step (a b s t : ℕ) (l r : Bits) :
    Run M (c.passCfg a (b + 1) s (t + 1) l r) (c.passCfg (a + 1) b (s + 1) t l r) := by
  let Lt := one t (false :: l)
  let Rtail := one a (false :: r)
  have h1 := Go.stepR c.cI1 Lt (passR a (b + 1) s r)
  have h2 := Go.sweepR c.cL0 s (true :: Lt) (true :: ctr a (b + 1) r)
  have h3 := Go.stepR c.cL1 (zero s (true :: Lt)) (ctr a (b + 1) r)
  have h4 := Go.sweepR c.cF0 (b + 1) (true :: zero s (true :: Lt)) (true :: Rtail)
  have h5 := Go.stepL c.cF1 (false :: zero b (true :: zero s (true :: Lt))) Rtail
  have h6 := Go.stepL c.cM0 (zero b (true :: zero s (true :: Lt))) (true :: Rtail)
  have h7 := Go.sweepL c.cG0 b (true :: zero s (true :: Lt)) (true :: true :: Rtail)
  have h8 := Go.stepL c.cG1 (zero s (true :: Lt)) (ctr (a + 1) b r)
  have h9 := Go.sweepL c.cH0 s (true :: Lt) (true :: ctr (a + 1) b r)
  have h10 := Go.stepL c.cH1 Lt (passR (a + 1) b s r)
  exact Run.ofGo (((((((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7).plus h8).plus h9).plus h10)

/-- Wrap-around step via the 4-step `M1 -> C1 -> K0 -> N1` detour. -/
theorem pass_wrap (a s t : ℕ) (l r : Bits) :
    Run M (c.passCfg a 0 s (t + 1) l r) (c.passCfg 0 a (s + 1) t l r) := by
  let Lt := one t (false :: l)
  let Lmid := zero s (true :: Lt)
  let Rtail := one a (false :: r)
  have h1  := Go.stepR c.cI1 Lt (passR a 0 s r)
  have h2  := Go.sweepR c.cL0 s (true :: Lt) (true :: true :: Rtail)
  have h3  := Go.stepR c.cL1 Lmid (true :: Rtail)
  have h4  := Go.stepL c.cF1 (true :: Lmid) Rtail
  have h5  := Go.stepR c.cM1 Lmid (true :: Rtail)
  have h6  := Go.stepRL c.cC1 false Lmid Rtail
  have h7  := Go.stepR c.cK0 Lmid (true :: Rtail)
  have h8  := Go.stepR c.cN1 (true :: Lmid) Rtail
  have h9  := Go.sweepR c.cB1 a (false :: true :: Lmid) (false :: r)
  rw [rep_push] at h9
  have h10 := Go.stepL c.cB0 (false :: zero a (true :: Lmid)) r
  have h11 := Go.stepL c.cM0 (zero a (true :: Lmid)) (false :: r)
  have h12 := Go.sweepL c.cG0 a (true :: Lmid) (true :: false :: r)
  have h13 := Go.stepL c.cG1 Lmid (ctr 0 a r)
  have h14 := Go.sweepL c.cH0 s (true :: Lt) (true :: ctr 0 a r)
  have h15 := Go.stepL c.cH1 Lt (passR 0 a s r)
  exact Run.ofGo ((((((((((((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7).plus h8).plus h9).plus h10).plus h11).plus h12).plus h13).plus h14).plus h15)

theorem passes (e s : ℕ) (l r : Bits) (m : ℕ) : ∀ t,
    Run M (c.passCfg 0 e s (t + m) l r)
      (c.passCfg (m % (e + 1)) (e - m % (e + 1)) (s + m) t l r) := by
  induction m with
  | zero => intro t; exact Run.eq (by simp)
  | succ m ih =>
    intro t
    have ht : t + (m + 1) = t + 1 + m := by omega
    rw [ht]
    refine (ih (t + 1)).trans ?_
    have hlt : m % (e + 1) < e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    rcases Nat.lt_or_ge (m % (e + 1)) e with h | h
    · have hb : e - m % (e + 1) = (e - m % (e + 1) - 1) + 1 := by omega
      have hm : (m + 1) % (e + 1) = m % (e + 1) + 1 := succ_mod_lt (by omega)
      have e1 : e - (m % (e + 1) + 1) = e - m % (e + 1) - 1 := by omega
      rw [hm, e1, hb]
      exact c.pass_step (m % (e + 1)) (e - m % (e + 1) - 1) (s + m) t l r
    · have he : m % (e + 1) = e := by omega
      have hm : (m + 1) % (e + 1) = 0 := succ_mod_eq (by omega)
      rw [hm, he, Nat.sub_self, Nat.sub_zero]
      exact c.pass_wrap e (s + m) t l r

theorem end_exit (a s : ℕ) (l r : Bits) :
    Run M (c.passCfg a 0 s 0 l r) (c.exitCfg a s l r) := by
  have h1 := Go.stepR c.cI0 l (passR a 0 s r)
  have h2 := Go.sweepR c.cA0 s (false :: l) (true :: true :: one a (false :: r))
  have h3 := Go.stepR c.cA1 (one s (false :: l)) (true :: one a (false :: r))
  exact Run.ofGo ((h1.plus h2).plus h3)

theorem end_next (a b s : ℕ) (l r : Bits) :
    Run M (c.passCfg a (b + 1) s 0 l r) (c.roundCfg a b s l r) := by
  let Rtail := one a (false :: r)
  have h1 := Go.stepR c.cI0 l (passR a (b + 1) s r)
  have h2 := Go.sweepR c.cA0 s (false :: l) (true :: ctr a (b + 1) r)
  have h3 := Go.stepR c.cA1 (one s (false :: l)) (ctr a (b + 1) r)
  have h4 := Go.stepR c.cK0 (one (s + 1) (false :: l)) (zero b (true :: Rtail))
  have h5 := Go.sweepR c.cN0 b (true :: one (s + 1) (false :: l)) (true :: Rtail)
  have h6 := Go.stepR c.cN1 (zero b (true :: one (s + 1) (false :: l))) Rtail
  have h7 := Go.sweepR c.cB1 a (false :: zero b (true :: one (s + 1) (false :: l))) (false :: r)
  have h := (((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7
  rw [rep_push, rep_add, show a + 1 + b = a + b + 1 by omega] at h
  exact ⟨1 + s + 1 + 1 + b + 1 + a, h⟩

theorem round_exit (a b t : ℕ) (l r : Bits) (h : t % (a + b + 1) = a + b) :
    Run M (c.roundCfg a b t l r) (c.exitCfg (a + b) (t + 1) l r) := by
  refine (c.round_setup a b t l r).trans ?_
  have hp := c.passes (a + b) 1 l r t 0
  rw [Nat.zero_add, h, Nat.sub_self, Nat.add_comm 1 t] at hp
  exact hp.trans (c.end_exit (a + b) (t + 1) l r)

theorem round_next (a b t : ℕ) (l r : Bits) (h : t % (a + b + 1) < a + b) :
    Run M (c.roundCfg a b t l r)
      (c.roundCfg (t % (a + b + 1)) (a + b - t % (a + b + 1) - 1) (t + 1) l r) := by
  refine (c.round_setup a b t l r).trans ?_
  have hp := c.passes (a + b) 1 l r t 0
  have hb : a + b - t % (a + b + 1) = (a + b - t % (a + b + 1) - 1) + 1 := by omega
  rw [Nat.zero_add, hb, Nat.add_comm 1 t] at hp
  exact hp.trans (c.end_next _ _ _ l r)

theorem rounds (e : ℕ) : ∀ (a b t : ℕ) (l r : Bits), a + b = e →
    ∃ j, j ≤ e ∧ (j + 1) ∣ (e + t + 2) ∧ (∀ i, j < i → i ≤ e → ¬ (i + 1) ∣ (e + t + 2)) ∧
      Run M (c.roundCfg a b t l r) (c.exitCfg j (e + t + 1 - j) l r) := by
  induction e with
  | zero =>
    intro a b t l r hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    refine ⟨0, Nat.le_refl 0, Nat.one_dvd _, fun i h1 _ => absurd h1 (by omega), ?_⟩
    have h := c.round_exit 0 0 t l r (Nat.mod_one t)
    have hs : 0 + t + 1 - 0 = t + 1 := by omega
    rw [hs]; exact h
  | succ e ih =>
    intro a b t l r hab
    by_cases hd : (e + 1 + 1) ∣ (e + 1 + t + 2)
    · have hmod : t % (a + b + 1) = a + b := by rw [hab]; exact (dvd_iff_mod (e + 1) t).1 hd
      have h := c.round_exit a b t l r hmod
      rw [hab] at h
      refine ⟨e + 1, Nat.le_refl _, hd, fun i h1 h2 => absurd h1 (by omega), ?_⟩
      have hs : e + 1 + t + 1 - (e + 1) = t + 1 := by omega
      rw [hs]; exact h
    · have hlt : t % (a + b + 1) < a + b := by rw [hab]; exact mod_lt_of_not_dvd (e + 1) t hd
      have h := c.round_next a b t l r hlt
      rw [hab] at h hlt
      obtain ⟨j, hj, hjd, hmax, hrun⟩ :=
        ih (t % (e + 1 + 1)) (e + 1 - t % (e + 1 + 1) - 1) (t + 1) l r (by omega)
      have hm : e + (t + 1) + 2 = e + 1 + t + 2 := by omega
      have hs : e + (t + 1) + 1 - j = e + 1 + t + 1 - j := by omega
      rw [hm] at hjd hmax; rw [hs] at hrun
      refine ⟨j, by omega, hjd, ?_, h.trans hrun⟩
      intro i h1 h2
      rcases Nat.lt_or_ge i (e + 1) with h3 | h3
      · exact hmax i h1 (by omega)
      · have hi : i = e + 1 := by omega
        subst hi; exact hd

theorem toP (a s : ℕ) (l r : Bits) : Run M (c.exitCfg a s l r) (c.atP a s l r) :=
  Run.ofGo (Go.stepR c.cK1 _ _)

theorem fast (b : ℕ) (l r : Bits) :
    ∃ j, j ≤ b ∧ (j + 1) ∣ (b + 2) ∧ (∀ i, j < i → i ≤ b → ¬ (i + 1) ∣ (b + 2)) ∧
      Run1 M (c.entryCfg b l r) (c.atP j (b + 1 - j) l r) := by
  obtain ⟨j, hj, hd, hm, hr⟩ := c.rounds b 0 b 0 l r (Nat.zero_add b)
  exact ⟨j, hj, hd, hm, (c.entry_run b l r).trans_run (hr.trans (c.toP _ _ l r))⟩

theorem prime (b : ℕ) (hp : (b + 2).Prime) (l r : Bits) :
    Run1 M (c.entryCfg b l r)
      (R c.qO (false :: c.bk :: one (b + 2) (false :: l)) r) := by
  obtain ⟨j, hj, hd, _, hr⟩ := c.fast b l r
  have h1 : j + 1 = 1 ∨ j + 1 = b + 2 := (Nat.dvd_prime hp).1 hd
  have hj0 : j = 0 := by omega
  subst hj0
  rw [Nat.sub_zero] at hr
  exact hr.trans_run (Run.ofGo (Go.stepR c.cP0 _ _))

theorem compositeDivisor (b : ℕ) (hc : ¬ (b + 2).Prime) (l r : Bits) :
    ∃ j s, j + s = b ∧ j + 2 ≤ s ∧ (j + 2) ∣ (b + 2) ∧
      Run1 M (c.entryCfg b l r) (c.atP (j + 1) s l r) := by
  obtain ⟨i, hi, hd, hmax, hr⟩ := c.fast b l r
  have pos : 0 < i := by
    by_contra h
    apply hc
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun d hd_lt hd_dvd => ?_⟩
    have dn : d ≠ 0 := by
      rintro rfl
      have := Nat.eq_zero_of_zero_dvd hd_dvd; omega
    by_contra ne
    apply hmax (d - 1) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)]
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have le : (j + 2) * 2 ≤ b + 2 := by
    obtain ⟨m, hm⟩ := hd
    have hm2 : 2 ≤ m := by
      by_contra h
      interval_cases m <;> simp at hm
      omega
    exact le_trans (Nat.mul_le_mul_left (j + 2) hm2) hm.ge
  exact ⟨j, b + 1 - (j + 1), by omega, by omega, hd, hr⟩

/-- Double-prime exit tape at `qO`: `1^p bk 0 1^q bk 0 [0]` (100% clean `1^{p+1} 0 1^{q+1} 0 [0]` when `bk = true`). -/
def dpTape (p q : ℕ) : Tape k :=
  R c.qO (false :: c.bk :: one q (false :: c.bk :: one p [false])) []

/-- Left-composite exit tape at `qP`: `1^{s+1} bk [1] 1^j 0 1^{q+1} 0`. -/
def lcTape (j s q : ℕ) : Tape k :=
  R c.qP (c.bk :: one (s + 1) [false]) (true :: one j (false :: one (q + 1) [false]))

/-- Right-composite exit tape at `qP`: `1^p bk 0 1^{s+1} bk [1] 1^j 0`. -/
def rcTape (p j s : ℕ) : Tape k :=
  R c.qP (c.bk :: one (s + 1) (false :: c.bk :: one p [false])) (true :: one j [false])

theorem dp_exit {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    reaches M (pair c.qO p q) (view (c.dpTape p q)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hp.two_le
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hq.two_le
  have h1 := c.prime a hp [] (one (b + 3) [false])
  have h2 := c.prime b hq (c.bk :: one (a + 2) [false]) []
  have r := (h1.trans_run h2.run).reaches
  change reaches M (view (pairTape c.qO (a + 2) (b + 2) [] [])) _ at r
  rw [view_pairTape allZero_nil allZero_nil] at r
  exact r

theorem lc_exit {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hnp : ¬ p.Prime) :
    ∃ j s, j + s = p - 2 ∧ j + 2 ≤ s ∧ (j + 2) ∣ p ∧
      reaches M (pair c.qO p q) (view (c.lcTape j s q)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hq
  obtain ⟨j, s, he, hl, hdvd, hr⟩ := c.compositeDivisor a hnp [] (one (b + 3) [false])
  have r := hr.reaches
  change reaches M (view (pairTape c.qO (a + 2) (b + 2) [] [])) _ at r
  rw [view_pairTape allZero_nil allZero_nil] at r
  exact ⟨j, s, by omega, hl, hdvd, r⟩

theorem rc_exit {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) (hnq : ¬ q.Prime) :
    ∃ j s, j + s = q - 2 ∧ j + 2 ≤ s ∧ (j + 2) ∣ q ∧
      reaches M (pair c.qO p q) (view (c.rcTape p j s)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hp.two_le
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have h1 := c.prime a hp [] (one (b + 3) [false])
  obtain ⟨j, s, he, hl, hdvd, h2⟩ := c.compositeDivisor b hnq (c.bk :: one (a + 2) [false]) []
  have r := (h1.trans_run h2.run).reaches
  change reaches M (view (pairTape c.qO (a + 2) (b + 2) [] [])) _ at r
  rw [view_pairTape allZero_nil allZero_nil] at r
  exact ⟨j, s, by omega, hl, hdvd, r⟩

theorem pairRules_of_ports
    (hDP : ∀ p q : ℕ, p.Prime → q.Prime →
      reaches M (view (c.dpTape p q)) (pair c.qO (p + q) 2))
    (hLC : ∀ p q j s : ℕ, 2 ≤ p → 2 ≤ q → ¬ p.Prime → j + s = p - 2 → j + 2 ≤ s →
      reaches M (view (c.lcTape j s q)) (pair c.qO (p - 1) (q + 1)))
    (hRC : ∀ p q j s : ℕ, p.Prime → 2 ≤ q → ¬ q.Prime → j + s = q - 2 → j + 2 ≤ s →
      reaches M (view (c.rcTape p j s)) (pair c.qO (p - 1) (q + 1))) :
    pairRules M c.qO := by
  intro p q hp hq
  constructor
  · rintro ⟨hp', hq'⟩
    exact (c.dp_exit hp' hq').trans (hDP p q hp' hq')
  · intro hnot
    by_cases hp' : p.Prime
    · have hq' : ¬ q.Prime := fun hq' => hnot ⟨hp', hq'⟩
      obtain ⟨j, s, he, hl, _, hr⟩ := c.rc_exit hp' hq hq'
      exact hr.trans (hRC p q j s hp' hq hq' he hl)
    · obtain ⟨j, s, he, hl, _, hr⟩ := c.lc_exit hp hq hp'
      exact hr.trans (hLC p q j s hp hq hp' he hl)

end F13Core

/-- Instantiate `F13Core` on `f13m1c1_b3e bk f` for any `bk : Bool` and any `f : Free9`. -/
def f13m1c1_b3e_core (bk : Bool) (f : Free9) : F13Core (f13m1c1_b3e bk f) where
  bk := bk
  qA := sA; qB := sB; qC := sC; qF := sF; qG := sG; qH := sH; qI := sI
  qK := sK; qL := sL; qM := sM; qN := sN; qO := sO; qP := sP
  cA0 := rfl; cA1 := rfl; cB0 := rfl; cB1 := rfl; cC1 := rfl
  cF0 := rfl; cF1 := rfl; cG0 := rfl; cG1 := rfl; cH0 := rfl; cH1 := rfl
  cI0 := rfl; cI1 := rfl; cK0 := rfl; cK1 := rfl; cL0 := rfl; cL1 := rfl
  cM0 := rfl; cM1 := rfl; cN0 := rfl; cN1 := rfl; cO1 := rfl; cP0 := rfl

def f13_dpTape (bk : Bool) (p q : ℕ) : Tape 18 :=
  R sO (false :: bk :: one q (false :: bk :: one p [false])) []

def f13_lcTape (bk : Bool) (j s q : ℕ) : Tape 18 :=
  R sP (bk :: one (s + 1) [false]) (true :: one j (false :: one (q + 1) [false]))

def f13_rcTape (bk : Bool) (p j s : ℕ) : Tape 18 :=
  R sP (bk :: one (s + 1) (false :: bk :: one p [false])) (true :: one j [false])

/-- Universal double-prime exit of `f13m1c1_b3e bk f`, independent of all 9 free cells `f`. -/
theorem f13m1c1_b3e_dp_exit (bk : Bool) (f : Free9) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    reaches (f13m1c1_b3e bk f) (pair sO p q) (view (f13_dpTape bk p q)) :=
  (f13m1c1_b3e_core bk f).dp_exit hp hq

/-- Universal left-composite exit of `f13m1c1_b3e bk f`, independent of all 9 free cells `f`. -/
theorem f13m1c1_b3e_lc_exit (bk : Bool) (f : Free9) {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hnp : ¬ p.Prime) :
    ∃ j s, j + s = p - 2 ∧ j + 2 ≤ s ∧ (j + 2) ∣ p ∧
      reaches (f13m1c1_b3e bk f) (pair sO p q) (view (f13_lcTape bk j s q)) :=
  (f13m1c1_b3e_core bk f).lc_exit hp hq hnp

/-- Universal right-composite exit of `f13m1c1_b3e bk f`, independent of all 9 free cells `f`. -/
theorem f13m1c1_b3e_rc_exit (bk : Bool) (f : Free9) {p q : ℕ}
    (hp : p.Prime) (hq : 2 ≤ q) (hnq : ¬ q.Prime) :
    ∃ j s, j + s = q - 2 ∧ j + 2 ≤ s ∧ (j + 2) ∣ q ∧
      reaches (f13m1c1_b3e bk f) (pair sO p q) (view (f13_rcTape bk p j s)) :=
  (f13m1c1_b3e_core bk f).rc_exit hp hq hnq

/-- Port-reduction theorem: `pairRules` for `f13m1c1_b3e bk f` reduces to the 3 exit ports. -/
theorem f13m1c1_b3e_pairRules_of_ports (bk : Bool) (f : Free9)
    (hDP : ∀ p q : ℕ, p.Prime → q.Prime →
      reaches (f13m1c1_b3e bk f) (view (f13_dpTape bk p q)) (pair sO (p + q) 2))
    (hLC : ∀ p q j s : ℕ, 2 ≤ p → 2 ≤ q → ¬ p.Prime → j + s = p - 2 → j + 2 ≤ s →
      reaches (f13m1c1_b3e bk f) (view (f13_lcTape bk j s q)) (pair sO (p - 1) (q + 1)))
    (hRC : ∀ p q j s : ℕ, p.Prime → 2 ≤ q → ¬ q.Prime → j + s = q - 2 → j + 2 ≤ s →
      reaches (f13m1c1_b3e bk f) (view (f13_rcTape bk p j s)) (pair sO (p - 1) (q + 1))) :
    pairRules (f13m1c1_b3e bk f) sO :=
  (f13m1c1_b3e_core bk f).pairRules_of_ports hDP hLC hRC

/-! ## 4. Axiom Audit -/

#print axioms m_prim11_zh_step_bisim
#print axioms m_prim11_zh_run_bisim
#print axioms keep13_boundary_loop_odd
#print axioms keep13_boundary_loop_even
#print axioms keep13_boundary_never_halts
#print axioms f13m1c1_b3e_boundary_run
#print axioms f13m1c1_b3e_boundary
#print axioms f13m1c1_b3e_halt
#print axioms f13m1c1_b3e_dp_exit
#print axioms f13m1c1_b3e_lc_exit
#print axioms f13m1c1_b3e_rc_exit
#print axioms f13m1c1_b3e_pairRules_of_ports

end Goldbach18Arch
