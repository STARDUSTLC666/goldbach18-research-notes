import Mathlib

/-!
# NonInner9Cores.lean (Apache-2.0 Research Note)

Standalone, zero-`sorry`, zero-`native_decide` Lean 4.36.0 formalization of
**100% non-`Inner9`** binary Turing machine cores for `L-goldbach-tm-goldbach18-behavior-challenge`
(NOT a full 18-state solution; open research contribution):

## Credits & Attribution
- The two-hole shared-walk paradigm used in `K12_CYC` and `LF8_DIV` is inspired by `Kurepa18`
  in `google-deepmind/cryptids` (Apache-2.0, Daniel Veljjanoski / Alex Gu).
- Exact challenge semantics (`Config`, `Move`, `Row`, `Machine`, `step`, `run`, `blank`, `pair`,
  `output`, `reaches`, `pairRules`) match the frozen `TmGoldbach18BehaviorChallenge` specification byte-for-byte.

## Summary of Universally Formalized Results
1. **`LF8_DIV` (8-state, 14-active-cell, single-zero-safe Leapfrog divisibility core)**:
   - Parameterized over arbitrary exit transitions `fBE0, fBED0 : Option (Move 8)` and arbitrary
     outer half-tapes `l, r : Bits` (strictly single-zero-safe on both sides!).
   - `lf8_div_spec` / `lf8_div_guarded`: for ALL `d ≥ 2`, `p ≥ 2`, and ALL outer tapes `l, r`:
     * `d ∣ p → reaches (LF8_DIV fBE0 fBED0) (view (lf8_input d p l r)) (view (lf8_div_exit d p l r))`
       (tape `l 1^p 0 1^{d-1} 0 [BE_D:0] r`, or with explicit left guard `l0 0 1^p 0 1^{d-1} 0 [BE_D:0] r`)
     * `¬ d ∣ p → reaches (LF8_DIV fBE0 fBED0) (view (lf8_input d p l r)) (view (lf8_ndiv_exit d p l r))`
       (tape `l 1^p 0 1^{d-1-(p%d)} 0 1^{p%d} [BE:0] r`, exposing exact remainder `p % d`!).

2. **`K12_CYC` (12-state, 22-cell, zero-drift, single-zero-safe two-hole primality core)**:
   - Parameterized over arbitrary exit transitions `fX0, fH2b0 : Option (Move 12)` and arbitrary
     outer half-tapes `l, r : Bits`.
   - `k12_cyc_prime`, `k12_cyc_comp`, `k12_cyc_spec`: for ALL `p ≥ 2` and ALL outer tapes `l, r`:
     * `p.Prime` → reaches `H2b:0` on exact zero-drift tape `l 0 1^{p-1} 0 [H2b:0] r`
     * `¬ p.Prime` → reaches `X:0` on exact zero-drift tape `l [X:0] 1^{p.minFac} 0 1^{p-1-p.minFac} 0 r`.

3. **`K12_GB15 (f : Free9) : Machine 18` (15-state, 27-cell Goldbach wrapper with 9 arbitrary free cells)**:
   - Leaves all 9 remaining non-halt cells (`O0, M0, X0, Q0, Q1, R0, R1, S0, S1`) completely arbitrary.
   - `k12_gb15_sep`: `sO ≠ sC`.
   - `k12_gb15_boundary`: `∀ f q, run (K12_GB15 f) (pair sO 1 q) 2 = some (output sC (q + 1))`.
   - `k12_gb15_halt`: `∀ f n, step (K12_GB15 f) (output sC n) = none`.
   - `k12_gb15_dp_exit`, `k12_gb15_lc_exit`, `k12_gb15_rc_exit`, `k12_gb15_pairRules_of_ports`:
     universal exact exits for ALL `p, q ≥ 2`, completely independent of `f : Free9`.
   - `k12_gb15_official_compat`: definitional type-compatibility bridge to `OfficialTemplate.lean.txt`.

Open research note (Apache-2.0); `import Mathlib` only, standard axioms only (`[propext, Classical.choice, Quot.sound]`).
-/

namespace Goldbach18NonInner9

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

def rep (b : Bool) : ℕ → Bits → Bits
  | 0, t => t
  | n + 1, t => b :: rep b n t

abbrev one := rep true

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
  R e l (one (p + 1) (false :: one (q + 1) r))

theorem view_pairTape {e : Fin k} {p q : ℕ} {l r : Bits}
    (hl : AllZero l) (hr : AllZero r) : view (pairTape e p q l r) = pair e p q := by
  apply Prod.ext
  · rfl
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [pair, decide_eq_true_eq]
  cases i with
  | negSucc j =>
    have h0 : (view (pairTape e p q l r)).2 (.negSucc j) = false := hl j
    rw [h0]
    exact iff_of_false (by decide) (by omega)
  | ofNat j =>
    rw [show Int.ofNat j = (j : ℤ) from rfl]
    cases j with
    | zero => exact iff_of_true rfl (by omega)
    | succ j =>
      change (rep true p (rep false 1 (rep true (q + 1) r)))[j]?.getD false = true ↔ _
      have hr0 : ∀ m, r[m]?.getD false = false := hr
      simp [read_rep, hr0]
      omega

private theorem succ_mod_lt {m d : ℕ} (h : m % d + 1 < d) : (m + 1) % d = m % d + 1 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < d by omega), Nat.mod_eq_of_lt h]

private theorem succ_mod_eq {m d : ℕ} (h : m % d + 1 = d) : (m + 1) % d = 0 := by
  rcases Nat.lt_or_ge 1 d with h1 | h1
  · rw [Nat.add_mod, Nat.mod_eq_of_lt h1, h, Nat.mod_self]
  · have hd : d = 1 := by omega
    subst hd
    exact Nat.mod_one _

end Semantics

/-! ## 2. `LF8_DIV`: 8-State, 14-Active-Cell, Single-Zero-Safe Leapfrog Divisibility Core -/

structure LF8Core {k : ℕ} (M : Machine k) where
  qTRa  : Fin k
  qTRb  : Fin k
  qBE   : Fin k
  qTLa  : Fin k
  qTLb  : Fin k
  qF    : Fin k
  qF3   : Fin k
  qBE_D : Fin k
  cTRa0 : act M qTRa  false = some (false, true,  qTRb)
  cTRa1 : act M qTRa  true  = some (true,  true,  qTRa)
  cTRb0 : act M qTRb  false = some (true,  true,  qBE)
  cTRb1 : act M qTRb  true  = some (true,  true,  qTRb)
  cBE1  : act M qBE   true  = some (false, false, qTLa)
  cTLa0 : act M qTLa  false = some (false, false, qTLb)
  cTLa1 : act M qTLa  true  = some (true,  false, qTLa)
  cTLb0 : act M qTLb  false = some (true,  true,  qF)
  cTLb1 : act M qTLb  true  = some (true,  false, qTLb)
  cF0   : act M qF    false = some (false, true,  qF3)
  cF1   : act M qF    true  = some (false, true,  qTRa)
  cF3_0 : act M qF3   false = some (false, true,  qBE_D)
  cF3_1 : act M qF3   true  = some (true,  true,  qF3)
  cBED1 : act M qBE_D true  = some (false, false, qTLa)

namespace LF8Core
variable {k : ℕ} {M : Machine k} (c : LF8Core M)

/-- Divisible/residue-0 configuration at `BE_D`: `l | 1^a 0 1^{d-1} 0 [BE_D] 1^t 0 | r`. -/
def divCfg (d a t : ℕ) (l r : Bits) : Tape k :=
  R c.qBE_D (false :: one (d - 1) (false :: one a l)) (one t (false :: r))

/-- Non-zero residue configuration at `BE` (`1 ≤ rem ≤ d - 1`):
    `l | 1^a 0 1^{d - 1 - rem} 0 1^{rem} [BE] 1^t 0 | r`. -/
def remCfg (d a rem t : ℕ) (l r : Bits) : Tape k :=
  R c.qBE (one rem (false :: one (d - 1 - rem) (false :: one a l))) (one t (false :: r))

/-- Unified phase configuration indexed by residue `rem < d`. -/
def phaseCfg (d a rem t : ℕ) (l r : Bits) : Tape k :=
  if rem = 0 then c.divCfg d a t l r else c.remCfg d a rem t l r

/-- First pass out of `BE_D` (`rem = 0 → rem = 1`) for `d = d' + 2 ≥ 2`. -/
theorem step_from_zero (d' a t : ℕ) (l r : Bits) :
    Run1 M (c.divCfg (d' + 2) a (t + 1) l r) (c.remCfg (d' + 2) (a + 1) 1 t l r) := by
  let La := one a l
  let Rt := one t (false :: r)
  have h1 := Go.stepL c.cBED1 (false :: one (d' + 1) (false :: La)) Rt
  have h2 := Go.stepL c.cTLa0 (one (d' + 1) (false :: La)) (false :: Rt)
  have h3 := Go.sweepL c.cTLb1 (d' + 1) (false :: La) (false :: false :: Rt)
  have h4 := Go.stepR c.cTLb0 La (one (d' + 1) (false :: false :: Rt))
  have h5 := Go.stepR c.cF1 (true :: La) (one d' (false :: false :: Rt))
  have h6 := Go.sweepR c.cTRa1 d' (false :: true :: La) (false :: false :: Rt)
  have h7 := Go.stepR c.cTRa0 (one d' (false :: true :: La)) (false :: Rt)
  have h8 := Go.stepR c.cTRb0 (false :: one d' (false :: true :: La)) Rt
  have hall := ((((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7).plus h8
  refine ⟨1 + 1 + (d' + 1) + 1 + 1 + d' + 1 + 1, by omega, ?_⟩
  unfold divCfg remCfg
  rw [show d' + 2 - 1 = d' + 1 by omega, show d' + 1 - 1 = d' by omega]
  exact hall

/-- Intermediate pass (`1 ≤ rem < d - 1`, so `rem → rem + 1`). -/
theorem step_inc (d a rem b t : ℕ) (hb : d - 1 - rem = b + 1) (l r : Bits) :
    Run1 M (c.remCfg d a rem (t + 1) l r) (c.remCfg d (a + 1) (rem + 1) t l r) := by
  let La := one a l
  let Rt := one t (false :: r)
  have h1 := Go.stepL c.cBE1 (one rem (false :: one (b + 1) (false :: La))) Rt
  have h2 := Go.sweepL c.cTLa1 rem (false :: one (b + 1) (false :: La)) (false :: Rt)
  have h3 := Go.stepL c.cTLa0 (one (b + 1) (false :: La)) (one rem (false :: Rt))
  have h4 := Go.sweepL c.cTLb1 (b + 1) (false :: La) (false :: one rem (false :: Rt))
  have h5 := Go.stepR c.cTLb0 La (one (b + 1) (false :: one rem (false :: Rt)))
  have h6 := Go.stepR c.cF1 (true :: La) (one b (false :: one rem (false :: Rt)))
  have h7 := Go.sweepR c.cTRa1 b (false :: true :: La) (false :: one rem (false :: Rt))
  have h8 := Go.stepR c.cTRa0 (one b (false :: true :: La)) (one rem (false :: Rt))
  have h9 := Go.sweepR c.cTRb1 rem (false :: one b (false :: true :: La)) (false :: Rt)
  have h10 := Go.stepR c.cTRb0 (one rem (false :: one b (false :: true :: La))) Rt
  have hall := ((((((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7).plus h8).plus h9).plus h10
  refine ⟨1 + rem + 1 + (b + 1) + 1 + 1 + b + 1 + rem + 1, by omega, ?_⟩
  unfold remCfg
  rw [hb, show d - 1 - (rem + 1) = b by omega]
  exact hall

/-- Wrap-around pass (`rem = d - 1 → rem = 0`, returning to `BE_D` via `F0 → F3`). -/
theorem step_wrap (d' a t : ℕ) (l r : Bits) :
    Run1 M (c.remCfg (d' + 2) a (d' + 1) (t + 1) l r) (c.divCfg (d' + 2) (a + 1) t l r) := by
  let La := one a l
  let Rt := one t (false :: r)
  have h1 := Go.stepL c.cBE1 (one (d' + 1) (false :: false :: La)) Rt
  have h2 := Go.sweepL c.cTLa1 (d' + 1) (false :: false :: La) (false :: Rt)
  have h3 := Go.stepL c.cTLa0 (false :: La) (one (d' + 1) (false :: Rt))
  have h4 := Go.stepR c.cTLb0 La (false :: one (d' + 1) (false :: Rt))
  have h5 := Go.stepR c.cF0 (true :: La) (one (d' + 1) (false :: Rt))
  have h6 := Go.sweepR c.cF3_1 (d' + 1) (false :: true :: La) (false :: Rt)
  have h7 := Go.stepR c.cF3_0 (one (d' + 1) (false :: true :: La)) Rt
  have hall := (((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7
  refine ⟨1 + (d' + 1) + 1 + 1 + 1 + (d' + 1) + 1, by omega, ?_⟩
  unfold remCfg divCfg
  rw [show d' + 2 - 1 = d' + 1 by omega, Nat.sub_self]
  exact hall

/-- `m` leapfrog passes advance `a` by `m` and track exact residue `m % d`. -/
theorem passes (d' : ℕ) (l r : Bits) (m : ℕ) : ∀ t,
    Run M (c.divCfg (d' + 2) 0 (t + m) l r)
      (c.phaseCfg (d' + 2) m (m % (d' + 2)) t l r) := by
  induction m with
  | zero =>
    intro t
    exact Run.eq (by simp [phaseCfg])
  | succ m ih =>
    intro t
    have ht : t + (m + 1) = t + 1 + m := by omega
    rw [ht]
    refine (ih (t + 1)).trans ?_
    have hlt : m % (d' + 2) < d' + 2 := Nat.mod_lt _ (by omega)
    by_cases hz : m % (d' + 2) = 0
    · have hm1 : (m + 1) % (d' + 2) = 1 := by
        have := succ_mod_lt (m := m) (d := d' + 2) (by omega); omega
      simp only [phaseCfg, hz, ↓reduceIte, hm1, Nat.one_ne_zero]
      exact (c.step_from_zero d' m t l r).run
    · rcases Nat.lt_or_ge (m % (d' + 2)) (d' + 1) with hlt' | hge
      · have hm1 : (m + 1) % (d' + 2) = m % (d' + 2) + 1 := succ_mod_lt (by omega)
        have hnz : (m + 1) % (d' + 2) ≠ 0 := by omega
        simp only [phaseCfg, hz, ↓reduceIte, hnz]
        rw [hm1]
        exact (c.step_inc (d' + 2) m (m % (d' + 2)) (d' - m % (d' + 2)) t (by omega) l r).run
      · have heq : m % (d' + 2) = d' + 1 := by omega
        have hm1 : (m + 1) % (d' + 2) = 0 := succ_mod_eq (by omega)
        simp only [phaseCfg, hz, ↓reduceIte, hm1]
        rw [heq]
        exact (c.step_wrap d' m t l r).run

/-- Main universal divisibility theorem for any `LF8Core` extension, `d ≥ 2`, `p ≥ 1`, arbitrary `l, r`. -/
theorem div_spec {d p : ℕ} (hd : 2 ≤ d) (hp : 1 ≤ p) (l r : Bits) :
    (d ∣ p → Run1 M (c.divCfg d 0 p l r) (c.divCfg d p 0 l r)) ∧
    (¬ d ∣ p → Run1 M (c.divCfg d 0 p l r) (c.remCfg d p (p % d) 0 l r)) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hpos : Run1 M (c.divCfg (d' + 2) 0 (p' + 1) l r)
      (c.phaseCfg (d' + 2) (p' + 1) ((p' + 1) % (d' + 2)) 0 l r) := by
    have hlt : p' % (d' + 2) < d' + 2 := Nat.mod_lt _ (by omega)
    have hprev := c.passes d' l r p' 1
    rw [show 1 + p' = p' + 1 by omega] at hprev
    by_cases hz : p' % (d' + 2) = 0
    · have hm1 : (p' + 1) % (d' + 2) = 1 := by
        have := succ_mod_lt (m := p') (d := d' + 2) (by omega); omega
      simp only [phaseCfg, hz, ↓reduceIte] at hprev
      simp only [phaseCfg, hm1, Nat.one_ne_zero, ↓reduceIte]
      exact hprev.trans_run1 (c.step_from_zero d' p' 0 l r)
    · rcases Nat.lt_or_ge (p' % (d' + 2)) (d' + 1) with hlt' | hge
      · have hm1 : (p' + 1) % (d' + 2) = p' % (d' + 2) + 1 := succ_mod_lt (by omega)
        have hnz : (p' + 1) % (d' + 2) ≠ 0 := by omega
        simp only [phaseCfg, hz, ↓reduceIte] at hprev
        simp only [phaseCfg, hnz, ↓reduceIte]
        rw [hm1]
        exact hprev.trans_run1 (c.step_inc (d' + 2) p' (p' % (d' + 2)) (d' - p' % (d' + 2)) 0 (by omega) l r)
      · have heq : p' % (d' + 2) = d' + 1 := by omega
        have hm1 : (p' + 1) % (d' + 2) = 0 := succ_mod_eq (by omega)
        simp only [phaseCfg, hz, ↓reduceIte] at hprev
        rw [heq] at hprev
        simp only [phaseCfg, hm1, ↓reduceIte]
        exact hprev.trans_run1 (c.step_wrap d' p' 0 l r)
  constructor
  · intro hdvd
    have hmod : (p' + 1) % (d' + 2) = 0 := Nat.mod_eq_zero_of_dvd hdvd
    simpa only [phaseCfg, hmod, ↓reduceIte] using hpos
  · intro hndvd
    have hmod : (p' + 1) % (d' + 2) ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    simpa only [phaseCfg, hmod, ↓reduceIte] using hpos

end LF8Core

/-! ### Concrete Parameterized 8-State Machine `LF8_DIV` -/

def lfTRa  : Fin 8 := 0
def lfTRb  : Fin 8 := 1
def lfBE   : Fin 8 := 2
def lfTLa  : Fin 8 := 3
def lfTLb  : Fin 8 := 4
def lfF    : Fin 8 := 5
def lfF3   : Fin 8 := 6
def lfBE_D : Fin 8 := 7

/-- Concrete 8-state, 14-active-cell Leapfrog divisibility machine `LF8_DIV`,
parameterized over arbitrary exit transitions `fBE0` (`NDIV`) and `fBED0` (`DIV`). -/
def LF8_DIV (fBE0 fBED0 : Option (Move 8)) : Machine 8 := ![
  (some (false, true,  lfTRb),  some (true,  true,  lfTRa)), -- 0: TRa (0RTRb 1RTRa)
  (some (true,  true,  lfBE),   some (true,  true,  lfTRb)), -- 1: TRb (1RBE  1RTRb)
  (fBE0,                        some (false, false, lfTLa)), -- 2: BE  (NDIV  0LTLa)
  (some (false, false, lfTLb),  some (true,  false, lfTLa)), -- 3: TLa (0LTLb 1LTLa)
  (some (true,  true,  lfF),    some (true,  false, lfTLb)), -- 4: TLb (1RF   1LTLb)
  (some (false, true,  lfF3),   some (false, true,  lfTRa)), -- 5: F   (0RF3  0RTRa)
  (some (false, true,  lfBE_D), some (true,  true,  lfF3)),  -- 6: F3  (0RBE_D 1RF3)
  (fBED0,                       some (false, false, lfTLa))] -- 7: BE_D (DIV  0LTLa)

def lf8Core (fBE0 fBED0 : Option (Move 8)) : LF8Core (LF8_DIV fBE0 fBED0) where
  qTRa := lfTRa; qTRb := lfTRb; qBE := lfBE; qTLa := lfTLa
  qTLb := lfTLb; qF := lfF; qF3 := lfF3; qBE_D := lfBE_D
  cTRa0 := rfl; cTRa1 := rfl; cTRb0 := rfl; cTRb1 := rfl
  cBE1 := rfl; cTLa0 := rfl; cTLa1 := rfl; cTLb0 := rfl
  cTLb1 := rfl; cF0 := rfl; cF1 := rfl; cF3_0 := rfl
  cF3_1 := rfl; cBED1 := rfl

/-- Input tape `l 0 1^{d-1} 0 [BE_D:1] 1^{p-1} 0 r` for arbitrary outer half-tapes `l, r`. -/
def lf8_input (d p : ℕ) (l r : Bits) : Tape 8 :=
  R lfBE_D (false :: one (d - 1) (false :: l)) (one p (false :: r))

/-- Divisible exit tape `l 1^p 0 1^{d-1} 0 [BE_D:0] r`. -/
def lf8_div_exit (d p : ℕ) (l r : Bits) : Tape 8 :=
  R lfBE_D (false :: one (d - 1) (false :: one p l)) (false :: r)

/-- Non-divisible exit tape `l 1^p 0 1^{d-1-(p%d)} 0 1^{p%d} [BE:0] r`. -/
def lf8_ndiv_exit (d p : ℕ) (l r : Bits) : Tape 8 :=
  R lfBE (one (p % d) (false :: one (d - 1 - p % d) (false :: one p l))) (false :: r)

/-- Universal theorem for `LF8_DIV`: exact divisibility classification and exit-tape invariant
for ALL `d ≥ 2`, `p ≥ 2`, arbitrary outer tapes `l, r` (single-zero-safe), and arbitrary exit
actions `fBE0, fBED0`. -/
theorem lf8_div_spec (fBE0 fBED0 : Option (Move 8)) {d p : ℕ} (hd : 2 ≤ d) (hp : 2 ≤ p) (l r : Bits) :
    (d ∣ p → reaches (LF8_DIV fBE0 fBED0) (view (lf8_input d p l r)) (view (lf8_div_exit d p l r))) ∧
    (¬ d ∣ p → reaches (LF8_DIV fBE0 fBED0) (view (lf8_input d p l r)) (view (lf8_ndiv_exit d p l r))) := by
  obtain ⟨hdiv, hndiv⟩ := (lf8Core fBE0 fBED0).div_spec (d := d) (p := p) hd (by omega) l r
  exact ⟨fun h => (hdiv h).reaches, fun h => (hndiv h).reaches⟩

/-- Guarded corollary showing explicit `L 0` outer guard preservation:
`L 0 0 1^{d-1} 0 [BE_D:1] 1^{p-1} 0 R` → `L 0 1^p 0 1^{d-1} 0 [BE_D:0] R` iff `d ∣ p`,
and `L 0 1^p 0 1^{d-1-(p%d)} 0 1^{p%d} [BE:0] R` iff `¬ d ∣ p`. -/
theorem lf8_div_guarded (fBE0 fBED0 : Option (Move 8)) {d p : ℕ} (hd : 2 ≤ d) (hp : 2 ≤ p) (l r : Bits) :
    (d ∣ p → reaches (LF8_DIV fBE0 fBED0)
      (view (lf8_input d p (false :: l) r)) (view (lf8_div_exit d p (false :: l) r))) ∧
    (¬ d ∣ p → reaches (LF8_DIV fBE0 fBED0)
      (view (lf8_input d p (false :: l) r)) (view (lf8_ndiv_exit d p (false :: l) r))) :=
  lf8_div_spec fBE0 fBED0 hd hp (false :: l) r

/-! ## 3. `K12_CYC`: 12-State, 22-Cell, Zero-Drift, Single-Zero-Safe Two-Hole Primality Core -/

structure K12Core {k : ℕ} (M : Machine k) where
  qTRa : Fin k
  qTRb : Fin k
  qBE  : Fin k
  qTLa : Fin k
  qTLb : Fin k
  qEN  : Fin k
  qR1  : Fin k
  qLNa : Fin k
  qLNb : Fin k
  qX   : Fin k
  qH2  : Fin k
  qH2b : Fin k
  cTRa0 : act M qTRa false = some (false, true,  qTRb)
  cTRa1 : act M qTRa true  = some (true,  true,  qTRa)
  cTRb0 : act M qTRb false = some (true,  true,  qBE)
  cTRb1 : act M qTRb true  = some (true,  true,  qTRb)
  cBE0  : act M qBE  false = some (false, false, qLNa)
  cBE1  : act M qBE  true  = some (false, false, qTLa)
  cTLa0 : act M qTLa false = some (false, false, qTLb)
  cTLa1 : act M qTLa true  = some (true,  false, qTLa)
  cTLb0 : act M qTLb false = some (true,  false, qEN)
  cTLb1 : act M qTLb true  = some (true,  false, qTLb)
  cEN0  : act M qEN  false = some (false, true,  qR1)
  cEN1  : act M qEN  true  = some (false, true,  qTRa)
  cR1_0 : act M qR1  false = some (false, false, qEN)
  cR1_1 : act M qR1  true  = some (true,  true,  qR1)
  cLNa0 : act M qLNa false = some (false, false, qLNb)
  cLNa1 : act M qLNa true  = some (true,  false, qLNa)
  cLNb0 : act M qLNb false = some (true,  false, qX)
  cLNb1 : act M qLNb true  = some (true,  false, qLNb)
  cX1   : act M qX   true  = some (true,  true,  qH2)
  cH2_0 : act M qH2  false = some (false, true,  qH2b)
  cH2_1 : act M qH2  true  = some (true,  true,  qH2)
  cH2b1 : act M qH2b true  = some (false, true,  qBE)

namespace K12Core
variable {k : ℕ} {M : Machine k} (c : K12Core M)

/-- Two-hole division state at `BE`: `l 0 1^a 0 1^b 0 1^k [BE] 1^t 0 r` (`a + b = d - 1`). -/
def beCfg (a b u t : ℕ) (l r : Bits) : Tape k :=
  R c.qBE (one u (false :: one b (false :: one a (false :: l)))) (one t (false :: r))

/-- Round start at `H2`: `l 0 1^{d-1} [H2:0] 1^m 0 r` (`d + m = p`). -/
def roundH2 (d m : ℕ) (l r : Bits) : Tape k :=
  R c.qH2 (one (d - 1) (false :: l)) (false :: one m (false :: r))

/-- Round start at `H2b` (1 step after `roundH2`, also direct entry of `K12_GB15`):
    `l 0 1^{d-1} 0 [H2b] 1^m 0 r` (`d + m = p`). -/
def roundH2b (d m : ℕ) (l r : Bits) : Tape k :=
  R c.qH2b (false :: one (d - 1) (false :: l)) (one m (false :: r))

/-- Composite exit at `X:0`: `l [X:0] 1^d 0 1^{p - 1 - d} 0 r`. -/
def compExit (p d : ℕ) (l r : Bits) : Tape k :=
  R c.qX l (false :: one d (false :: one (p - 1 - d) (false :: r)))

/-- Prime exit at `H2b:0`: `l 0 1^{p - 1} 0 [H2b:0] r`. -/
def primeExit (p : ℕ) (l r : Bits) : Tape k :=
  c.roundH2b p 0 l r

/-- Non-wrapping two-hole shuttle pass (`a = a' + 1 → a'`, `b → b + 1`, `u → u + 1`). -/
theorem pass_step (a b u t : ℕ) (l r : Bits) :
    Run M (c.beCfg (a + 1) b u (t + 1) l r) (c.beCfg a (b + 1) (u + 1) t l r) := by
  let La := one a (false :: l)
  let Rt := one t (false :: r)
  have h1 := Go.stepL c.cBE1 (one u (false :: one b (false :: true :: La))) Rt
  have h2 := Go.sweepL c.cTLa1 u (false :: one b (false :: true :: La)) (false :: Rt)
  have h3 := Go.stepL c.cTLa0 (one b (false :: true :: La)) (one u (false :: Rt))
  have h4 := Go.sweepL c.cTLb1 b (false :: true :: La) (false :: one u (false :: Rt))
  have h5 := Go.stepL c.cTLb0 (true :: La) (one b (false :: one u (false :: Rt)))
  have h6 := Go.stepR c.cEN1 La (one (b + 1) (false :: one u (false :: Rt)))
  have h7 := Go.sweepR c.cTRa1 (b + 1) (false :: La) (false :: one u (false :: Rt))
  have h8 := Go.stepR c.cTRa0 (one (b + 1) (false :: La)) (one u (false :: Rt))
  have h9 := Go.sweepR c.cTRb1 u (false :: one (b + 1) (false :: La)) (false :: Rt)
  have h10 := Go.stepR c.cTRb0 (one u (false :: one (b + 1) (false :: La))) Rt
  exact Run.ofGo (((((((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7).plus h8).plus h9).plus h10)

/-- Wrapping two-hole shuttle pass (`a = 0 → a = b, b = 0`, via `EN0 → R1 → EN1`). -/
theorem pass_wrap (b u t : ℕ) (l r : Bits) :
    Run M (c.beCfg 0 b u (t + 1) l r) (c.beCfg b 0 (u + 1) t l r) := by
  let Rt := one t (false :: r)
  have h1 := Go.stepL c.cBE1 (one u (false :: one b (false :: false :: l))) Rt
  have h2 := Go.sweepL c.cTLa1 u (false :: one b (false :: false :: l)) (false :: Rt)
  have h3 := Go.stepL c.cTLa0 (one b (false :: false :: l)) (one u (false :: Rt))
  have h4 := Go.sweepL c.cTLb1 b (false :: false :: l) (false :: one u (false :: Rt))
  have h5 := Go.stepL c.cTLb0 (false :: l) (one b (false :: one u (false :: Rt)))
  have h6 := Go.stepR c.cEN0 l (one (b + 1) (false :: one u (false :: Rt)))
  have h7 := Go.sweepR c.cR1_1 (b + 1) (false :: l) (false :: one u (false :: Rt))
  have h8 := Go.stepL c.cR1_0 (one (b + 1) (false :: l)) (one u (false :: Rt))
  have h9 := Go.stepR c.cEN1 (one b (false :: l)) (false :: one u (false :: Rt))
  have h10 := Go.stepR c.cTRa0 (false :: one b (false :: l)) (one u (false :: Rt))
  have h11 := Go.sweepR c.cTRb1 u (false :: false :: one b (false :: l)) (false :: Rt)
  have h12 := Go.stepR c.cTRb0 (one u (false :: false :: one b (false :: l))) Rt
  exact Run.ofGo (((((((((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7).plus h8).plus h9).plus h10).plus h11).plus h12)

/-- `m` passes of divisor `d = e + 1` leave `b = m % (e + 1)` and `a = e - m % (e + 1)`. -/
theorem passes (e : ℕ) (l r : Bits) (m : ℕ) : ∀ t,
    Run M (c.beCfg e 0 0 (t + m) l r)
      (c.beCfg (e - m % (e + 1)) (m % (e + 1)) m t l r) := by
  induction m with
  | zero => intro t; exact Run.eq (by simp)
  | succ m ih =>
    intro t
    have ht : t + (m + 1) = t + 1 + m := by omega
    rw [ht]
    refine (ih (t + 1)).trans ?_
    have hlt : m % (e + 1) < e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    rcases Nat.lt_or_ge (m % (e + 1)) e with h | h
    · have ha : e - m % (e + 1) = (e - m % (e + 1) - 1) + 1 := by omega
      have hm : (m + 1) % (e + 1) = m % (e + 1) + 1 := succ_mod_lt (by omega)
      have he : e - (m % (e + 1) + 1) = e - m % (e + 1) - 1 := by omega
      rw [hm, he, ha]
      exact c.pass_step (e - m % (e + 1) - 1) (m % (e + 1)) m t l r
    · have he : m % (e + 1) = e := by omega
      have hm : (m + 1) % (e + 1) = 0 := succ_mod_eq (by omega)
      rw [hm, he, Nat.sub_self, Nat.sub_zero]
      exact c.pass_wrap e m t l r

/-- End-of-round scan (`BE0 → LNa → LNb`) when `a = 0` (`d ∣ p`): exits at `X0` (`COMP`). -/
theorem end_div (e u : ℕ) (l r : Bits) :
    Run M (c.beCfg 0 e u 0 l r) (R c.qX l (false :: one (e + 1) (false :: one u (false :: r)))) := by
  have h1 := Go.stepL c.cBE0 (one u (false :: one e (false :: false :: l))) r
  have h2 := Go.sweepL c.cLNa1 u (false :: one e (false :: false :: l)) (false :: r)
  have h3 := Go.stepL c.cLNa0 (one e (false :: false :: l)) (one u (false :: r))
  have h4 := Go.sweepL c.cLNb1 e (false :: false :: l) (false :: one u (false :: r))
  have h5 := Go.stepL c.cLNb0 (false :: l) (one e (false :: one u (false :: r)))
  exact Run.ofGo ((((h1.plus h2).plus h3).plus h4).plus h5)

/-- End-of-round scan (`BE0 → LNa → LNb → X1 → H2 → H2b`) when `a = a' + 1 ≥ 1` (`¬ d ∣ p`):
    advances cleanly to `roundH2b (a' + b + 3) u` (`d → d + 1`, `m → m - 1`). -/
theorem end_next (a' b u : ℕ) (l r : Bits) :
    Run M (c.beCfg (a' + 1) b u 0 l r) (c.roundH2b (a' + b + 3) u l r) := by
  let La := one a' (false :: l)
  let Ru := one u (false :: r)
  have h1 := Go.stepL c.cBE0 (one u (false :: one b (false :: true :: La))) r
  have h2 := Go.sweepL c.cLNa1 u (false :: one b (false :: true :: La)) (false :: r)
  have h3 := Go.stepL c.cLNa0 (one b (false :: true :: La)) Ru
  have h4 := Go.sweepL c.cLNb1 b (false :: true :: La) (false :: Ru)
  have h5 := Go.stepL c.cLNb0 (true :: La) (one b (false :: Ru))
  have h6 := Go.stepR c.cX1 La (one (b + 1) (false :: Ru))
  have h7 := Go.sweepR c.cH2_1 (b + 1) (true :: La) (false :: Ru)
  have h8 := Go.stepR c.cH2_0 (one (b + 1) (true :: La)) Ru
  have hall := ((((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7).plus h8
  change Go M _ _ (R c.qH2b (false :: rep true (b + 1) (true :: rep true a' (false :: l))) Ru) at hall
  rw [rep_push, rep_add, show b + 1 + 1 + a' = a' + b + 3 - 1 by omega] at hall
  exact Run.ofGo hall

private theorem dvd_iff_mod_pred {d m : ℕ} (hd : 2 ≤ d) :
    d ∣ (d + (m + 1)) ↔ m % d = d - 1 := by
  rw [Nat.dvd_add_self_left]
  have hlt : m % d < d := Nat.mod_lt _ (by omega)
  constructor
  · intro h
    have h0 : (m + 1) % d = 0 := Nat.mod_eq_zero_of_dvd h
    rcases Nat.lt_or_ge (m % d) (d - 1) with hl | hl
    · have hm : (m + 1) % d = m % d + 1 := succ_mod_lt (by omega)
      omega
    · omega
  · intro h
    exact Nat.dvd_of_mod_eq_zero (succ_mod_eq (by omega))

/-- Ascending trial-division loop from `roundH2b d m l r` (`d + m = p`, `2 ≤ d`, `d ≤ p.minFac`). -/
theorem ascend (p : ℕ) (l r : Bits) (m : ℕ) : ∀ d,
    2 ≤ d → d + m = p → d ≤ p.minFac →
      (p.Prime → Run M (c.roundH2b d m l r) (c.primeExit p l r)) ∧
      (¬ p.Prime → Run M (c.roundH2b d m l r) (c.compExit p p.minFac l r)) := by
  induction m with
  | zero =>
    intro d hd hsum hmin
    have hdp : d = p := by omega
    subst hdp
    have hprime : d.Prime := by
      have hmf := Nat.minFac_prime (show d ≠ 1 by omega)
      have heq : d.minFac = d := Nat.le_antisymm (Nat.minFac_le (by omega)) hmin
      rwa [heq] at hmf
    exact ⟨fun _ => Run.refl _, fun hnp => (hnp hprime).elim⟩
  | succ m ih =>
    intro d hd hsum hmin
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have hstep1 : Run M (c.roundH2b (e + 1) (m + 1) l r) (c.beCfg e 0 0 m l r) :=
      Run.ofGo (Go.stepR c.cH2b1 (false :: one e (false :: l)) (one m (false :: r)))
    have hpass := c.passes e l r m 0
    rw [Nat.zero_add] at hpass
    by_cases hdvd : (e + 1) ∣ p
    · have hnp : ¬ p.Prime := by
        intro hp
        rcases (Nat.dvd_prime hp).1 hdvd with h1 | h2 <;> omega
      have hmf : p.minFac = e + 1 :=
        Nat.le_antisymm (Nat.minFac_le_of_dvd hd hdvd) hmin
      have hmod : m % (e + 1) = e := by
        have := (dvd_iff_mod_pred (d := e + 1) (m := m) hd).1 (by rwa [hsum])
        omega
      rw [hmod, Nat.sub_self] at hpass
      refine ⟨fun hp => (hnp hp).elim, fun _ => ?_⟩
      have hend := c.end_div e m l r
      have hres := (hstep1.trans hpass).trans hend
      unfold compExit
      rw [hmf, show p - 1 - (e + 1) = m by omega]
      exact hres
    · have hlt : m % (e + 1) < e := by
        have hlt0 : m % (e + 1) < e + 1 := Nat.mod_lt _ (by omega)
        have hne : m % (e + 1) ≠ e := fun heq =>
          hdvd (hsum ▸ (dvd_iff_mod_pred (d := e + 1) (m := m) hd).2 (by omega))
        omega
      have ha : e - m % (e + 1) = (e - m % (e + 1) - 1) + 1 := by omega
      rw [ha] at hpass
      have hend := c.end_next (e - m % (e + 1) - 1) (m % (e + 1)) m l r
      have heq_d : e - m % (e + 1) - 1 + m % (e + 1) + 3 = e + 2 := by omega
      rw [heq_d] at hend
      have hmin' : e + 2 ≤ p.minFac := by
        have hne : p.minFac ≠ e + 1 := fun h => hdvd (h ▸ Nat.minFac_dvd p)
        omega
      obtain ⟨ihp, ihc⟩ := ih (e + 2) (by omega) (by omega) hmin'
      exact ⟨fun hp => ((hstep1.trans hpass).trans hend).trans (ihp hp),
             fun hnp => ((hstep1.trans hpass).trans hend).trans (ihc hnp)⟩

/-- From `roundH2 2 (p - 2)` (`K12_CYC`'s native entry), strictly positive steps (`Run1`)
classify `p.Prime` vs `¬ p.Prime` with exact zero-drift tape preservation! -/
theorem classify_from_H2 {p : ℕ} (hp : 2 ≤ p) (l r : Bits) :
    (p.Prime → Run1 M (c.roundH2 2 (p - 2) l r) (c.primeExit p l r)) ∧
    (¬ p.Prime → Run1 M (c.roundH2 2 (p - 2) l r) (c.compExit p p.minFac l r)) := by
  have h1 : Run1 M (c.roundH2 2 (p - 2) l r) (c.roundH2b 2 (p - 2) l r) :=
    Run1.ofGo (by decide) (Go.stepR c.cH2_0 (one 1 (false :: l)) (one (p - 2) (false :: r)))
  have hmin : 2 ≤ p.minFac := (Nat.minFac_prime (show p ≠ 1 by omega)).two_le
  obtain ⟨hp', hc'⟩ := c.ascend p l r (p - 2) 2 le_rfl (by omega) hmin
  exact ⟨fun h => h1.trans_run (hp' h), fun h => h1.trans_run (hc' h)⟩

end K12Core

/-! ### Concrete Parameterized 12-State Machine `K12_CYC` -/

def kTRa : Fin 12 := 0
def kTRb : Fin 12 := 1
def kBE  : Fin 12 := 2
def kTLa : Fin 12 := 3
def kTLb : Fin 12 := 4
def kEN  : Fin 12 := 5
def kR1  : Fin 12 := 6
def kLNa : Fin 12 := 7
def kLNb : Fin 12 := 8
def kX   : Fin 12 := 9
def kH2  : Fin 12 := 10
def kH2b : Fin 12 := 11

/-- Concrete 12-state, 22-cell zero-drift two-hole primality core `K12_CYC`,
parameterized over arbitrary `fX0` (`COMP`) and `fH2b0` (`PRIME`) exits. -/
def K12_CYC (fX0 fH2b0 : Option (Move 12)) : Machine 12 := ![
  (some (false, true,  kTRb), some (true,  true,  kTRa)), --  0: TRa (0RTRb 1RTRa)
  (some (true,  true,  kBE),  some (true,  true,  kTRb)), --  1: TRb (1RBE  1RTRb)
  (some (false, false, kLNa), some (false, false, kTLa)), --  2: BE  (0LLNa 0LTLa)
  (some (false, false, kTLb), some (true,  false, kTLa)), --  3: TLa (0LTLb 1LTLa)
  (some (true,  false, kEN),  some (true,  false, kTLb)), --  4: TLb (1LEN  1LTLb)
  (some (false, true,  kR1),  some (false, true,  kTRa)), --  5: EN  (0RR1  0RTRa)
  (some (false, false, kEN),  some (true,  true,  kR1)),  --  6: R1  (0LEN  1RR1)
  (some (false, false, kLNb), some (true,  false, kLNa)), --  7: LNa (0LLNb 1LLNa)
  (some (true,  false, kX),   some (true,  false, kLNb)), --  8: LNb (1LX   1LLNb)
  (fX0,                       some (true,  true,  kH2)),  --  9: X   (COMP  1RH2)
  (some (false, true,  kH2b), some (true,  true,  kH2)),  -- 10: H2  (0RH2b 1RH2)
  (fH2b0,                     some (false, true,  kBE))]  -- 11: H2b (PRIME 0RBE)

def k12CycCore (fX0 fH2b0 : Option (Move 12)) : K12Core (K12_CYC fX0 fH2b0) where
  qTRa := kTRa; qTRb := kTRb; qBE := kBE; qTLa := kTLa
  qTLb := kTLb; qEN := kEN; qR1 := kR1; qLNa := kLNa
  qLNb := kLNb; qX := kX; qH2 := kH2; qH2b := kH2b
  cTRa0 := rfl; cTRa1 := rfl; cTRb0 := rfl; cTRb1 := rfl
  cBE0 := rfl; cBE1 := rfl; cTLa0 := rfl; cTLa1 := rfl
  cTLb0 := rfl; cTLb1 := rfl; cEN0 := rfl; cEN1 := rfl
  cR1_0 := rfl; cR1_1 := rfl; cLNa0 := rfl; cLNa1 := rfl
  cLNb0 := rfl; cLNb1 := rfl; cX1 := rfl; cH2_0 := rfl
  cH2_1 := rfl; cH2b1 := rfl

/-- Native single-block input tape of `K12_CYC`: `l 0 1 [H2:0] 1^{p-2} 0 r`. -/
def k12_input (p : ℕ) (l r : Bits) : Tape 12 :=
  R kH2 (one 1 (false :: l)) (false :: one (p - 2) (false :: r))

/-- Prime exit tape of `K12_CYC`: `l 0 1^{p-1} 0 [H2b:0] r`. -/
def k12_prime_exit (p : ℕ) (l r : Bits) : Tape 12 :=
  R kH2b (false :: one (p - 1) (false :: l)) (false :: r)

/-- Composite exit tape of `K12_CYC`: `l [X:0] 1^d 0 1^{p-1-d} 0 r`. -/
def k12_comp_exit (p d : ℕ) (l r : Bits) : Tape 12 :=
  R kX l (false :: one d (false :: one (p - 1 - d) (false :: r)))

theorem k12_cyc_prime (fX0 fH2b0 : Option (Move 12)) {p : ℕ} (hp : p.Prime) (l r : Bits) :
    reaches (K12_CYC fX0 fH2b0) (view (k12_input p l r)) (view (k12_prime_exit p l r)) :=
  ((k12CycCore fX0 fH2b0).classify_from_H2 hp.two_le l r).1 hp |>.reaches

theorem k12_cyc_comp (fX0 fH2b0 : Option (Move 12)) {p : ℕ} (hp : 2 ≤ p) (hnp : ¬ p.Prime) (l r : Bits) :
    reaches (K12_CYC fX0 fH2b0) (view (k12_input p l r)) (view (k12_comp_exit p p.minFac l r)) :=
  ((k12CycCore fX0 fH2b0).classify_from_H2 hp l r).2 hnp |>.reaches

/-- Combined universal primality theorem for `K12_CYC` (zero drift, single-zero-safe, arbitrary `l, r`). -/
theorem k12_cyc_spec (fX0 fH2b0 : Option (Move 12)) {p : ℕ} (hp : 2 ≤ p) (l r : Bits) :
    (p.Prime → reaches (K12_CYC fX0 fH2b0) (view (k12_input p l r)) (view (k12_prime_exit p l r))) ∧
    (¬ p.Prime → reaches (K12_CYC fX0 fH2b0) (view (k12_input p l r)) (view (k12_comp_exit p p.minFac l r))) :=
  ⟨fun h => k12_cyc_prime fX0 fH2b0 h l r, fun h => k12_cyc_comp fX0 fH2b0 hp h l r⟩

/-! ## 4. `K12_GB15`: Parameterized 15-State (27-Cell) Goldbach Wrapper (`Free9`) -/

/-- The 9 completely arbitrary free non-halt cells of `K12_GB15` inside an 18-state machine. -/
structure Free9 where
  fO0 : Option (Move 18)
  fM0 : Option (Move 18)
  fX0 : Option (Move 18)
  fQ0 : Option (Move 18)
  fQ1 : Option (Move 18)
  fR0 : Option (Move 18)
  fR1 : Option (Move 18)
  fS0 : Option (Move 18)
  fS1 : Option (Move 18)

def sO   : Fin 18 := 0
def sM   : Fin 18 := 1
def sC   : Fin 18 := 2
def sTRa : Fin 18 := 3
def sTRb : Fin 18 := 4
def sBE  : Fin 18 := 5
def sTLa : Fin 18 := 6
def sTLb : Fin 18 := 7
def sEN  : Fin 18 := 8
def sR1  : Fin 18 := 9
def sLNa : Fin 18 := 10
def sLNb : Fin 18 := 11
def sX   : Fin 18 := 12
def sH2  : Fin 18 := 13
def sH2b : Fin 18 := 14
def sQ   : Fin 18 := 15
def sR   : Fin 18 := 16
def sS   : Fin 18 := 17

/-- Parameterized 18-state machine `K12_GB15 f`:
fixes the 15-state, 27-cell non-`Inner9` Goldbach core (`K12_CYC` + `O, M, C` 2-step boundary
and `H2b0 = 0RO` second-block handoff) and leaves all 9 remaining non-halt transitions arbitrary. -/
def K12_GB15 (f : Free9) : Machine 18 := ![
  (f.fO0,                     some (false, true,  sM)),   --  0: O   (???   0RM)
  (f.fM0,                     some (true,  true,  sC)),   --  1: M   (???   1RC)
  (none,                      some (false, true,  sH2b)), --  2: C   (---   0RH2b)
  (some (false, true,  sTRb), some (true,  true,  sTRa)), --  3: TRa (0RTRb 1RTRa)
  (some (true,  true,  sBE),  some (true,  true,  sTRb)), --  4: TRb (1RBE  1RTRb)
  (some (false, false, sLNa), some (false, false, sTLa)), --  5: BE  (0LLNa 0LTLa)
  (some (false, false, sTLb), some (true,  false, sTLa)), --  6: TLa (0LTLb 1LTLa)
  (some (true,  false, sEN),  some (true,  false, sTLb)), --  7: TLb (1LEN  1LTLb)
  (some (false, true,  sR1),  some (false, true,  sTRa)), --  8: EN  (0RR1  0RTRa)
  (some (false, false, sEN),  some (true,  true,  sR1)),  --  9: R1  (0LEN  1RR1)
  (some (false, false, sLNb), some (true,  false, sLNa)), -- 10: LNa (0LLNb 1LLNa)
  (some (true,  false, sX),   some (true,  false, sLNb)), -- 11: LNb (1LX   1LLNb)
  (f.fX0,                     some (true,  true,  sH2)),  -- 12: X   (???   1RH2)
  (some (false, true,  sH2b), some (true,  true,  sH2)),  -- 13: H2  (0RH2b 1RH2)
  (some (false, true,  sO),   some (false, true,  sBE)),  -- 14: H2b (0RO   0RBE)
  (f.fQ0,                     f.fQ1),                     -- 15: Q   (???   ???)
  (f.fR0,                     f.fR1),                     -- 16: R   (???   ???)
  (f.fS0,                     f.fS1)]                     -- 17: S   (???   ???)

def k12Gb15Core (f : Free9) : K12Core (K12_GB15 f) where
  qTRa := sTRa; qTRb := sTRb; qBE := sBE; qTLa := sTLa
  qTLb := sTLb; qEN := sEN; qR1 := sR1; qLNa := sLNa
  qLNb := sLNb; qX := sX; qH2 := sH2; qH2b := sH2b
  cTRa0 := rfl; cTRa1 := rfl; cTRb0 := rfl; cTRb1 := rfl
  cBE0 := rfl; cBE1 := rfl; cTLa0 := rfl; cTLa1 := rfl
  cTLb0 := rfl; cTLb1 := rfl; cEN0 := rfl; cEN1 := rfl
  cR1_0 := rfl; cR1_1 := rfl; cLNa0 := rfl; cLNa1 := rfl
  cLNb0 := rfl; cLNb1 := rfl; cX1 := rfl; cH2_0 := rfl
  cH2_1 := rfl; cH2b1 := rfl

theorem k12_gb15_sep : sO ≠ sC := by decide

/-- Exact 2-step boundary theorem for `K12_GB15 f`, independent of all 9 free cells `f`. -/
theorem k12_gb15_boundary (f : Free9) (q : ℕ) :
    run (K12_GB15 f) (pair sO 1 q) 2 = some (output sC (q + 1)) :=
  two_step (m := sM) rfl rfl q

theorem k12_gb15_boundary_reaches (f : Free9) (q : ℕ) :
    reaches (K12_GB15 f) (pair sO 1 q) (output sC (q + 1)) :=
  ⟨2, by decide, k12_gb15_boundary f q⟩

/-- Universal halt theorem for `K12_GB15 f`: `step M (output sC n) = none`. -/
theorem k12_gb15_halt (f : Free9) (n : ℕ) :
    step (K12_GB15 f) (output sC n) = none :=
  output_halt rfl n

/-- Single-block entry via `O1 → M1 → C1` into `K12_CYC`'s `roundH2b 2 (p - 2)`. -/
private theorem k12_gb15_enter_block (f : Free9) {p : ℕ} (hp : 2 ≤ p) (l r : Bits) :
    Run1 (K12_GB15 f)
      (R sO l (one (p + 1) (false :: r)))
      ((k12Gb15Core f).roundH2b 2 (p - 2) l r) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hO1 : act (K12_GB15 f) sO true = some (false, true, sM) := rfl
  have hM1 : act (K12_GB15 f) sM true = some (true, true, sC) := rfl
  have hC1 : act (K12_GB15 f) sC true = some (false, true, sH2b) := rfl
  have h1 := Go.stepR hO1 l (true :: true :: one m (false :: r))
  have h2 := Go.stepR hM1 (false :: l) (true :: one m (false :: r))
  have h3 := Go.stepR hC1 (true :: false :: l) (one m (false :: r))
  exact Run1.ofGo (by decide) ((h1.plus h2).plus h3)

/-- Single-block prime test + `H2b0 = 0RO` handoff to the right neighbor block. -/
private theorem k12_gb15_block_prime (f : Free9) {p : ℕ} (hp : p.Prime) (l r : Bits) :
    Run1 (K12_GB15 f)
      (R sO l (one (p + 1) (false :: r)))
      (R sO (false :: false :: one (p - 1) (false :: l)) r) := by
  have h2 : 2 ≤ p := hp.two_le
  have henter := k12_gb15_enter_block f h2 l r
  have hmin : 2 ≤ p.minFac := (Nat.minFac_prime hp.ne_one).two_le
  have hasc := ((k12Gb15Core f).ascend p l r (p - 2) 2 le_rfl (by omega) hmin).1 hp
  have hH2b0 : act (K12_GB15 f) sH2b false = some (false, true, sO) := rfl
  have hstep := Run.ofGo (Go.stepR hH2b0 (false :: one (p - 1) (false :: l)) r)
  exact (henter.trans_run hasc).trans_run hstep

/-- Single-block composite test exiting at `X0` with `d = p.minFac`. -/
private theorem k12_gb15_block_comp (f : Free9) {p : ℕ} (hp : 2 ≤ p) (hnp : ¬ p.Prime) (l r : Bits) :
    Run1 (K12_GB15 f)
      (R sO l (one (p + 1) (false :: r)))
      ((k12Gb15Core f).compExit p p.minFac l r) := by
  have henter := k12_gb15_enter_block f hp l r
  have hmin : 2 ≤ p.minFac := (Nat.minFac_prime (show p ≠ 1 by omega)).two_le
  have hasc := ((k12Gb15Core f).ascend p l r (p - 2) 2 le_rfl (by omega) hmin).2 hnp
  exact henter.trans_run hasc

/-- Double-prime exit tape at `O0`: `0 1^{p-1} 000 1^{q-1} 00 [O:0]`. -/
def k12_gb15_dpTape (p q : ℕ) : Tape 18 :=
  R sO (false :: false :: one (q - 1) (false :: false :: false :: one (p - 1) [false])) []

/-- Left-composite exit tape at `X0`: `[X:0] 1^d 0 1^{p-1-d} 0 1^{q+1} 0`. -/
def k12_gb15_lcTape (p d q : ℕ) : Tape 18 :=
  R sX [] (false :: one d (false :: one (p - 1 - d) (false :: one (q + 1) [false])))

/-- Right-composite exit tape at `X0`: `0 1^{p-1} 00 [X:0] 1^d 0 1^{q-1-d} 0`. -/
def k12_gb15_rcTape (p q d : ℕ) : Tape 18 :=
  R sX (false :: false :: one (p - 1) [false]) (false :: one d (false :: one (q - 1 - d) [false]))

/-- Universal double-prime exit of `K12_GB15 f`, independent of all 9 free cells `f`. -/
theorem k12_gb15_dp_exit (f : Free9) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    reaches (K12_GB15 f) (pair sO p q) (view (k12_gb15_dpTape p q)) := by
  have h1 := k12_gb15_block_prime f hp [] (one (q + 1) [false])
  have h2 := k12_gb15_block_prime f hq (false :: false :: one (p - 1) [false]) []
  have r := (h1.trans_run h2.run).reaches
  change reaches (K12_GB15 f) (view (pairTape sO p q [] [false])) (view (k12_gb15_dpTape p q)) at r
  rwa [view_pairTape allZero_nil (allZero_cons allZero_nil)] at r

/-- Universal left-composite exit of `K12_GB15 f`, independent of all 9 free cells `f`. -/
theorem k12_gb15_lc_exit (f : Free9) {p q : ℕ} (hp : 2 ≤ p) (_hq : 2 ≤ q) (hnp : ¬ p.Prime) :
    reaches (K12_GB15 f) (pair sO p q) (view (k12_gb15_lcTape p p.minFac q)) := by
  have h1 := k12_gb15_block_comp f hp hnp [] (one (q + 1) [false])
  have r := h1.reaches
  change reaches (K12_GB15 f) (view (pairTape sO p q [] [false]))
    (view (k12_gb15_lcTape p p.minFac q)) at r
  rwa [view_pairTape allZero_nil (allZero_cons allZero_nil)] at r

/-- Universal right-composite exit of `K12_GB15 f`, independent of all 9 free cells `f`. -/
theorem k12_gb15_rc_exit (f : Free9) {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) (hnq : ¬ q.Prime) :
    reaches (K12_GB15 f) (pair sO p q) (view (k12_gb15_rcTape p q q.minFac)) := by
  have h1 := k12_gb15_block_prime f hp [] (one (q + 1) [false])
  have h2 := k12_gb15_block_comp f hq hnq (false :: false :: one (p - 1) [false]) []
  have r := (h1.trans_run h2.run).reaches
  change reaches (K12_GB15 f) (view (pairTape sO p q [] [false]))
    (view (k12_gb15_rcTape p q q.minFac)) at r
  rwa [view_pairTape allZero_nil (allZero_cons allZero_nil)] at r

/-- Port-reduction theorem: `pairRules` for `K12_GB15 f` reduces to the 3 exit ports. -/
theorem k12_gb15_pairRules_of_ports (f : Free9)
    (hDP : ∀ p q : ℕ, p.Prime → q.Prime →
      reaches (K12_GB15 f) (view (k12_gb15_dpTape p q)) (pair sO (p + q) 2))
    (hLC : ∀ p q : ℕ, 2 ≤ p → 2 ≤ q → ¬ p.Prime →
      reaches (K12_GB15 f) (view (k12_gb15_lcTape p p.minFac q)) (pair sO (p - 1) (q + 1)))
    (hRC : ∀ p q : ℕ, p.Prime → 2 ≤ q → ¬ q.Prime →
      reaches (K12_GB15 f) (view (k12_gb15_rcTape p q q.minFac)) (pair sO (p - 1) (q + 1))) :
    pairRules (K12_GB15 f) sO := by
  intro p q hp hq
  constructor
  · rintro ⟨hp', hq'⟩
    exact (k12_gb15_dp_exit f hp' hq').trans (hDP p q hp' hq')
  · intro hnot
    by_cases hp' : p.Prime
    · have hnq : ¬ q.Prime := fun hq' => hnot ⟨hp', hq'⟩
      exact (k12_gb15_rc_exit f hp' hq hnq).trans (hRC p q hp' hq hnq)
    · exact (k12_gb15_lc_exit f hp hq hp').trans (hLC p q hp hq hp')

/-- Definitional type-compatibility bridge matching `OfficialTemplate.lean.txt`'s `let`-bound statement. -/
theorem k12_gb15_official_compat (f : Free9) :
    (let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    let step := fun {k : ℕ} (M : Machine k) (c : Config k) =>
      let row := M c.1
      ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
        let displacement : ℤ := if right then 1 else -1
        (q, fun i =>
          let j := i + displacement
          if j = 0 then bit else c.2 j)
    let run := fun {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) =>
      Nat.rec (motive := fun _ => Option (Config k)) (some c)
        (fun _ previous => previous.bind (step M)) t
    let pair := fun {k : ℕ} (entry : Fin k) (p q : ℕ) =>
      (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
        ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
    let output := fun {k : ℕ} (stop : Fin k) (n : ℕ) =>
      (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
    let reaches := fun {k : ℕ} (M : Machine k) (c d : Config k) =>
      ∃ t : ℕ, 0 < t ∧ run M c t = some d
    let M : Machine 18 := K12_GB15 f
    sO ≠ sC ∧
    (∀ q : ℕ, 2 ≤ q → reaches M (pair sO 1 q) (output sC (q + 1))) ∧
    ∀ n : ℕ, step M (output sC n) = none) :=
  ⟨k12_gb15_sep, fun q _ => k12_gb15_boundary_reaches f q, k12_gb15_halt f⟩

/-! ## 5. Axiom Audit -/

#print axioms lf8_div_spec
#print axioms lf8_div_guarded
#print axioms k12_cyc_prime
#print axioms k12_cyc_comp
#print axioms k12_cyc_spec
#print axioms k12_gb15_sep
#print axioms k12_gb15_boundary
#print axioms k12_gb15_boundary_reaches
#print axioms k12_gb15_halt
#print axioms k12_gb15_dp_exit
#print axioms k12_gb15_lc_exit
#print axioms k12_gb15_rc_exit
#print axioms k12_gb15_pairRules_of_ports
#print axioms k12_gb15_official_compat

end Goldbach18NonInner9
