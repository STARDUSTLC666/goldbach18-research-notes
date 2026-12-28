import Mathlib

/-!
# FastCoreSkeleton.lean (Apache-2.0 Research Note)

Reusable Lean 4.36.0 proof skeleton for `L-goldbach-tm-goldbach18-behavior-challenge`
(NOT a full 18-state solution; downward trial-division core adapted from Google DeepMind Cryptids
`Core12` / `CatalanMersenne16` / `Goldbach19`, Apache-2.0).
Covers:
- Exact template-compatible semantics (`Config`, `Move`, `Row`, `Machine`, `step`, `run`,
  `blank`, `pair`, `output`, `reaches`, `pairRules`, `Spec`) and direct bridge to
  `Conjectures.Goldbach.TmGoldbach18BehaviorChallenge`.
- Finite zipper `Tape k` with `allZero`-padded `pairTape`, `vacant`, `Go`, `sweepL`, `sweepR`,
  `iterate_sound`, `two_step`, `output_halt`.
- Unified parameterized `FastCore` (`bi, bj, bk : Bool`) covering ALL 8 `(i, j, k)` variants
  (`FastCore` `k=1` and `FastCore0` `k=0`, all 4 `(i, j)` polarities) directly in unreflected
  coordinates with zero reflection/ListBlank overhead.
- Exact `dpTape`, `lcTape`, `rcTape` exits, `pairRules_of_ports`, and `Flexible` helper.
- Zero `sorry`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Goldbach18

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

/-! ## Unified Parameterized FastCore (`bi, bj, bk : Bool`)

Covers all 8 `(i, j, k)` variants of the 13-state downward trial-division core:
- `k = true`  (`FastCore`):  `K` writes `1` on divisor exit (`... 0 1 0` on prime)
- `k = false` (`FastCore0`): `K` writes `0` on divisor exit (`... 0 0 0` on prime)
- `i, j ∈ {false, true}`: all 4 internal temporary-symbol polarities.
-/

structure FastCore {k : ℕ} (M : Machine k) where
  bi : Bool
  bj : Bool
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
  qX : Fin k
  cO1 : act M qO true  = some (false, true,  qM)
  cM1 : act M qM true  = some (true,  true,  qC)
  cM0 : act M qM false = some (bj,    false, qG)
  cC1 : act M qC true  = some (false, true,  qB)
  cB1 : act M qB true  = some (false, true,  qB)
  cB0 : act M qB false = some (false, false, qM)
  cG0 : act M qG false = some (!bj,   false, qG)
  cG1 : act M qG true  = some (bi,    false, qH)
  cH1 : act M qH true  = some (!bi,   false, qH)
  cH0 : act M qH false = some (!bi,   false, qI)
  cI1 : act M qI true  = some (false, true,  qL)
  cI0 : act M qI false = some (false, true,  qA)
  cL1 : act M qL (!bi) = some (true,  true,  qL)
  cL0 : act M qL bi    = some (true,  true,  qF)
  cF1 : act M qF (!bj) = some (false, true,  qF)
  cF0 : act M qF bj    = some (true,  false, qM)
  cA1 : act M qA (!bi) = some (true,  true,  qA)
  cA0 : act M qA bi    = some (false, true,  qK)
  cK1 : act M qK (!bj) = some (true,  true,  qN)
  cK0 : act M qK bj    = some (bk,    true,  qX)
  cN1 : act M qN (!bj) = some (false, true,  qN)
  cN0 : act M qN bj    = some (false, true,  qB)
  cX0 : act M qX false = some (false, true,  qO)

namespace FastCore
variable {k : ℕ} {M : Machine k} (c : FastCore M)

def ctr (a b : ℕ) (r : Bits) : Bits :=
  rep (!c.bj) b (c.bj :: one a (false :: r))

def passR (a b s : ℕ) (r : Bits) : Bits :=
  rep (!c.bi) s (c.bi :: c.ctr a b r)

def entryCfg (b : ℕ) (l r : Bits) : Tape k :=
  R c.qO (false :: l) (one (b + 3) (false :: r))

def roundCfg (a b t : ℕ) (l r : Bits) : Tape k :=
  L c.qB (false :: zero (a + b + 1) (true :: false :: one t (false :: l))) r

def passCfg (a b s t : ℕ) (l r : Bits) : Tape k :=
  L c.qI (one t (false :: l)) (c.passR a b s r)

def exitCfg (a s : ℕ) (l r : Bits) : Tape k :=
  R c.qK (false :: one s (false :: l)) (c.bj :: one a (false :: r))

def atX (a s : ℕ) (l r : Bits) : Tape k :=
  R c.qX (c.bk :: false :: one s (false :: l)) (one a (false :: r))

theorem entry_run (b : ℕ) (l r : Bits) :
    Run1 M (c.entryCfg b l r) (c.roundCfg 0 b 0 l r) := by
  have h1 := Go.stepR c.cO1 (false :: l) (one (b + 2) (false :: r))
  have h2 := Go.stepR c.cM1 (false :: false :: l) (one (b + 1) (false :: r))
  have h3 := Go.stepR c.cC1 (true :: false :: false :: l) (one b (false :: r))
  have h4 := Go.sweepR c.cB1 b (false :: true :: false :: false :: l) (false :: r)
  have h := ((h1.plus h2).plus h3).plus h4
  rw [rep_push] at h
  refine ⟨1 + 1 + 1 + b, by omega, ?_⟩
  unfold entryCfg roundCfg
  rw [Nat.zero_add]
  exact h

theorem round_setup (a b t : ℕ) (l r : Bits) :
    Run M (c.roundCfg a b t l r) (c.passCfg 0 (a + b) 1 t l r) := by
  let L0 := true :: false :: one t (false :: l)
  have h1 := Go.stepL c.cB0 (false :: zero (a + b) L0) r
  have h2 := Go.stepL c.cM0 (zero (a + b) L0) (false :: r)
  have h3 := Go.sweepL c.cG0 (a + b) L0 (c.bj :: false :: r)
  have h4 := Go.stepL c.cG1 (false :: one t (false :: l)) (rep (!c.bj) (a + b) (c.bj :: false :: r))
  have h5 := Go.stepL c.cH0 (one t (false :: l)) (c.bi :: rep (!c.bj) (a + b) (c.bj :: false :: r))
  exact Run.ofGo ((((h1.plus h2).plus h3).plus h4).plus h5)

theorem pass_step (a b s t : ℕ) (l r : Bits) :
    Run M (c.passCfg a (b + 1) s (t + 1) l r) (c.passCfg (a + 1) b (s + 1) t l r) := by
  let Lt := one t (false :: l)
  let Rtail := one a (false :: r)
  have h1 := Go.stepR c.cI1 Lt (c.passR a (b + 1) s r)
  have h2 := Go.sweepR c.cL1 s (false :: Lt) (c.bi :: c.ctr a (b + 1) r)
  have h3 := Go.stepR c.cL0 (one s (false :: Lt)) (c.ctr a (b + 1) r)
  have h4 := Go.sweepR c.cF1 (b + 1) (true :: one s (false :: Lt)) (c.bj :: Rtail)
  have h5 := Go.stepL c.cF0 (false :: zero b (true :: one s (false :: Lt))) Rtail
  have h6 := Go.stepL c.cM0 (zero b (true :: one s (false :: Lt))) (true :: Rtail)
  have h7 := Go.sweepL c.cG0 b (true :: one s (false :: Lt)) (c.bj :: true :: Rtail)
  have h8 := Go.stepL c.cG1 (one s (false :: Lt)) (c.ctr (a + 1) b r)
  have h9 := Go.sweepL c.cH1 s (false :: Lt) (c.bi :: c.ctr (a + 1) b r)
  have h10 := Go.stepL c.cH0 Lt (c.passR (a + 1) b s r)
  have h45 : Go M (b + 1 + 1)
      (R c.qF (true :: one s (false :: Lt)) (c.ctr a (b + 1) r))
      (L c.qM (false :: zero b (true :: one s (false :: Lt))) (true :: Rtail)) :=
    h4.plus h5
  exact Run.ofGo (((((((h1.plus h2).plus h3).plus h45).plus h6).plus h7).plus h8).plus h9 |>.plus h10)

theorem pass_wrap (a s t : ℕ) (l r : Bits) :
    Run M (c.passCfg a 0 s (t + 1) l r) (c.passCfg 0 a (s + 1) t l r) := by
  let Lt := one t (false :: l)
  let Rtail := one a (false :: r)
  have h1 := Go.stepR c.cI1 Lt (c.passR a 0 s r)
  have h2 := Go.sweepR c.cL1 s (false :: Lt) (c.bi :: c.bj :: Rtail)
  have h3 := Go.stepR c.cL0 (one s (false :: Lt)) (c.bj :: Rtail)
  have h4 := Go.stepL c.cF0 (true :: one s (false :: Lt)) Rtail
  have h5 := Go.stepR c.cM1 (one s (false :: Lt)) (true :: Rtail)
  have h6 := Go.stepR c.cC1 (true :: one s (false :: Lt)) Rtail
  have h7 := Go.sweepR c.cB1 a (false :: true :: one s (false :: Lt)) (false :: r)
  rw [rep_push] at h7
  have h8 := Go.stepL c.cB0 (false :: zero a (true :: one s (false :: Lt))) r
  have h9 := Go.stepL c.cM0 (zero a (true :: one s (false :: Lt))) (false :: r)
  have h10 := Go.sweepL c.cG0 a (true :: one s (false :: Lt)) (c.bj :: false :: r)
  have h11 := Go.stepL c.cG1 (one s (false :: Lt)) (c.ctr 0 a r)
  have h12 := Go.sweepL c.cH1 s (false :: Lt) (c.bi :: c.ctr 0 a r)
  have h13 := Go.stepL c.cH0 Lt (c.passR 0 a s r)
  exact Run.ofGo ((((((((((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7).plus h8).plus h9).plus h10).plus h11).plus h12).plus h13)

private theorem succ_mod_lt {m e : ℕ} (h : m % e + 1 < e) : (m + 1) % e = m % e + 1 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < e by omega), Nat.mod_eq_of_lt h]

private theorem succ_mod_eq {m e : ℕ} (h : m % e + 1 = e) : (m + 1) % e = 0 := by
  rcases Nat.lt_or_ge 1 e with h1 | h1
  · rw [Nat.add_mod, Nat.mod_eq_of_lt h1, h, Nat.mod_self]
  · have he : e = 1 := by omega
    subst he
    exact Nat.mod_one _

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
  have h1 := Go.stepR c.cI0 l (c.passR a 0 s r)
  have h2 := Go.sweepR c.cA1 s (false :: l) (c.bi :: c.bj :: one a (false :: r))
  have h3 := Go.stepR c.cA0 (one s (false :: l)) (c.bj :: one a (false :: r))
  exact Run.ofGo ((h1.plus h2).plus h3)

theorem end_next (a b s : ℕ) (l r : Bits) :
    Run M (c.passCfg a (b + 1) s 0 l r) (c.roundCfg a b s l r) := by
  let Rtail := one a (false :: r)
  have h1 := Go.stepR c.cI0 l (c.passR a (b + 1) s r)
  have h2 := Go.sweepR c.cA1 s (false :: l) (c.bi :: c.ctr a (b + 1) r)
  have h3 := Go.stepR c.cA0 (one s (false :: l)) (c.ctr a (b + 1) r)
  have h4 := Go.stepR c.cK1 (false :: one s (false :: l)) (rep (!c.bj) b (c.bj :: Rtail))
  have h5 := Go.sweepR c.cN1 b (true :: false :: one s (false :: l)) (c.bj :: Rtail)
  have h6 := Go.stepR c.cN0 (zero b (true :: false :: one s (false :: l))) Rtail
  have h7 := Go.sweepR c.cB1 a (false :: zero b (true :: false :: one s (false :: l))) (false :: r)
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

theorem rounds (e : ℕ) : ∀ (a b t : ℕ) (l r : Bits), a + b = e →
    ∃ j, j ≤ e ∧ (j + 1) ∣ (e + t + 2) ∧ (∀ i, j < i → i ≤ e → ¬ (i + 1) ∣ (e + t + 2)) ∧
      Run M (c.roundCfg a b t l r) (c.exitCfg j (e + t + 1 - j) l r) := by
  induction e with
  | zero =>
    intro a b t l r hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    refine ⟨0, Nat.le_refl 0, Nat.one_dvd _, fun i h1 h2 => absurd h1 (by omega), ?_⟩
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

theorem toX (a s : ℕ) (l r : Bits) : Run M (c.exitCfg a s l r) (c.atX a s l r) :=
  Run.ofGo (Go.stepR c.cK0 _ _)

theorem fast (b : ℕ) (l r : Bits) :
    ∃ j, j ≤ b ∧ (j + 1) ∣ (b + 2) ∧ (∀ i, j < i → i ≤ b → ¬ (i + 1) ∣ (b + 2)) ∧
      Run1 M (c.entryCfg b l r) (c.atX j (b + 1 - j) l r) := by
  obtain ⟨j, hj, hd, hm, hr⟩ := c.rounds b 0 b 0 l r (Nat.zero_add b)
  exact ⟨j, hj, hd, hm, (c.entry_run b l r).trans_run (hr.trans (c.toX _ _ l r))⟩

theorem prime (b : ℕ) (hp : (b + 2).Prime) (l r : Bits) :
    Run1 M (c.entryCfg b l r)
      (R c.qO (false :: c.bk :: false :: one (b + 1) (false :: l)) r) := by
  obtain ⟨j, hj, hd, _, hr⟩ := c.fast b l r
  have h1 : j + 1 = 1 ∨ j + 1 = b + 2 := (Nat.dvd_prime hp).1 hd
  have hj0 : j = 0 := by omega
  subst hj0
  rw [Nat.sub_zero] at hr
  exact hr.trans_run (Run.ofGo (Go.stepR c.cX0 _ _))

theorem compositeDivisor (b : ℕ) (hc : ¬ (b + 2).Prime) (l r : Bits) :
    ∃ j s, j + s = b ∧ j + 2 ≤ s ∧ (j + 2) ∣ (b + 2) ∧
      Run1 M (c.entryCfg b l r) (c.atX (j + 1) s l r) := by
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

/-! ### Exact two-block exit tapes (for both `k = true` and `k = false`) -/

/-- Double-prime exit tape at `qO`: `1^{p-1} 0 bk 0 1^{q-1} 0 bk 0 [0]`. -/
def dpTape (p q : ℕ) : Tape k :=
  R c.qO (false :: c.bk :: false :: one (q - 1)
    (false :: c.bk :: false :: one (p - 1) [false])) [false]

/-- Left-composite exit tape at `qX`: `1^s 0 bk [1] 1^j 0 1^{q+1} 0`, where `j + s = p - 2`, `j + 2 ≤ s`. -/
def lcTape (j s q : ℕ) : Tape k :=
  R c.qX (c.bk :: false :: one s [false]) (true :: one j (false :: one (q + 1) [false]))

/-- Right-composite exit tape at `qX`: `1^{p-1} 0 bk 0 1^s 0 bk [1] 1^j 0`, where `j + s = q - 2`, `j + 2 ≤ s`. -/
def rcTape (p j s : ℕ) : Tape k :=
  R c.qX (c.bk :: false :: one s (false :: c.bk :: false :: one (p - 1) [false]))
    (true :: one j [false])

theorem leftPrime (a b : ℕ) (hp : (a + 2).Prime) :
    Run1 M (pairTape c.qO (a + 2) (b + 2) [] [])
      (c.entryCfg b (c.bk :: false :: one (a + 1) [false]) []) := by
  exact c.prime a hp [] (one (b + 3) [false])

theorem bothPrime (a b : ℕ) (hp : (a + 2).Prime) (hq : (b + 2).Prime) :
    Run1 M (pairTape c.qO (a + 2) (b + 2) [] []) (c.dpTape (a + 2) (b + 2)) := by
  have h1 := c.leftPrime a b hp
  have h2 := c.prime b hq (c.bk :: false :: one (a + 1) [false]) []
  exact h1.trans_run h2.run

theorem leftComposite (a b : ℕ) (hc : ¬ (a + 2).Prime) :
    ∃ j s, j + s = a ∧ j + 2 ≤ s ∧
      Run1 M (pairTape c.qO (a + 2) (b + 2) [] []) (c.lcTape j s (b + 2)) := by
  obtain ⟨j, s, he, hl, _, hr⟩ := c.compositeDivisor a hc [] (one (b + 3) [false])
  exact ⟨j, s, he, hl, hr⟩

theorem rightComposite (a b : ℕ) (hp : (a + 2).Prime) (hc : ¬ (b + 2).Prime) :
    ∃ j s, j + s = b ∧ j + 2 ≤ s ∧
      Run1 M (pairTape c.qO (a + 2) (b + 2) [] []) (c.rcTape (a + 2) j s) := by
  obtain ⟨j, s, he, hl, _, hr⟩ := c.compositeDivisor b hc (c.bk :: false :: one (a + 1) [false]) []
  exact ⟨j, s, he, hl, (c.leftPrime a b hp).trans_run hr.run⟩

/-- Direct reduction of `pairRules M c.qO` to the 3 controller exit proofs. -/
theorem pairRules_of_ports
    (hDP : ∀ p q : ℕ, p.Prime → q.Prime →
      reaches M (view (c.dpTape p q)) (pair c.qO (p + q) 2))
    (hLC : ∀ p q j s : ℕ, 2 ≤ p → 2 ≤ q → ¬ p.Prime → j + s = p - 2 → j + 2 ≤ s →
      reaches M (view (c.lcTape j s q)) (pair c.qO (p - 1) (q + 1)))
    (hRC : ∀ p q j s : ℕ, p.Prime → 2 ≤ q → ¬ q.Prime → j + s = q - 2 → j + 2 ≤ s →
      reaches M (view (c.rcTape p j s)) (pair c.qO (p - 1) (q + 1))) :
    pairRules M c.qO := by
  intro p q hp hq
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hview : view (pairTape c.qO (a + 2) (b + 2) [] []) = pair c.qO (a + 2) (b + 2) :=
    view_pairTape allZero_nil allZero_nil
  constructor
  · rintro ⟨hp', hq'⟩
    have r := (c.bothPrime a b hp' hq').reaches
    rw [hview] at r
    exact r.trans (hDP (a + 2) (b + 2) hp' hq')
  · intro hnot
    by_cases hp' : (a + 2).Prime
    · have hq' : ¬ (b + 2).Prime := fun hq' => hnot ⟨hp', hq'⟩
      obtain ⟨j, s, he, hl, hr⟩ := c.rightComposite a b hp' hq'
      have r := hr.reaches
      rw [hview] at r
      exact r.trans (hRC (a + 2) (b + 2) j s hp' hq hq' (by omega) hl)
    · obtain ⟨j, s, he, hl, hr⟩ := c.leftComposite a b hp'
      have r := hr.reaches
      rw [hview] at r
      exact r.trans (hLC (a + 2) (b + 2) j s hp hq hp' (by omega) hl)

end FastCore

/-! ### Flexible pairRules helper (in case a machine shifts over non-minimal prime pairs) -/

section Flexible
variable {k : ℕ} {M : Machine k} {e : Fin k}

def Both (p q : ℕ) : Prop := p.Prime ∧ q.Prime
def Split (p q : ℕ) : Prop := ∃ a b : ℕ, Both a b ∧ a ≤ p ∧ a + b = p + q
def Lower (p q : ℕ) : Prop := ∃ a b : ℕ, Both a b ∧ a < p ∧ a + b = p + q

def Flexible (M : Machine k) (e : Fin k) : Prop :=
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    (¬ Both p q → reaches M (pair e p q) (pair e (p - 1) (q + 1))) ∧
    (Both p q → reaches M (pair e p q) (pair e (p + q) 2) ∨
      (Lower p q ∧ reaches M (pair e p q) (pair e (p - 1) (q + 1))))

theorem pairRules_of_flexible (r : Flexible M e) : pairRules M e := by
  have hmerge : ∀ p q, 2 ≤ q → Split p q → reaches M (pair e p q) (pair e (p + q) 2) := by
    intro p
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro q hq hsp
      have hp : 2 ≤ p := by obtain ⟨a, _, hab, hle, _⟩ := hsp; exact hab.1.two_le.trans hle
      have next (low : Lower p q) (sh : reaches M (pair e p q) (pair e (p - 1) (q + 1))) :
          reaches M (pair e p q) (pair e (p + q) 2) := by
        have hsp' : Split (p - 1) (q + 1) := by
          obtain ⟨a, b, hab, hlt, heq⟩ := low; exact ⟨a, b, hab, by omega, by omega⟩
        have g := ih (p - 1) (by omega) (q + 1) (by omega) hsp'
        rw [show p - 1 + (q + 1) = p + q by omega] at g
        exact sh.trans g
      by_cases both : Both p q
      · rcases (r p q hp hq).2 both with done | ⟨low, sh⟩
        · exact done
        · exact next low sh
      · have low : Lower p q := by
          obtain ⟨a, b, hab, hle, heq⟩ := hsp
          refine ⟨a, b, hab, lt_of_le_of_ne hle ?_, heq⟩
          intro hpa; subst hpa
          have hqb : b = q := by omega
          subst hqb; exact both hab
        exact next low ((r p q hp hq).1 both)
  intro p q hp hq
  exact ⟨fun both => hmerge p q hq ⟨p, q, both, le_rfl, rfl⟩, (r p q hp hq).1⟩

end Flexible

/-! ### Exact bridge to OfficialTemplate.lean.txt statement -/

theorem spec_to_official (M : Machine 18) (entry stop : Fin 18)
    (h : Spec M (0 : Fin 18) entry stop) :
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
    let blank := fun {k : ℕ} (start : Fin k) => (start, fun _ : ℤ => false)
    let pair := fun {k : ℕ} (entry : Fin k) (p q : ℕ) =>
      (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
        ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
    let output := fun {k : ℕ} (stop : Fin k) (n : ℕ) =>
      (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
    let reaches := fun {k : ℕ} (M : Machine k) (c d : Config k) =>
      ∃ t : ℕ, 0 < t ∧ run M c t = some d
    let pairRules := fun {k : ℕ} (M : Machine k) (entry : Fin k) =>
      ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
        (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
        (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))
    ∃ (M : Machine 18) (entry stop : Fin 18),
      entry ≠ stop ∧
      reaches M (blank (0 : Fin 18)) (pair entry 2 2) ∧
      pairRules M entry ∧
      (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) ∧
      ∀ n : ℕ, step M (output stop n) = none) :=
  ⟨M, entry, stop, h.sep, h.boot, h.rules, h.boundary, h.halt⟩

#print axioms FastCore.bothPrime
#print axioms FastCore.leftComposite
#print axioms FastCore.rightComposite
#print axioms FastCore.pairRules_of_ports
#print axioms pairRules_of_flexible
#print axioms spec_to_official

end Goldbach18
