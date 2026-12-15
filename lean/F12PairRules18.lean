import Mathlib

/-!
# F12PairRules18: Complete 18-State Universal `pairRules` Machine on the 12-State `f12_k1` Core

Open research note (Apache-2.0) for `L-goldbach-tm-goldbach18-behavior-challenge` (NOT a full solution
to the 18-state challenge — boundary `C(1, q)` and blank-tape boot are NOT satisfied;
`pass_boundary_obstruction` proves `C(1, q)` instead transitions to `pair entry (q + 2) 0`).

## Summary of Formalized Theorems
1. **`Fresh12` (`f12_k1`) 12-state (22-cell) clean-tape primality core** eliminating state `C`
   (`O1 = 1RL`, `M1 = 1RB` in `(i=1, j=1)` polarity; downward trial division adapted from
   Cryptids `Core12` / `Goldbach19`, Apache-2.0):
   - `f12_core_exits`: universal clean-tape exits (`DP` at `O0`, `LC`/`RC` at `P1`, and 11-step
     `B(1, q)` at `P1`) for ALL `p, q ≥ 2`, independent of all 14 free controller/halt cells.
2. **18-state machine `M` (`PASS #1`, 13 non-halt controller cells + `C0 = ---`)**:
   - `pass_sep`: `entry ≠ stop` (`14 ≠ 2`).
   - `pass_pairRules`: **complete universal `pairRules M entry`** for ALL `p, q ≥ 2`:
     - `p.Prime ∧ q.Prime → reaches M (pair entry p q) (pair entry (p + q) 2)`
     - `¬(p.Prime ∧ q.Prime) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1))`
   - `pass_pairRules_official`: exact type match against `OfficialTemplate.lean.txt`'s `let`-bound
     semantics (`Config`, `Move`, `Row`, `Machine`, `step`, `run`, `pair`, `output`, `reaches`,
     `pairRules`).
   - `pass_halt`: `∀ n : ℕ, step M (output stop n) = none`.
   - `pass_boundary_obstruction`: `∀ q : ℕ, run M (pair entry 1 q) (2 * q + 30) = some (pair entry (q + 2) 0)`.

Self-contained (`import Mathlib` only), zero `sorry`, zero `native_decide`, standard axioms only
(`[propext, Classical.choice, Quot.sound]`).
-/

namespace Goldbach18F12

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
theorem allZero_tail {l : Bits} (h : AllZero l) : AllZero l.tail := by
  intro j
  cases l with
  | nil => rfl
  | cons x xs => exact h (j + 1)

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

/-- Canonical two-block tape `1^{p+1} 0 1^{q+1}` with arbitrary all-zero padding `l, r`. -/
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

/-! ## Part 1: Parameterized 12-State Clean-Tape `f12_k1` Core (`Fresh12`, `bk = true`)

Only 22 transitions in 12 states (`A, B, F, G, H, I, K, L, M, N, O, P`) are constrained;
all remaining 14 cells (states `C, D, E, J, Q, R` plus `O0, P1`) are completely arbitrary.
-/

structure Fresh12Clean {k : ℕ} (M : Machine k) where
  qA : Fin k
  qB : Fin k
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
  cF0 : act M qF false = some (false, true,  qF)
  cF1 : act M qF true  = some (true,  false, qM)
  cG0 : act M qG false = some (false, false, qG)
  cG1 : act M qG true  = some (true,  false, qH)
  cH0 : act M qH false = some (false, false, qH)
  cH1 : act M qH true  = some (false, false, qI)
  cI0 : act M qI false = some (false, true,  qA)
  cI1 : act M qI true  = some (true,  true,  qL)
  cK0 : act M qK false = some (true,  true,  qN)
  cK1 : act M qK true  = some (true,  true,  qP)
  cL0 : act M qL false = some (false, true,  qL)
  cL1 : act M qL true  = some (true,  true,  qF)
  cM0 : act M qM false = some (true,  false, qG)
  cM1 : act M qM true  = some (true,  true,  qB)
  cN0 : act M qN false = some (false, true,  qN)
  cN1 : act M qN true  = some (false, true,  qB)
  cO1 : act M qO true  = some (true,  true,  qL)
  cP0 : act M qP false = some (false, true,  qO)

namespace Fresh12Clean
variable {k : ℕ} {M : Machine k} (c : Fresh12Clean M)

def ctr (a b : ℕ) (r : Bits) : Bits := zero b (true :: one a (false :: r))
def passR (a b s : ℕ) (r : Bits) : Bits := zero s (true :: ctr a b r)
def entryCfg (b : ℕ) (l r : Bits) : Tape k := R c.qO (false :: l) (one (b + 3) (false :: r))
def roundCfg (a b t : ℕ) (l r : Bits) : Tape k :=
  L c.qB (false :: zero (a + b + 1) (true :: one (t + 1) (false :: l))) r
def passCfg (a b s t : ℕ) (l r : Bits) : Tape k := L c.qI (one t (false :: l)) (passR a b s r)
def exitCfg (a s : ℕ) (l r : Bits) : Tape k :=
  R c.qK (one (s + 1) (false :: l)) (true :: one a (false :: r))
def atP (a s : ℕ) (l r : Bits) : Tape k :=
  R c.qP (one (s + 2) (false :: l)) (one a (false :: r))

theorem entry_run (b : ℕ) (l r : Bits) :
    Run1 M (c.entryCfg b l r) (c.roundCfg 0 b 0 l r) := by
  have h1 := Go.stepR c.cO1 (false :: l) (one (b + 2) (false :: r))
  have h2 := Go.stepR c.cL1 (true :: false :: l) (one (b + 1) (false :: r))
  have h3 := Go.stepL c.cF1 (true :: true :: false :: l) (one b (false :: r))
  have h4 := Go.stepR c.cM1 (true :: false :: l) (true :: one b (false :: r))
  have h5 := Go.sweepR c.cB1 (b + 1) (true :: true :: false :: l) (false :: r)
  have h := (((h1.plus h2).plus h3).plus h4).plus h5
  refine ⟨1 + 1 + 1 + 1 + (b + 1), by omega, ?_⟩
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

theorem pass_wrap (a s t : ℕ) (l r : Bits) :
    Run M (c.passCfg a 0 s (t + 1) l r) (c.passCfg 0 a (s + 1) t l r) := by
  let Lt := one t (false :: l)
  let Rtail := one a (false :: r)
  have h1 := Go.stepR c.cI1 Lt (passR a 0 s r)
  have h2 := Go.sweepR c.cL0 s (true :: Lt) (true :: true :: Rtail)
  have h3 := Go.stepR c.cL1 (zero s (true :: Lt)) (true :: Rtail)
  have h4 := Go.stepL c.cF1 (true :: zero s (true :: Lt)) Rtail
  have h5 := Go.stepR c.cM1 (zero s (true :: Lt)) (true :: Rtail)
  have h6 := Go.sweepR c.cB1 (a + 1) (true :: zero s (true :: Lt)) (false :: r)
  have h7 := Go.stepL c.cB0 (false :: zero a (true :: zero s (true :: Lt))) r
  have h8 := Go.stepL c.cM0 (zero a (true :: zero s (true :: Lt))) (false :: r)
  have h9 := Go.sweepL c.cG0 a (true :: zero s (true :: Lt)) (true :: false :: r)
  have h10 := Go.stepL c.cG1 (zero s (true :: Lt)) (ctr 0 a r)
  have h11 := Go.sweepL c.cH0 s (true :: Lt) (true :: ctr 0 a r)
  have h12 := Go.stepL c.cH1 Lt (passR 0 a s r)
  exact Run.ofGo (((((((((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7).plus h8).plus h9).plus h10).plus h11).plus h12)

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

theorem toP (a s : ℕ) (l r : Bits) : Run M (c.exitCfg a s l r) (c.atP a s l r) :=
  Run.ofGo (Go.stepR c.cK1 _ _)

theorem fast (b : ℕ) (l r : Bits) :
    ∃ j, j ≤ b ∧ (j + 1) ∣ (b + 2) ∧ (∀ i, j < i → i ≤ b → ¬ (i + 1) ∣ (b + 2)) ∧
      Run1 M (c.entryCfg b l r) (c.atP j (b + 1 - j) l r) := by
  obtain ⟨j, hj, hd, hm, hr⟩ := c.rounds b 0 b 0 l r (Nat.zero_add b)
  exact ⟨j, hj, hd, hm, (c.entry_run b l r).trans_run (hr.trans (c.toP _ _ l r))⟩

theorem prime (b : ℕ) (hp : (b + 2).Prime) (l r : Bits) :
    Run1 M (c.entryCfg b l r)
      (R c.qO (false :: one (b + 3) (false :: l)) r) := by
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

/-- Clean double-prime exit tape at `qO`: `1^{p+1} 0 1^{q+1} 0 [0]`. -/
def dpTape (p q : ℕ) : Tape k :=
  R c.qO (false :: one (q + 1) (false :: one (p + 1) [false])) []

/-- Clean left-composite exit tape at `qP`: `1^{s+2} [1] 1^j 0 1^{q+1} 0` (`j + s = p - 2`). -/
def lcTape (j s q : ℕ) : Tape k :=
  R c.qP (one (s + 2) [false]) (one (j + 1) (false :: one (q + 1) [false]))

/-- Clean right-composite exit tape at `qP`: `1^{p+1} 0 1^{s+2} [1] 1^j 0` (`j + s = q - 2`). -/
def rcTape (p j s : ℕ) : Tape k :=
  R c.qP (one (s + 2) (false :: one (p + 1) [false])) (one (j + 1) [false])

/-- 11-step boundary exit tape at `qP`: `1 1 1 [1] 1^q 0`. -/
def bndTape (q : ℕ) : Tape k :=
  R c.qP (one 3 [false, false]) (one (q + 1) [false])

theorem boundary11 (q : ℕ) :
    Go M 11 (pairTape c.qO 1 q [false, false] [false]) (c.bndTape q) := by
  let Rq := one q [false]
  have h1 := Go.stepR c.cO1 [false, false] (true :: false :: true :: Rq)
  have h2 := Go.stepR c.cL1 [true, false, false] (false :: true :: Rq)
  have h3 := Go.stepR c.cF0 [true, true, false, false] (true :: Rq)
  have h4 := Go.stepL c.cF1 [false, true, true, false, false] Rq
  have h5 := Go.stepL c.cM0 [true, true, false, false] (true :: Rq)
  have h6 := Go.stepL c.cG1 [true, false, false] (true :: true :: Rq)
  have h7 := Go.stepL c.cH1 [false, false] (true :: true :: true :: Rq)
  have h8 := Go.stepR c.cI0 [false] (false :: true :: true :: true :: Rq)
  have h9 := Go.stepR c.cA0 [false, false] (true :: true :: true :: Rq)
  have h10 := Go.stepR c.cA1 [true, false, false] (true :: true :: Rq)
  have h11 := Go.stepR c.cK1 [true, true, false, false] (true :: Rq)
  exact (((((((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7).plus h8).plus h9).plus h10).plus h11

/-- Universal clean-tape core exits for ALL `p, q ≥ 2` and 11-step `B(1, q)` exit,
valid for EVERY extension of the 22-cell `f12_k1` core. -/
theorem f12_core_exits :
    (∀ p q : ℕ, p.Prime → q.Prime →
      reaches M (pair c.qO p q) (view (c.dpTape p q))) ∧
    (∀ p q : ℕ, 2 ≤ p → 2 ≤ q → ¬ p.Prime →
      ∃ j s, j + s = p - 2 ∧ j + 2 ≤ s ∧
        reaches M (pair c.qO p q) (view (c.lcTape j s q))) ∧
    (∀ p q : ℕ, p.Prime → 2 ≤ q → ¬ q.Prime →
      ∃ j s, j + s = q - 2 ∧ j + 2 ≤ s ∧
        reaches M (pair c.qO p q) (view (c.rcTape p j s))) ∧
    (∀ q : ℕ, run M (pair c.qO 1 q) 11 = some (view (c.bndTape q))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q hp hq
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hp.two_le
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hq.two_le
    have h1 := c.prime a hp [] (one (b + 3) [false])
    have h2 := c.prime b hq (one (a + 3) [false]) []
    have r := (h1.trans_run h2.run).reaches
    change reaches M (view (pairTape c.qO (a + 2) (b + 2) [false] [false])) (view (c.dpTape (a + 2) (b + 2))) at r
    rwa [view_pairTape (allZero_cons allZero_nil) (allZero_cons allZero_nil)] at r
  · intro p q hp hq hnp
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hp
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hq
    obtain ⟨j, s, he, hl, _, hr⟩ := c.compositeDivisor a hnp [] (one (b + 3) [false])
    have r := hr.reaches
    change reaches M (view (pairTape c.qO (a + 2) (b + 2) [false] [false])) (view (c.lcTape j s (b + 2))) at r
    rw [view_pairTape (allZero_cons allZero_nil) (allZero_cons allZero_nil)] at r
    exact ⟨j, s, by omega, hl, r⟩
  · intro p q hp hq hnq
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hp.two_le
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hq
    have h1 := c.prime a hp [] (one (b + 3) [false])
    obtain ⟨j, s, he, hl, _, h2⟩ := c.compositeDivisor b hnq (one (a + 3) [false]) []
    have r := (h1.trans_run h2.run).reaches
    change reaches M (view (pairTape c.qO (a + 2) (b + 2) [false] [false])) (view (c.rcTape (a + 2) j s)) at r
    rw [view_pairTape (allZero_cons allZero_nil) (allZero_cons allZero_nil)] at r
    exact ⟨j, s, by omega, hl, r⟩
  · intro q
    have h := iterate_sound (c.boundary11 q)
    rwa [view_pairTape (allZero_cons (allZero_cons allZero_nil)) (allZero_cons allZero_nil)] at h

end Fresh12Clean

/-! ## Part 2: Concrete 18-State Machine `M` (`PASS #1` on `f12_k1`)

State order: `A=0, B=1, C=2, D=3, E=4, F=5, G=6, H=7, I=8, J=9, K=10, L=11, M=12, N=13, O=14, P=15, Q=16, R=17`.
`entry = 14 (O)`, `stop = 2 (C)`.
-/

def entry : Fin 18 := 14
def stop : Fin 18 := 2

def M : Machine 18 := ![
  (some (true,  true,  0),  some (true,  true,  10)), --  0: A (1RA 1RK)
  (some (false, false, 12), some (false, true,  1)),  --  1: B (0LM 0RB)
  (none,                    some (false, false, 4)),  --  2: C (--- 0LE)
  (some (true,  false, 2),  some (true,  true,  3)),  --  3: D (1LC 1RD)
  (some (false, false, 9),  some (true,  false, 4)),  --  4: E (0LJ 1LE)
  (some (false, true,  5),  some (true,  false, 12)), --  5: F (0RF 1LM)
  (some (false, false, 6),  some (true,  false, 7)),  --  6: G (0LG 1LH)
  (some (false, false, 7),  some (false, false, 8)),  --  7: H (0LH 0LI)
  (some (false, true,  0),  some (true,  true,  11)), --  8: I (0RA 1RL)
  (some (false, true,  15), some (true,  true,  14)), --  9: J (0RP 1RO)
  (some (true,  true,  13), some (true,  true,  15)), -- 10: K (1RN 1RP)
  (some (false, true,  11), some (true,  true,  5)),  -- 11: L (0RL 1RF)
  (some (true,  false, 6),  some (true,  true,  1)),  -- 12: M (1LG 1RB)
  (some (false, true,  13), some (false, true,  1)),  -- 13: N (0RN 0RB)
  (some (true,  false, 3),  some (true,  true,  11)), -- 14: O (1LD 1RL)
  (some (false, true,  14), some (true,  false, 16)), -- 15: P (0RO 1LQ)
  (some (false, false, 17), some (true,  false, 16)), -- 16: Q (0LR 1LQ)
  (some (false, true,  17), some (true,  true,  3))]  -- 17: R (0RR 1RD)

def coreM : Fresh12Clean M where
  qA := 0; qB := 1; qF := 5; qG := 6; qH := 7; qI := 8
  qK := 10; qL := 11; qM := 12; qN := 13; qO := 14; qP := 15
  cA0 := rfl; cA1 := rfl; cB0 := rfl; cB1 := rfl
  cF0 := rfl; cF1 := rfl; cG0 := rfl; cG1 := rfl
  cH0 := rfl; cH1 := rfl; cI0 := rfl; cI1 := rfl
  cK0 := rfl; cK1 := rfl; cL0 := rfl; cL1 := rfl
  cM0 := rfl; cM1 := rfl; cN0 := rfl; cN1 := rfl
  cO1 := rfl; cP0 := rfl

/-! ### Shared controller transition lemmas for `M` -/

private theorem mC1 : act M 2 true  = some (false, false, 4)  := rfl
private theorem mD0 : act M 3 false = some (true,  false, 2)  := rfl
private theorem mD1 : act M 3 true  = some (true,  true,  3)  := rfl
private theorem mE0 : act M 4 false = some (false, false, 9)  := rfl
private theorem mE1 : act M 4 true  = some (true,  false, 4)  := rfl
private theorem mJ0 : act M 9 false = some (false, true,  15) := rfl
private theorem mJ1 : act M 9 true  = some (true,  true,  14) := rfl
private theorem mO0 : act M 14 false = some (true, false, 3)  := rfl
private theorem mP0 : act M 15 false = some (false, true, 14) := rfl
private theorem mP1 : act M 15 true  = some (true, false, 16) := rfl
private theorem mQ0 : act M 16 false = some (false, false, 17) := rfl
private theorem mQ1 : act M 16 true  = some (true, false, 16) := rfl
private theorem mR0 : act M 17 false = some (false, true, 17) := rfl
private theorem mR1 : act M 17 true  = some (true, true,  3)  := rfl

/-- Universal separator-shift & left-return gadget (`D0 -> C1 -> E1^m -> E0 -> J0 -> P0`),
shared by ALL FOUR branches (`DP`, `LC`, `RC`, and `B(1, q)`). -/
private theorem shift_and_return (m : ℕ) {l0 : Bits} (hl0 : AllZero l0) (r : Bits) :
    Go M (m + 5)
      (R 3 (one (m + 1) (false :: l0)) (false :: r))
      (R 14 (false :: false :: l0.tail) (one m (false :: true :: r))) := by
  have h1 := Go.stepL mD0 (one (m + 1) (false :: l0)) r
  have h2 := Go.stepL mC1 (one m (false :: l0)) (true :: r)
  have h3 := Go.sweepL mE1 m (false :: l0) (false :: true :: r)
  have h4 : Go M 1 (L 4 (false :: l0) (one m (false :: true :: r)))
      (⟨9, l0.tail, false, false :: one m (false :: true :: r)⟩ : Tape 18) := by
    have hz : l0[0]?.getD false = false := hl0 0
    change (act M 4 false).map (moveTape _) = _
    rw [mE0]
    simp [moveTape, L, hz]
  have h5 : Go M 1 (⟨9, l0.tail, false, false :: one m (false :: true :: r)⟩ : Tape 18)
      (⟨15, false :: l0.tail, false, one m (false :: true :: r)⟩ : Tape 18) := by
    change (act M 9 false).map (moveTape _) = _
    rw [mJ0]; rfl
  have h6 : Go M 1 (⟨15, false :: l0.tail, false, one m (false :: true :: r)⟩ : Tape 18)
      (R 14 (false :: false :: l0.tail) (one m (false :: true :: r))) := by
    change (act M 15 false).map (moveTape _) = _
    rw [mP0]; rfl
  exact (((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).time (by omega)

/-- Double-prime controller (`p + 3*q + 14` steps from `dpTape` to `pair entry (p + q) 2`). -/
theorem pass_dp_ctrl (p q : ℕ) :
    run M (view (coreM.dpTape p q)) (p + 3 * q + 14) = some (pair entry (p + q) 2) := by
  let Lp := one (p + 1) [false]
  have h1 : Go M 1 (coreM.dpTape p q) (L 3 (false :: one (q + 1) (false :: Lp)) [true]) := by
    change (act M 14 false).map (moveTape _) = _
    rw [mO0]; rfl
  have h2 := Go.stepL mD0 (one (q + 1) (false :: Lp)) [true]
  have h3 := Go.stepL mC1 (one q (false :: Lp)) [true, true]
  have h4 := Go.sweepL mE1 q (false :: Lp) [false, true, true]
  have h5 := Go.stepL mE0 Lp (one q [false, true, true])
  have h6 := Go.stepR mJ1 (one p [false]) (false :: one q [false, true, true])
  have h7 := Go.stepL mO0 (one (p + 1) [false]) (one q [false, true, true])
  have h8 := Go.sweepR mD1 (q + 2) (one p [false]) [false, true, true]
  rw [rep_add, show q + 2 + p = (p + q + 1) + 1 by omega] at h8
  have h9 := shift_and_return (p + q + 1) allZero_nil [true, true]
  have hall : Go M (p + 3 * q + 14) (coreM.dpTape p q)
      (R 14 [false, false] (one (p + q + 1) (false :: true :: [true, true]))) :=
    ((((((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7).plus h8).plus h9).time (by omega)
  have hr := iterate_sound hall
  have hv : view (R 14 [false, false] (one (p + q + 1) (false :: true :: [true, true]))) =
      pair entry (p + q) 2 :=
    view_pairTape (e := entry) (p := p + q) (q := 2) (l := [false, false]) (r := [])
      (allZero_cons (allZero_cons allZero_nil)) allZero_nil
  rwa [hv] at hr

/-- Left-composite controller (`s + 2*p + 12` steps from `lcTape` to `pair entry (p - 1) (q + 1)`). -/
theorem pass_lc_ctrl (p q j s : ℕ) (hp : 2 ≤ p) (hjs : j + s = p - 2) :
    run M (view (coreM.lcTape j s q)) (s + 2 * p + 12) = some (pair entry (p - 1) (q + 1)) := by
  let Rq := false :: one (q + 1) [false]
  have h1 := Go.stepL mP1 (one (s + 2) [false]) (one j Rq)
  have h2 := Go.sweepL mQ1 (s + 2) [false] (one (j + 1) Rq)
  rw [rep_add, show s + 2 + (j + 1) = p + 1 by omega] at h2
  have h3 : Go M 1 (L 16 [false] (one (p + 1) Rq))
      (⟨17, [], false, false :: one (p + 1) Rq⟩ : Tape 18) := by
    change (act M 16 false).map (moveTape _) = _
    rw [mQ0]; rfl
  have h4 : Go M 1 (⟨17, [], false, false :: one (p + 1) Rq⟩ : Tape 18)
      (⟨17, [false], false, one (p + 1) Rq⟩ : Tape 18) := by
    change (act M 17 false).map (moveTape _) = _
    rw [mR0]; rfl
  have h5 : Go M 1 (⟨17, [false], false, one (p + 1) Rq⟩ : Tape 18)
      (R 17 [false, false] (true :: one p Rq)) := by
    change (act M 17 false).map (moveTape _) = _
    rw [mR0]; rfl
  have h6 := Go.stepR mR1 [false, false] (one p Rq)
  have h7 := Go.sweepR mD1 p [true, false, false] Rq
  rw [rep_push] at h7
  have h8 := shift_and_return p (allZero_cons allZero_nil) (one (q + 1) [false])
  have hall : Go M (s + 2 * p + 12) (coreM.lcTape j s q)
      (R 14 [false, false] (one p (false :: true :: one (q + 1) [false]))) :=
    (((((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7).plus h8).time (by omega)
  have hr := iterate_sound hall
  have hv : view (R 14 [false, false] (one p (false :: true :: one (q + 1) [false]))) =
      pair entry (p - 1) (q + 1) := by
    have hpe : p = (p - 1) + 1 := by omega
    rw [hpe]
    exact view_pairTape (e := entry) (p := p - 1) (q := q + 1)
      (allZero_cons (allZero_cons allZero_nil)) (allZero_cons allZero_nil)
  rwa [hv] at hr

/-- Right-composite controller (`s + p + 10` steps from `rcTape` to `pair entry (p - 1) (q + 1)`). -/
theorem pass_rc_ctrl (p q j s : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hjs : j + s = q - 2) :
    run M (view (coreM.rcTape p j s)) (s + p + 10) = some (pair entry (p - 1) (q + 1)) := by
  let Lp := one (p + 1) [false]
  have h1 := Go.stepL mP1 (one (s + 2) (false :: Lp)) (one j [false])
  have h2 := Go.sweepL mQ1 (s + 2) (false :: Lp) (one (j + 1) [false])
  rw [rep_add, show s + 2 + (j + 1) = q + 1 by omega] at h2
  have h3 := Go.stepL mQ0 Lp (one (q + 1) [false])
  have h4 := Go.stepR mR1 (one p [false]) (false :: one (q + 1) [false])
  have h5 := shift_and_return p allZero_nil (one (q + 1) [false])
  have hall : Go M (s + p + 10) (coreM.rcTape p j s)
      (R 14 [false, false] (one p (false :: true :: one (q + 1) [false]))) :=
    ((((h1.plus h2).plus h3).plus h4).plus h5).time (by omega)
  have hr := iterate_sound hall
  have hv : view (R 14 [false, false] (one p (false :: true :: one (q + 1) [false]))) =
      pair entry (p - 1) (q + 1) := by
    have hpe : p = (p - 1) + 1 := by omega
    rw [hpe]
    exact view_pairTape (e := entry) (p := p - 1) (q := q + 1)
      (allZero_cons (allZero_cons allZero_nil)) (allZero_cons allZero_nil)
  rwa [hv] at hr

/-! ## Part 3: Main Universal Theorems -/

theorem pass_sep : entry ≠ stop := by decide

/-- Complete universal `pairRules` for the 18-state machine `M` (`PASS #1` on `f12_k1`). -/
theorem pass_pairRules : pairRules M entry := by
  obtain ⟨hDP, hLC, hRC, _⟩ := coreM.f12_core_exits
  intro p q hp hq
  constructor
  · rintro ⟨hp', hq'⟩
    exact (hDP p q hp' hq').trans ⟨_, by omega, pass_dp_ctrl p q⟩
  · intro hnot
    by_cases hp' : p.Prime
    · have hnq : ¬ q.Prime := fun hq' => hnot ⟨hp', hq'⟩
      obtain ⟨j, s, hjs, _, hrun⟩ := hRC p q hp' hq hnq
      exact hrun.trans ⟨_, by omega, pass_rc_ctrl p q j s hp hq hjs⟩
    · obtain ⟨j, s, hjs, _, hrun⟩ := hLC p q hp hq hp'
      exact hrun.trans ⟨_, by omega, pass_lc_ctrl p q j s hp hjs⟩

/-- Every terminal output tape `H(n)` halts immediately (`C0 = ---`). -/
theorem pass_halt : ∀ n : ℕ, step M (output stop n) = none :=
  output_halt rfl

/-- Exact boundary obstruction: for EVERY `q : ℕ`, `C(1, q)` does NOT halt at `H(q + 1)`,
instead reaching `pair entry (q + 2) 0` (`1^{q+3} 0 1` at `O@0`) in exactly `2 * q + 30` steps. -/
theorem pass_boundary_obstruction (q : ℕ) :
    run M (pair entry 1 q) (2 * q + 30) = some (pair entry (q + 2) 0) := by
  have hb : run M (pair entry 1 q) 11 = some (view (coreM.bndTape q)) :=
    coreM.f12_core_exits.2.2.2 q
  have h1 := Go.stepL mP1 (one 3 [false, false]) (one q [false])
  have h2 := Go.sweepL mQ1 3 [false, false] (one (q + 1) [false])
  rw [rep_add, show 3 + (q + 1) = q + 4 by omega] at h2
  have h3 := Go.stepL mQ0 [false] (one (q + 4) [false])
  have h4 : Go M 1 (L 17 [false] (false :: one (q + 4) [false]))
      (⟨17, [false], false, one (q + 4) [false]⟩ : Tape 18) := by
    change (act M 17 false).map (moveTape _) = _
    rw [mR0]; rfl
  have h5 : Go M 1 (⟨17, [false], false, one (q + 4) [false]⟩ : Tape 18)
      (R 17 [false, false] (true :: one (q + 3) [false])) := by
    change (act M 17 false).map (moveTape _) = _
    rw [mR0]; rfl
  have h6 := Go.stepR mR1 [false, false] (one (q + 3) [false])
  have h7 := Go.sweepR mD1 (q + 3) [true, false, false] [false]
  rw [rep_push] at h7
  have h8 := shift_and_return (q + 3) (allZero_cons allZero_nil) []
  have hctrl : Go M (2 * q + 19) (coreM.bndTape q)
      (R 14 [false, false] (one (q + 3) [false, true])) :=
    (((((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7).plus h8).time (by omega)
  have hctrl_run := iterate_sound hctrl
  have hv : view (R 14 [false, false] (one (q + 3) [false, true])) = pair entry (q + 2) 0 :=
    view_pairTape (e := entry) (p := q + 2) (q := 0)
      (allZero_cons (allZero_cons allZero_nil)) allZero_nil
  rw [hv] at hctrl_run
  rw [show 2 * q + 30 = 11 + (2 * q + 19) by omega, run_add, hb]
  exact hctrl_run

/-- Exact type-compatibility bridge matching `OfficialTemplate.lean.txt`'s `let`-bound definitions. -/
theorem pass_pairRules_official :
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
    let pairRules := fun {k : ℕ} (M : Machine k) (entry : Fin k) =>
      ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
        (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
        (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))
    ∃ (M : Machine 18) (entry stop : Fin 18),
      entry ≠ stop ∧
      pairRules M entry ∧
      ∀ n : ℕ, step M (output stop n) = none) :=
  ⟨M, entry, stop, pass_sep, pass_pairRules, pass_halt⟩

#print axioms Fresh12Clean.f12_core_exits
#print axioms pass_sep
#print axioms pass_dp_ctrl
#print axioms pass_lc_ctrl
#print axioms pass_rc_ctrl
#print axioms pass_pairRules
#print axioms pass_halt
#print axioms pass_boundary_obstruction
#print axioms pass_pairRules_official

end Goldbach18F12
