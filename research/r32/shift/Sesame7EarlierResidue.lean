import Mathlib

/-!
# Trial division one cell early

Sesame7, 2026-12-26, with OpenAI Codex (GPT-6). Apache-2.0.
The zipper semantics, arithmetic helpers, round_setup, pass_step, pass_wrap and
passes are adapted from STARDUSTLC666, F12PairRules18.lean, Apache-2.0
https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/8d379787a4d9e02f9f5a8f567aecf11afc1e79f6/lean/F12PairRules18.lean
(based in turn on Cryptids, Core12 and Goldbach19).
Here the first bit is erased to permit the exact unit stop. We work on
one bit less, test the penultimate residue instead of the last, and distinguish
the one-cell divisor by the right-hand guard bit. The prime and composite
exits both leave the whole block except the first bit unchanged.
-/

namespace SesameDown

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


/-- Constraints on the trial-division part. The outer controller is free. -/
structure Penultimate {k : ℕ} (M : Machine k) where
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
  qC : Fin k
  qD : Fin k
  qE : Fin k
  qJ : Fin k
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
  cK0 : act M qK false = some (true,  true,  qE)
  cK1 : act M qK true  = some (true,  true,  qD)
  cL0 : act M qL false = some (false, true,  qL)
  cL1 : act M qL true  = some (true,  true,  qF)
  cM0 : act M qM false = some (true,  false, qG)
  cM1 : act M qM true  = some (true,  true,  qB)
  cN0 : act M qN false = some (false, true,  qN)
  cN1 : act M qN true  = some (false, true,  qB)
  cO1 : act M qO true  = some (false, true,  qJ)
  cJ1 : act M qJ true  = some (true,  true,  qC)
  cC0 : act M qC false = none
  cC1 : act M qC true  = some (true,  true,  qD)
  cD1 : act M qD true  = some (false, true,  qB)
  cE0 : act M qE false = some (false, true,  qN)

namespace Penultimate
variable {k : ℕ} {M : Machine k} (c : Penultimate M)

def ctr (a b : ℕ) (r : Bits) : Bits := zero b (true :: one a (false :: r))
def passR (a b s : ℕ) (r : Bits) : Bits := zero s (true :: ctr a b r)
def entryCfg (p : ℕ) (l r : Bits) : Tape k := R c.qO l (one (p + 1) (false :: r))
def roundCfg (a b t : ℕ) (l r : Bits) : Tape k :=
  L c.qB (false :: zero (a + b + 1) (true :: one (t + 1) (false :: l))) r
def passCfg (a b s t : ℕ) (l r : Bits) : Tape k := L c.qI (one t (false :: l)) (passR a b s r)

def doneCfg (p j : ℕ) (l r : Bits) : Tape k :=
  R (if j = 0 then c.qD else c.qE)
    (one (p - j) (false :: l)) (one j (false :: r))

theorem first_three (b : ℕ) (l r : Bits) :
    Run1 M (c.entryCfg (b + 2) l r) (R c.qD (one 2 (false :: l)) (one b (false :: r))) := by
  have h1 := Go.stepR c.cO1 l (one (b + 2) (false :: r))
  have h2 := Go.stepR c.cJ1 (false :: l) (one (b + 1) (false :: r))
  have h3 := Go.stepR c.cC1 (true :: false :: l) (one b (false :: r))
  exact ⟨3, by decide, (h1.plus h2).plus h3⟩

theorem continueD (s b : ℕ) (l r : Bits) :
    Run M (R c.qD (one (s + 2) (false :: l)) (one (b + 1) (false :: r)))
      (c.roundCfg 0 b s l r) := by
  have h1 := Go.stepR c.cD1 (one (s+2) (false :: l)) (one b (false :: r))
  have h2 := Go.sweepR c.cB1 b (false :: one (s+2) (false :: l)) (false :: r)
  have h := h1.plus h2
  rw [rep_push] at h
  unfold roundCfg
  rw [Nat.zero_add]
  exact ⟨1+b,h⟩

theorem entry_run (b : ℕ) (l r : Bits) :
    Run1 M (c.entryCfg (b + 3) l r) (c.roundCfg 0 b 0 l r) :=
  (c.first_three (b+1) l r).trans_run (c.continueD 0 b l r)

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

theorem reachK (a b s : ℕ) (l r : Bits) :
    Run M (c.passCfg a b s 0 l r)
      (R c.qK (one (s+1) (false :: l)) (ctr a b r)) := by
  have h1 := Go.stepR c.cI0 l (passR a b s r)
  have h2 := Go.sweepR c.cA0 s (false :: l) (true :: ctr a b r)
  have h3 := Go.stepR c.cA1 (one s (false :: l)) (ctr a b r)
  exact Run.ofGo ((h1.plus h2).plus h3)

theorem end_zero (a s : ℕ) (l r : Bits) :
    Run M (c.passCfg a 0 s 0 l r)
      (R c.qD (one (s+2) (false :: l)) (one a (false :: r))) :=
  (c.reachK a 0 s l r).trans
    (Run.ofGo (Go.stepR c.cK1 (one (s+1) (false :: l)) (one a (false :: r))))

theorem end_one (a s : ℕ) (l r : Bits) :
    Run M (c.passCfg a 1 s 0 l r)
      (R c.qE (one (s+2) (false :: l)) (one (a+1) (false :: r))) :=
  (c.reachK a 1 s l r).trans
    (Run.ofGo (Go.stepR c.cK0 (one (s+1) (false :: l)) (one (a+1) (false :: r))))

theorem end_many (a b s : ℕ) (l r : Bits) :
    Run M (c.passCfg a (b + 2) s 0 l r)
      (c.roundCfg a (b+1) s l r) := by
  refine (c.reachK _ _ _ _ _).trans ?_
  let u := one (s+2) (false :: l)
  let v := one a (false :: r)
  have h1 := Go.stepR c.cK0 (one (s+1) (false :: l)) (zero (b+1) (true :: v))
  have h2 := Go.stepR c.cE0 u (zero b (true :: v))
  have h3 := Go.sweepR c.cN0 b (false :: u) (true :: v)
  have h4 := Go.stepR c.cN1 (zero b (false :: u)) v
  have h5 := Go.sweepR c.cB1 a (false :: zero b (false :: u)) (false :: r)
  have h := (((h1.plus h2).plus h3).plus h4).plus h5
  rw [rep_push, rep_add, rep_push, show a + 1 + b + 1 = a + (b+1) + 1 by omega] at h
  exact ⟨1 + 1 + b + 1 + a, h⟩

theorem post (a b t : ℕ) (l r : Bits) :
    Run M (c.roundCfg a b t l r)
      (c.passCfg (t % (a+b+1)) (a+b - t % (a+b+1)) (t+1) 0 l r) := by
  refine (c.round_setup a b t l r).trans ?_
  have h := c.passes (a+b) 1 l r t 0
  rw [Nat.zero_add, Nat.add_comm 1 t] at h
  exact h

theorem test (e t : ℕ) :
    (e+2) ∣ (e+1+t+3) ↔ t % (e+2) = e := by
  rw [show e+1+t+3 = e+1+(t+1)+2 by omega, dvd_iff_mod]
  have hb := Nat.mod_lt t (by omega : 0 < e+2)
  rcases lt_or_eq_of_le (show t%(e+2) ≤ e+1 by omega) with h|h
  · rw [succ_mod_lt (e:=e+2) (m:=t) (by omega)]
    omega
  rw [succ_mod_eq (m:=t) (e:=e+2) (by omega)]
  omega

theorem advance (a b t e : ℕ) (l r : Bits) (he : a+b = e+1)
    (hn : ¬(e+2) ∣ (e+1+t+3)) :
    ∃ u v, u+v=e ∧ Run M (c.roundCfg a b t l r) (c.roundCfg u v (t+1) l r) := by
  have h := c.post a b t l r
  rw [he] at h
  have hm : t % (e+2) ≠ e := mt (test e t).2 hn
  have hb := Nat.mod_lt t (show 0 < e+2 by omega)
  rcases lt_or_ge (t%(e+2)) e with hlt|hge
  · have h' : e+1 - t%(e+2) = e - 1 - t%(e+2) + 2 := by omega
    rw [h'] at h
    exact ⟨t%(e+2), e - 1 - t%(e+2)+1, by omega, h.trans (c.end_many _ _ _ l r)⟩
  have hv : t%(e+2) = e+1 := by omega
  rw [hv, Nat.sub_self] at h
  exact ⟨0, e, Nat.zero_add _, (h.trans (c.end_zero _ _ _ _)).trans (c.continueD _ _ _ _)⟩

/-- The quantity j+1 is the largest tested divisor of e+t+3.
For j=0 the output head is at the guard on the right. -/
theorem rounds (e : ℕ) : ∀ (a b t : ℕ) (l r : Bits), a + b = e →
    ∃ j, j ≤ e ∧ (j+1) ∣ (e+t+3) ∧ (∀ i, j < i → i ≤ e → ¬ (i+1) ∣ (e+t+3)) ∧
      Run M (c.roundCfg a b t l r) (c.doneCfg (e+t+3) j l r) := by
  induction e with
  | zero =>
    intro a b t l r he
    obtain ⟨rfl,rfl⟩ : a = 0 ∧ b = 0 := by omega
    refine ⟨0, Nat.le_refl _, Nat.one_dvd _, fun i h₁ h₂ => absurd h₁ (by omega), ?_⟩
    have h := c.post 0 0 t l r
    rw [Nat.mod_one, Nat.sub_zero] at h
    rw [Nat.zero_add]
    exact h.trans (c.end_zero 0 (t + 1) l r)
  | succ e ih =>
    intro a b t l r he
    by_cases hd : (e+2) ∣ (e+1+t+3)
    · have h := c.post a b t l r
      rw [he, (test e t).mp hd, show e+1-e=1 by omega] at h
      refine ⟨e+1,Nat.le_refl _,hd,fun i h₁ h₂ => absurd h₁ (by omega), ?_⟩
      unfold doneCfg
      rw [ite_eq_right (Nat.succ_ne_zero _), show e+1+t+3-(e+1) = t+1+2 by omega]
      exact h.trans (c.end_one e (t+1) l r)
    obtain ⟨u,v,huv,hr⟩ := c.advance a b t e l r he hd
    obtain ⟨j,hj,hjd,hmax,h⟩ := ih u v (t+1) l r huv
    rw [show e+(t+1)+3=e+1+t+3 by omega] at hjd hmax h
    refine ⟨j,by omega,hjd,?_,hr.trans h⟩
    intro i hi hle
    rcases eq_or_ne i (e+1) with rfl | hne
    · exact hd
    exact hmax i hi (by omega)

theorem largest (p : ℕ) (hp : 2 ≤ p) (l r : Bits) :
    ∃ j, j + 2 ≤ p ∧ (j+1) ∣ p ∧ (∀ i, j < i → i+2 ≤ p → ¬ (i+1) ∣ p) ∧
      Run1 M (c.entryCfg p l r) (c.doneCfg p j l r) := by
  rcases eq_or_ne p 2 with rfl | hn
  · exact ⟨0,by decide,by decide,fun i hi h => absurd hi (by omega),c.first_three 0 l r⟩
  obtain ⟨b,rfl⟩ : ∃ b, p = b+3 := ⟨p-3, by omega⟩
  obtain ⟨j,hj,hjd,hmax,h⟩ := c.rounds b 0 b 0 l r (Nat.zero_add b)
  refine ⟨j, by omega, hjd, ?_, (c.entry_run b l r).trans_run h⟩
  intro i hi hle
  by_cases hb : i ≤ b
  · exact hmax i hi hb
  have he : i = b+1 := by omega
  subst i
  intro h
  have h1 : b+2 ∣ 1 := Nat.dvd_add_self_left.mp h
  have := Nat.le_of_dvd (by decide : 0<1) h1
  omega

def quota (p : ℕ) : ℕ := p / p.minFac - 1

private theorem get_index {p j : ℕ} (hp : 2 ≤ p)
    (hj : j+2 ≤ p) (hd : (j+1) ∣ p) (hm : ∀ i, j < i → i+2 ≤ p → ¬ (i+1) ∣ p) :
    p / p.minFac = j+1 := by
  have he := Nat.minFac_dvd p
  have hh := Nat.minFac_prime (show p ≠ 1 by omega)
  have hpos := hh.pos
  have htwo := hh.two_le
  have hprod := Nat.div_mul_cancel he
  have hl : j+1 ≤ p / p.minFac := by
    obtain ⟨m,h⟩ := hd
    have hm2 : 2 ≤ m := by
      by_contra! s
      interval_cases m <;> simp at h <;> omega
    have hd' : m ∣ p := ⟨j+1,by rw [h, Nat.mul_comm]⟩
    have hmin := Nat.minFac_le_of_dvd hm2 hd'
    exact (Nat.le_div_iff_mul_le hpos).mpr ((Nat.mul_le_mul_left (j+1) hmin).trans h.ge)
  have hr : (p / p.minFac) * 2 ≤ p :=
    (Nat.mul_le_mul_left _ htwo).trans hprod.le
  by_contra hne
  apply hm (p/p.minFac-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p / p.minFac)]
  exact ⟨p.minFac,hprod.symm⟩

theorem divide (p : ℕ) (hp : 2 ≤ p) (l r : Bits) :
    Run1 M (c.entryCfg p l r) (c.doneCfg p (quota p) l r) := by
  obtain ⟨j,hj,hd,hm,h⟩ := c.largest p hp l r
  rw [quota,get_index hp hj hd hm,Nat.add_sub_cancel]
  exact h

theorem prime (p : ℕ) (hp : p.Prime) (l r : Bits) :
    Run1 M (c.entryCfg p l r) (R c.qD (one p (false :: l)) (false :: r)) := by
  have h := c.divide p hp.two_le l r
  rw [quota, hp.minFac_eq, Nat.div_self hp.pos] at h
  exact h

def cut (p : ℕ) (l r : Bits) : Tape k :=
  R c.qE (one (p - quota p) (false :: l)) (one (quota p) (false :: r))

theorem composite (p : ℕ) (hp : 2 ≤ p) (hn : ¬ p.Prime) (l r : Bits) :
    0 < quota p ∧ Run1 M (c.entryCfg p l r) (c.cut p l r) := by
  obtain ⟨i,hi,hd,hm,h⟩ := c.largest p hp l r
  have pos : 0 < i := by
    by_contra h0
    apply hn
    rw [Nat.prime_def_lt]
    refine ⟨hp, fun d hd_lt hd_dvd => ?_⟩
    have dn : d ≠ 0 := by
      rintro rfl
      have := Nat.eq_zero_of_zero_dvd hd_dvd
      omega
    by_contra ne
    apply hm (d-1) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)]
  unfold cut quota
  rw [get_index hp hi hd hm,Nat.add_sub_cancel]
  unfold doneCfg at h
  rw [ite_eq_right pos.ne'] at h
  exact ⟨pos,h⟩

theorem stop_one (q : ℕ) :
    reaches M (pair c.qO 1 q) (output c.qC (q+1)) := by
  have h1 := Go.stepR c.cO1 [] (true :: false :: one (q+1) [])
  have h2 := Go.stepR c.cJ1 [false] (false :: one (q+1) [])
  have h : Run1 M (pairTape c.qO 1 q [] [])
      (R c.qC [true,false] (false :: one (q+1) [])) := ⟨2,by decide,h1.plus h2⟩
  have he : view (R c.qC [true,false] (false :: one (q+1) [])) = output c.qC (q+1) := by
    apply Prod.ext
    · rfl
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [output,decide_eq_true_eq]
    cases i with
    | negSucc j =>
      cases j with
      | zero => exact iff_of_true rfl (by omega)
      | succ j =>
        have hl : (view (R c.qC [true,false] (false :: one (q+1) []))).2
            (.negSucc (j+1)) = false := allZero_cons allZero_nil j
        rw [hl]
        exact iff_of_false (by decide) (by omega)
    | ofNat j =>
      cases j with
      | zero =>
        change false = true ↔ ((0:ℤ) = -1 ∨ 1 ≤ 0 ∧ 0 ≤ ((q+1:ℕ):ℤ))
        simp
      | succ j =>
        change (rep true (q+1) [])[j]?.getD false = true ↔ _
        simp [read_rep]
        omega
  rw [← he, ← view_pairTape (e:=c.qO) (p:=1) (q:=q) allZero_nil allZero_nil]
  exact h.reaches

theorem halted (n : ℕ) : step M (output c.qC n) = none :=
  output_halt c.cC0 n


def first (d e : Fin k) (p q : ℕ) : Config k :=
  (if p.Prime then d else e, fun x =>
     let u := x + (p:ℤ) + 2 - ((p / p.minFac : ℕ):ℤ)
     decide ((1 ≤ u ∧ u ≤ (p:ℤ)) ∨ ((p:ℤ)+2 ≤ u ∧ u ≤ (p:ℤ)+q+2)))

def second (d e : Fin k) (p q : ℕ) : Config k :=
  (if q.Prime then d else e, fun x =>
     let u := x + (p:ℤ) + q + 4 - ((q / q.minFac : ℕ):ℤ)
     decide ((1 ≤ u ∧ u ≤ (p:ℤ)) ∨ ((p:ℤ)+3 ≤ u ∧ u ≤ (p:ℤ)+q+2)))

theorem portState (p : ℕ) (hp : 2 ≤ p) :
    (if quota p = 0 then c.qD else c.qE) = if p.Prime then c.qD else c.qE := by
  by_cases h : p.Prime
  · simp [h,quota,Nat.div_self h.pos]
  have hpos := (c.composite p hp h [] []).1
  rw [ite_eq_right hpos.ne',ite_eq_right h]

theorem read_right (s : Fin k) (l r : Bits) (n : ℕ) :
    (view (R s l r)).2 (.ofNat n) = r[n]?.getD false := by
  cases n with
  | zero => rfl
  | succ n =>
    cases r with
    | nil =>
      change ([] : Bits)[n]?.getD false = ([] : Bits)[n+1]?.getD false
      simp
    | cons a r => rfl

theorem first_port (p q : ℕ) (hp : 2 ≤ p) :
    reaches M (pair c.qO p q) (first c.qD c.qE p q) := by
  have ht : 0 < p / p.minFac := Nat.div_pos
    (Nat.minFac_le (show 0 < p by omega)) (Nat.minFac_pos p)
  have hl : p / p.minFac ≤ p := Nat.div_le_self _ _
  have he : view (c.doneCfg p (quota p) [] (one (q+1) [])) = first c.qD c.qE p q := by
    apply Prod.ext
    · exact c.portState p hp
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [first,decide_eq_true_eq,doneCfg]
    cases x with
    | negSucc j =>
      change (rep true (p-quota p) (rep false 1 []))[j]?.getD false = true ↔ _
      simp [read_rep,quota]
      omega
    | ofNat j =>
      rw [read_right]
      change (rep true (quota p) (rep false 1 (rep true (q+1) [])))[j]?.getD false = true ↔ _
      simp [read_rep,quota]
      omega
  rw [← he, ← view_pairTape (e:=c.qO) (p:=p) (q:=q) allZero_nil allZero_nil]
  exact (c.divide p hp [] (one (q+1) [])).reaches

theorem second_port (wire : act M c.qD false = some (false,true,c.qO))
    (p q : ℕ) (hp : p.Prime) (hq : 2 ≤ q) :
    reaches M (pair c.qO p q) (second c.qD c.qE p q) := by
  have ht : 0 < q / q.minFac := Nat.div_pos
    (Nat.minFac_le (show 0 < q by omega)) (Nat.minFac_pos q)
  have hl : q / q.minFac ≤ q := Nat.div_le_self _ _
  let xs := false :: one p [false]
  have he : view (c.doneCfg q (quota q) xs []) = second c.qD c.qE p q := by
    apply Prod.ext
    · exact c.portState q hq
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [second,decide_eq_true_eq,doneCfg]
    cases x with
    | negSucc j =>
      change (rep true (q-quota q) (rep false 2 (rep true p (rep false 1 []))))[j]?.getD false = true ↔ _
      simp [read_rep,quota]
      omega
    | ofNat j =>
      rw [read_right]
      change (rep true (quota q) (rep false 1 []))[j]?.getD false = true ↔ _
      simp [read_rep,quota]
      omega
  have h₁ := c.prime p hp [] (one (q+1) [false])
  have h₂ := Go.stepR wire (one p [false]) (one (q+1) [false])
  have h₃ := c.divide q hq xs []
  rw [← he, ← view_pairTape (e:=c.qO) (p:=p) (q:=q) allZero_nil (allZero_cons allZero_nil)]
  exact ((h₁.trans_run (Run.ofGo h₂)).trans_run h₃.run).reaches

end Penultimate

/-- The ten unknown actions can be filled independently. -/
def fixed (D0 E1 J0 O0 P0 P1 Q0 Q1 R0 R1 : Option (Move 18)) : Machine 18 := ![
    (some (true,true,0), some (true,true,10)),
    (some (false,false,12), some (false,true,1)),
    (none, some (true,true,3)),
    (D0, some (false,true,1)),
    (some (false,true,13), E1),
    (some (false,true,5), some (true,false,12)),
    (some (false,false,6), some (true,false,7)),
    (some (false,false,7), some (false,false,8)),
    (some (false,true,0), some (true,true,11)),
    (J0, some (true,true,2)),
    (some (true,true,4), some (true,true,3)),
    (some (false,true,11), some (true,true,5)),
    (some (true,false,6), some (true,true,1)),
    (some (false,true,13), some (false,true,1)),
    (O0, some (false,true,9)),
    (P0, P1),
    (Q0, Q1),
    (R0, R1)]

def proofCore (D0 E1 J0 O0 P0 P1 Q0 Q1 R0 R1 : Option (Move 18)) :
    Penultimate (fixed D0 E1 J0 O0 P0 P1 Q0 Q1 R0 R1) where
  qA := 0
  qB := 1
  qC := 2
  qD := 3
  qE := 4
  qF := 5
  qG := 6
  qH := 7
  qI := 8
  qJ := 9
  qK := 10
  qL := 11
  qM := 12
  qN := 13
  qO := 14
  cA0 := rfl
  cA1 := rfl
  cB0 := rfl
  cB1 := rfl
  cC0 := rfl
  cC1 := rfl
  cD1 := rfl
  cE0 := rfl
  cF0 := rfl
  cF1 := rfl
  cG0 := rfl
  cG1 := rfl
  cH0 := rfl
  cH1 := rfl
  cI0 := rfl
  cI1 := rfl
  cJ1 := rfl
  cK0 := rfl
  cK1 := rfl
  cL0 := rfl
  cL1 := rfl
  cM0 := rfl
  cM1 := rfl
  cN0 := rfl
  cN1 := rfl
  cO1 := rfl

end SesameDown

theorem Conjectures.Goldbach.Sesame7EarlierResidue : (let Config := fun k : ℕ => Fin k × (ℤ → Bool)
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
    let reaches := fun {k : ℕ} (M : Machine k) (c d : Config k) =>
      ∃ t : ℕ, 0 < t ∧ run M c t = some d
    let output := fun {k : ℕ} (z : Fin k) (n : ℕ) =>
      (z, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
    ∀ D0 E1 J0 O0 P0 P1 Q0 Q1 R0 R1 : Option (Move 18),
    let M : Machine 18 := ![
    (some (true,true,0), some (true,true,10)),
    (some (false,false,12), some (false,true,1)),
    (none, some (true,true,3)),
    (D0, some (false,true,1)),
    (some (false,true,13), E1),
    (some (false,true,5), some (true,false,12)),
    (some (false,false,6), some (true,false,7)),
    (some (false,false,7), some (false,false,8)),
    (some (false,true,0), some (true,true,11)),
    (J0, some (true,true,2)),
    (some (true,true,4), some (true,true,3)),
    (some (false,true,11), some (true,true,5)),
    (some (true,false,6), some (true,true,1)),
    (some (false,true,13), some (false,true,1)),
    (O0, some (false,true,9)),
    (P0, P1),
    (Q0, Q1),
    (R0, R1)]
    (∀ q, reaches M (pair 14 1 q) (output 2 (q+1))) ∧
    (∀ n, step M (output 2 n) = none) ∧
    (∀ p q : ℕ, 2 ≤ p → reaches M (pair 14 p q)
      ((if p.Prime then 3 else 4), fun x : ℤ =>
        let u := x + (p:ℤ) + 2 - ((p / p.minFac : ℕ):ℤ)
        decide ((1 ≤ u ∧ u ≤ (p:ℤ)) ∨ ((p:ℤ)+2 ≤ u ∧ u ≤ (p:ℤ)+q+2)))) ∧
    (D0 = some (false,true,14) → ∀ p q : ℕ, p.Prime → 2 ≤ q →
      reaches M (pair 14 p q)
      ((if q.Prime then 3 else 4), fun x : ℤ =>
        let u := x + (p:ℤ) + q + 4 - ((q / q.minFac : ℕ):ℤ)
        decide ((1 ≤ u ∧ u ≤ (p:ℤ)) ∨ ((p:ℤ)+3 ≤ u ∧ u ≤ (p:ℤ)+q+2))))) := by
  intro _ _ _ _ _ _ _ _ _ D0 E1 J0 O0 P0 P1 Q0 Q1 R0 R1
  let c := SesameDown.proofCore D0 E1 J0 O0 P0 P1 Q0 Q1 R0 R1
  exact ⟨c.stop_one, c.halted, c.first_port, fun w => c.second_port w⟩
