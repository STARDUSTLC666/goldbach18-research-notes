import Mathlib

/-!
# Div8Core16T.lean

Standalone, zero-`sorry`, zero-`native_decide` Lean 4.36.0 formalization of **`DIV8_16T`**,
a **16-transition, 9-row lossless trial-division primality core** for
`L-goldbach-tm-goldbach18-behavior-challenge`.

## Credits & Attribution
- `DIV8_16T` was discovered via exhaustive sister-core enumeration around
  `xiyveyveyve`'s 17-transition `DIV8_#9` core (GitHub Discussion `#9250`, open research / Apache-2.0),
  reducing the active transition count to **16** (both `7(0)` and `8(0)` unused -> leaving 19 free
  non-halt cells inside an 18-state machine).
- Exact Turing machine semantics (`Config`, `Move`, `Row`, `Machine`, `step`, `run`, `reaches`)
  match `Goldbach18/OfficialTemplate.lean.txt` byte-for-byte.

## Algorithm & Formalized Theorems
Starting in state `4` at the leftmost `1` of `1^n` (`n ≥ 2`) with `00` to its left and `0^{d-1}`
to its right (where `d = n.minFac ≥ 2`, `k* = n / d ≥ 1`), `DIV8_16T` maintains the descending
quotient `k = n - 1, n - 2, ..., k*` and the unique representation
  `n = B * k + (K + 1)` with `R + K + 1 = k`, `A + k = n`, `B + m = d - 1`
on tape `l 1^A 0 1^B 0 [8] 1^R 0 1^K 0^m r`, updating `(B, R, K)` from `k` to `k - 1` via a
single linear inner loop at state `2` preserving `Φ(b, c, r, k) = (c + b - 1)(r + k + 1) + k + b + 1 = n`.
It exits at `8(0)` on the exact first `k` dividing `n` (namely `k* = n / n.minFac`), leaving:
  `l 1^{n - k*} 0 1^{d - 1} 0 [8:0] 1^{k* - 1} r`.

Formalized results:
1. `div8_16t_transition_count`, `div8_16t_free_cells`: exact active transition count = 16,
   with `7(0) = none` and `8(0) = none`.
2. `div8_16t_spec` / `div8_16t_run1`: universal correctness for ALL `n ≥ 2`, ALL arbitrary outer
   half-tapes `l, r : Bits` (proving exact left-wall `minL = -2` and right-wall `maxR = n + d - 2`
   safety!), and ALL arbitrary fill transitions `f70, f80 : Option (Move 9)`.
3. `div8_16t_never_visits_70_and_first_exit`: on `DIV8_16T_clean = DIV8_16T none none`, `7(0)` is
   NEVER visited at any step `s ≤ t`, `8(0)` is reached for the FIRST time at `t`, and the machine
   halts cleanly at `8(0)`.
4. `div8_16t_blank_spec`, `div8_16t_prime`, `div8_16t_composite`, `div8_16t_peekR1_iff_prime`,
   `div8_16t_left_guard_untouched`: exact `Config 9` (`ℤ → Bool`) coordinate alignment, 1-step
   right-peek primality separation (`peekR1 = 0 ↔ Nat.Prime n`), and exact left-prefix preservation.

Standalone verification file; `import Mathlib` only, standard Lean axioms only.
-/

namespace Goldbach18Div8Core16T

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

def reaches (M : Machine k) (c d : Config k) : Prop :=
  ∃ t : ℕ, 0 < t ∧ run M c t = some d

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

theorem run_some_prefix {M : Machine k} {c d : Config k} {s t : ℕ}
    (hst : s ≤ t) (h : run M c t = some d) :
    ∃ x, run M c s = some x := by
  have hEq : s + (t - s) = t := Nat.add_sub_of_le hst
  rw [← hEq, run_add] at h
  cases hx : run M c s with
  | none => rw [hx] at h; cases h
  | some x => exact ⟨x, rfl⟩

theorem run_some_step_ne_none {M : Machine k} {c d : Config k} {s t : ℕ}
    (hst : s < t) (h : run M c t = some d) :
    ∃ x, run M c s = some x ∧ step M x ≠ none := by
  have hle : s + 1 ≤ t := hst
  obtain ⟨y, hy⟩ := run_some_prefix hle h
  change (run M c s).bind (step M) = some y at hy
  cases hx : run M c s with
  | none => rw [hx] at hy; cases hy
  | some x =>
    rw [hx] at hy
    refine ⟨x, rfl, ?_⟩
    intro hnone
    change step M x = some y at hy
    rw [hnone] at hy
    cases hy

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

theorem Go.time {M : Machine k} {n m : ℕ} {a b : Tape k} (h : Go M n a b) (e : n = m) :
    Go M m a b := e ▸ h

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

theorem Run.trans {M : Machine k} {a b d : Tape k}
    (h : Run M a b) (g : Run M b d) : Run M a d := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := g
  exact ⟨n + m, hn.plus hm⟩

theorem Run.ofGo {M : Machine k} {n : ℕ} {a b : Tape k} (h : Go M n a b) : Run M a b := ⟨n, h⟩

theorem Run1.ofGo {M : Machine k} {n : ℕ} {a b : Tape k} (hn : 0 < n) (h : Go M n a b) :
    Run1 M a b := ⟨n, hn, h⟩

theorem Run1.trans_run {M : Machine k} {a b d : Tape k}
    (h : Run1 M a b) (g : Run M b d) : Run1 M a d := by
  obtain ⟨n, hn, h1⟩ := h
  obtain ⟨m, h2⟩ := g
  exact ⟨n + m, by omega, h1.plus h2⟩

theorem Run1.reaches {M : Machine k} {a b : Tape k} (h : Run1 M a b) :
    reaches M (view a) (view b) := by
  obtain ⟨n, hn, hgo⟩ := h
  exact ⟨n, hn, iterate_sound hgo⟩

theorem getElem?_rep (b : Bool) (n i : ℕ) (l : Bits) :
    (rep b n l)[i]?.getD false = if i < n then b else l[i - n]?.getD false := by
  induction n generalizing i with
  | zero => simp [rep]
  | succ n ih =>
    cases i with
    | zero => simp [rep]
    | succ i =>
      change (rep b n l)[i]?.getD false =
        if i + 1 < n + 1 then b else l[i + 1 - (n + 1)]?.getD false
      rw [ih i]
      rcases Nat.lt_or_ge i n with h | h
      · have h1 : i + 1 < n + 1 := by omega
        simp [h, h1]
      · have hn : ¬ (i < n) := by omega
        have h1 : ¬ (i + 1 < n + 1) := by omega
        have hsub : i + 1 - (n + 1) = i - n := by omega
        simp [hn, h1, hsub]

theorem getElem?_rep_false_nil (n i : ℕ) : (rep false n [])[i]?.getD false = false := by
  rw [getElem?_rep]
  split
  · rfl
  · simp

end Semantics

/-! ## 2. Machine Definition (`DIV8_16T`) & Exact 16-Transition Audit -/

abbrev s0 : Fin 9 := ⟨0, by decide⟩
abbrev s1 : Fin 9 := ⟨1, by decide⟩
abbrev s2 : Fin 9 := ⟨2, by decide⟩
abbrev s3 : Fin 9 := ⟨3, by decide⟩
abbrev s4 : Fin 9 := ⟨4, by decide⟩
abbrev s5 : Fin 9 := ⟨5, by decide⟩
abbrev s6 : Fin 9 := ⟨6, by decide⟩
abbrev s7 : Fin 9 := ⟨7, by decide⟩
abbrev s8 : Fin 9 := ⟨8, by decide⟩

/-- `DIV8_16T` parameterized over its two unused cells `7(0) = f70` and `8(0) = f80`.
Table:
  `0(0)=1L0 0(1)=0L1 1(0)=1L2 1(1)=1L1 2(0)=1R7 2(1)=0R3 3(0)=1R5 3(1)=1R3`
  `4(0)=0L0 4(1)=1R0 5(0)=1L4 5(1)=0R5 6(0)=0R8 6(1)=1R6 7(1)=0R6 8(1)=0L1` -/
def DIV8_16T (f70 f80 : Option (Move 9)) : Machine 9
  | ⟨0, _⟩ => (some (true,  false, s0), some (false, false, s1))
  | ⟨1, _⟩ => (some (true,  false, s2), some (true,  false, s1))
  | ⟨2, _⟩ => (some (true,  true,  s7), some (false, true,  s3))
  | ⟨3, _⟩ => (some (true,  true,  s5), some (true,  true,  s3))
  | ⟨4, _⟩ => (some (false, false, s0), some (true,  true,  s0))
  | ⟨5, _⟩ => (some (true,  false, s4), some (false, true,  s5))
  | ⟨6, _⟩ => (some (false, true,  s8), some (true,  true,  s6))
  | ⟨7, _⟩ => (f70,                     some (false, true,  s6))
  | ⟨8, _⟩ => (f80,                     some (false, false, s1))

abbrev DIV8_16T_clean : Machine 9 := DIV8_16T none none

/-- Number of defined (`isSome`) transitions in a `k`-state binary Turing machine. -/
def activeTransitions {k : ℕ} (M : Machine k) : ℕ :=
  (List.finRange k).foldl
    (fun acc s => acc + (if (M s).1.isSome then 1 else 0) + (if (M s).2.isSome then 1 else 0)) 0

theorem div8_16t_transition_count : activeTransitions DIV8_16T_clean = 16 := rfl

theorem div8_16t_free_cells :
    (DIV8_16T_clean s7).1 = none ∧ (DIV8_16T_clean s8).1 = none :=
  ⟨rfl, rfl⟩

/-! ## 3. Tape Configurations & Exact Loop Lemmas -/

/-- Pure elementary characterization of the smallest nontrivial divisor `d ≥ 2` of `n`. -/
def IsSmallestDivisor (n d : ℕ) : Prop :=
  2 ≤ d ∧ d ∣ n ∧ ∀ m : ℕ, 2 ≤ m → m ∣ n → d ≤ m

def div8_input_of (d n : ℕ) (l r : Bits) : Tape 9 :=
  R s4 (false :: false :: l) (one n (rep false (d - 1) r))

def div8_mid (l : Bits) (b c r k m : ℕ) (z : Bits) : Tape 9 :=
  L s2 (one b (false :: l)) (one c (false :: one r (false :: one k (rep false m z))))

def div8_outer (l : Bits) (A B R_rem K m : ℕ) (z : Bits) : Tape 9 :=
  R s8 (false :: one B (false :: one A l)) (one R_rem (false :: one K (rep false m z)))

def div8_exit_of (d n : ℕ) (l r : Bits) : Tape 9 :=
  R s8 (false :: one (d - 1) (false :: one (n - n / d) l))
       (false :: one (n / d - 1) r)

abbrev div8_input (n : ℕ) (l r : Bits) : Tape 9 := div8_input_of n.minFac n l r
abbrev div8_exit (n : ℕ) (l r : Bits) : Tape 9 := div8_exit_of n.minFac n l r

section Transitions
variable (f70 f80 : Option (Move 9))

private theorem act_00 : act (DIV8_16T f70 f80) s0 false = some (true,  false, s0) := rfl
private theorem act_01 : act (DIV8_16T f70 f80) s0 true  = some (false, false, s1) := rfl
private theorem act_10 : act (DIV8_16T f70 f80) s1 false = some (true,  false, s2) := rfl
private theorem act_11 : act (DIV8_16T f70 f80) s1 true  = some (true,  false, s1) := rfl
private theorem act_20 : act (DIV8_16T f70 f80) s2 false = some (true,  true,  s7) := rfl
private theorem act_21 : act (DIV8_16T f70 f80) s2 true  = some (false, true,  s3) := rfl
private theorem act_30 : act (DIV8_16T f70 f80) s3 false = some (true,  true,  s5) := rfl
private theorem act_31 : act (DIV8_16T f70 f80) s3 true  = some (true,  true,  s3) := rfl
private theorem act_40 : act (DIV8_16T f70 f80) s4 false = some (false, false, s0) := rfl
private theorem act_41 : act (DIV8_16T f70 f80) s4 true  = some (true,  true,  s0) := rfl
private theorem act_50 : act (DIV8_16T f70 f80) s5 false = some (true,  false, s4) := rfl
private theorem act_51 : act (DIV8_16T f70 f80) s5 true  = some (false, true,  s5) := rfl
private theorem act_60 : act (DIV8_16T f70 f80) s6 false = some (false, true,  s8) := rfl
private theorem act_61 : act (DIV8_16T f70 f80) s6 true  = some (true,  true,  s6) := rfl
private theorem act_71 : act (DIV8_16T f70 f80) s7 true  = some (false, true,  s6) := rfl
private theorem act_81 : act (DIV8_16T f70 f80) s8 true  = some (false, false, s1) := rfl

/-- Exact 8-step initialization from `4` on `00 [1] 1^{m+1} 0 0^{d0}` to the first `8`-visit. -/
theorem div8_init (m d0 : ℕ) (l r : Bits) :
    Go (DIV8_16T f70 f80) 8
      (R s4 (false :: false :: l) (one (m + 2) (false :: rep false d0 r)))
      (div8_outer l 1 1 m 0 d0 r) := by
  let tail := one m (false :: rep false d0 r)
  have h1 : Go (DIV8_16T f70 f80) 1
      (R s4 (false :: false :: l) (true :: true :: tail))
      (R s0 (true :: false :: false :: l) (true :: tail)) :=
    Go.stepR (act_41 f70 f80) _ _
  have h2 : Go (DIV8_16T f70 f80) 1
      (L s0 (true :: true :: false :: false :: l) tail)
      (L s1 (true :: false :: false :: l) (false :: tail)) :=
    Go.stepL (act_01 f70 f80) _ _
  have h3 : Go (DIV8_16T f70 f80) 1
      (L s1 (true :: false :: false :: l) (false :: tail))
      (L s1 (false :: false :: l) (true :: false :: tail)) :=
    Go.stepL (act_11 f70 f80) _ _
  have h4 : Go (DIV8_16T f70 f80) 1
      (L s1 (false :: false :: l) (true :: false :: tail))
      (L s2 (false :: l) (true :: true :: false :: tail)) :=
    Go.stepL (act_10 f70 f80) _ _
  have h5 : Go (DIV8_16T f70 f80) 1
      (R s2 l (false :: true :: true :: false :: tail))
      (R s7 (true :: l) (true :: true :: false :: tail)) :=
    Go.stepR (act_20 f70 f80) _ _
  have h6 : Go (DIV8_16T f70 f80) 1
      (R s7 (true :: l) (true :: true :: false :: tail))
      (R s6 (false :: true :: l) (true :: false :: tail)) :=
    Go.stepR (act_71 f70 f80) _ _
  have h7 : Go (DIV8_16T f70 f80) 1
      (R s6 (false :: true :: l) (true :: false :: tail))
      (R s6 (true :: false :: true :: l) (false :: tail)) :=
    Go.stepR (act_61 f70 f80) _ _
  have h8 : Go (DIV8_16T f70 f80) 1
      (R s6 (true :: false :: true :: l) (false :: tail))
      (R s8 (false :: true :: false :: true :: l) tail) :=
    Go.stepR (act_60 f70 f80) _ _
  exact ((((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7).plus h8

/-- Inner-loop Case 1 (`r ≥ 1`): no wrap, `0` zeros consumed from the right tail. -/
theorem div8_mid_step_pos (l z : Bits) (b c r k m : ℕ) :
    Go (DIV8_16T f70 f80) (2 * c + 2 * r + 7)
      (div8_mid l (b + 1) c (r + 1) k m z)
      (div8_mid l b (c + 1) r (k + 1) m z) := by
  let L0 := one b (false :: l)
  let Z := rep false m z
  have h1 : Go (DIV8_16T f70 f80) 1
      (R s2 L0 (true :: one c (false :: one (r + 1) (false :: one k Z))))
      (R s3 (false :: L0) (one c (false :: one (r + 1) (false :: one k Z)))) :=
    Go.stepR (act_21 f70 f80) _ _
  have h2 : Go (DIV8_16T f70 f80) c
      (R s3 (false :: L0) (one c (false :: one (r + 1) (false :: one k Z))))
      (R s3 (one c (false :: L0)) (false :: one (r + 1) (false :: one k Z))) :=
    Go.sweepR (act_31 f70 f80) c _ _
  have h3 : Go (DIV8_16T f70 f80) 1
      (R s3 (one c (false :: L0)) (false :: one (r + 1) (false :: one k Z)))
      (R s5 (one (c + 1) (false :: L0)) (one (r + 1) (false :: one k Z))) :=
    Go.stepR (act_30 f70 f80) _ _
  have h4 : Go (DIV8_16T f70 f80) (r + 1)
      (R s5 (one (c + 1) (false :: L0)) (one (r + 1) (false :: one k Z)))
      (R s5 (rep false (r + 1) (one (c + 1) (false :: L0))) (false :: one k Z)) :=
    Go.sweepR (act_51 f70 f80) (r + 1) _ _
  have h5 : Go (DIV8_16T f70 f80) 1
      (L s5 (false :: rep false (r + 1) (one (c + 1) (false :: L0))) (one k Z))
      (L s4 (rep false (r + 1) (one (c + 1) (false :: L0))) (one (k + 1) Z)) :=
    Go.stepL (act_50 f70 f80) _ _
  have h6 : Go (DIV8_16T f70 f80) 1
      (L s4 (false :: rep false r (one (c + 1) (false :: L0))) (one (k + 1) Z))
      (L s0 (rep false r (one (c + 1) (false :: L0))) (false :: one (k + 1) Z)) :=
    Go.stepL (act_40 f70 f80) _ _
  have h7 : Go (DIV8_16T f70 f80) r
      (L s0 (rep false r (one (c + 1) (false :: L0))) (false :: one (k + 1) Z))
      (L s0 (one (c + 1) (false :: L0)) (one r (false :: one (k + 1) Z))) :=
    Go.sweepL (act_00 f70 f80) r _ _
  have h8 : Go (DIV8_16T f70 f80) 1
      (L s0 (true :: one c (false :: L0)) (one r (false :: one (k + 1) Z)))
      (L s1 (one c (false :: L0)) (false :: one r (false :: one (k + 1) Z))) :=
    Go.stepL (act_01 f70 f80) _ _
  have h9 : Go (DIV8_16T f70 f80) c
      (L s1 (one c (false :: L0)) (false :: one r (false :: one (k + 1) Z)))
      (L s1 (false :: L0) (one c (false :: one r (false :: one (k + 1) Z)))) :=
    Go.sweepL (act_11 f70 f80) c _ _
  have h10 : Go (DIV8_16T f70 f80) 1
      (L s1 (false :: L0) (one c (false :: one r (false :: one (k + 1) Z))))
      (L s2 L0 (one (c + 1) (false :: one r (false :: one (k + 1) Z)))) :=
    Go.stepL (act_10 f70 f80) _ _
  exact (((((((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7).plus h8).plus h9).plus
    h10).time (by omega)

/-- Inner-loop Case 2 (`r = 0`): quotient wraps (`c → c + 2`, `r → k`, `k → 0`), consuming
exactly `1` zero from the right tail. -/
theorem div8_mid_step_zero (l z : Bits) (b c k m : ℕ) :
    Go (DIV8_16T f70 f80) (2 * c + 7)
      (div8_mid l (b + 1) c 0 k (m + 1) z)
      (div8_mid l b (c + 2) k 0 m z) := by
  let L0 := one b (false :: l)
  let Z := rep false m z
  have h1 : Go (DIV8_16T f70 f80) 1
      (R s2 L0 (true :: one c (false :: false :: one k (false :: Z))))
      (R s3 (false :: L0) (one c (false :: false :: one k (false :: Z)))) :=
    Go.stepR (act_21 f70 f80) _ _
  have h2 : Go (DIV8_16T f70 f80) c
      (R s3 (false :: L0) (one c (false :: false :: one k (false :: Z))))
      (R s3 (one c (false :: L0)) (false :: false :: one k (false :: Z))) :=
    Go.sweepR (act_31 f70 f80) c _ _
  have h3 : Go (DIV8_16T f70 f80) 1
      (R s3 (one c (false :: L0)) (false :: false :: one k (false :: Z)))
      (R s5 (one (c + 1) (false :: L0)) (false :: one k (false :: Z))) :=
    Go.stepR (act_30 f70 f80) _ _
  have h4 : Go (DIV8_16T f70 f80) 1
      (L s5 (false :: one (c + 1) (false :: L0)) (one k (false :: Z)))
      (L s4 (one (c + 1) (false :: L0)) (true :: one k (false :: Z))) :=
    Go.stepL (act_50 f70 f80) _ _
  have h5 : Go (DIV8_16T f70 f80) 1
      (R s4 (one c (false :: L0)) (true :: true :: one k (false :: Z)))
      (R s0 (one (c + 1) (false :: L0)) (true :: one k (false :: Z))) :=
    Go.stepR (act_41 f70 f80) _ _
  have h6 : Go (DIV8_16T f70 f80) 1
      (L s0 (true :: one (c + 1) (false :: L0)) (one k (false :: Z)))
      (L s1 (one (c + 1) (false :: L0)) (false :: one k (false :: Z))) :=
    Go.stepL (act_01 f70 f80) _ _
  have h7 : Go (DIV8_16T f70 f80) (c + 1)
      (L s1 (one (c + 1) (false :: L0)) (false :: one k (false :: Z)))
      (L s1 (false :: L0) (one (c + 1) (false :: one k (false :: Z)))) :=
    Go.sweepL (act_11 f70 f80) (c + 1) _ _
  have h8 : Go (DIV8_16T f70 f80) 1
      (L s1 (false :: L0) (one (c + 1) (false :: one k (false :: Z))))
      (L s2 L0 (one (c + 2) (false :: one k (false :: Z)))) :=
    Go.stepL (act_10 f70 f80) _ _
  exact (((((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7).plus h8).time (by omega)

/-- Entering the inner loop from `8(1)` (`2` steps). -/
theorem div8_outer_enter (l z : Bits) (A B R' K m : ℕ) :
    Go (DIV8_16T f70 f80) 2
      (div8_outer l A B (R' + 1) K m z)
      (div8_mid (one A l) B 1 R' K m z) := by
  have h1 : Go (DIV8_16T f70 f80) 1
      (L s8 (true :: false :: one B (false :: one A l)) (one R' (false :: one K (rep false m z))))
      (L s1 (false :: one B (false :: one A l))
        (false :: one R' (false :: one K (rep false m z)))) :=
    Go.stepL (act_81 f70 f80) _ _
  have h2 : Go (DIV8_16T f70 f80) 1
      (L s1 (false :: one B (false :: one A l))
        (false :: one R' (false :: one K (rep false m z))))
      (L s2 (one B (false :: one A l))
        (true :: false :: one R' (false :: one K (rep false m z)))) :=
    Go.stepL (act_10 f70 f80) _ _
  exact h1.plus h2

/-- Exiting the inner loop at `b = 0` (`c = B' + 1 ≥ 1`, NEVER visiting `7(0)`). -/
theorem div8_mid_exit (l z : Bits) (A B' r k m : ℕ) :
    Go (DIV8_16T f70 f80) (B' + 3)
      (div8_mid (one A l) 0 (B' + 1) r k m z)
      (div8_outer l (A + 1) B' r k m z) := by
  let tail := false :: one r (false :: one k (rep false m z))
  have h1 : Go (DIV8_16T f70 f80) 1
      (R s2 (one A l) (false :: true :: one B' tail))
      (R s7 (one (A + 1) l) (true :: one B' tail)) :=
    Go.stepR (act_20 f70 f80) _ _
  have h2 : Go (DIV8_16T f70 f80) 1
      (R s7 (one (A + 1) l) (true :: one B' tail))
      (R s6 (false :: one (A + 1) l) (one B' tail)) :=
    Go.stepR (act_71 f70 f80) _ _
  have h3 : Go (DIV8_16T f70 f80) B'
      (R s6 (false :: one (A + 1) l) (one B' tail))
      (R s6 (one B' (false :: one (A + 1) l)) tail) :=
    Go.sweepR (act_61 f70 f80) B' _ _
  have h4 : Go (DIV8_16T f70 f80) 1
      (R s6 (one B' (false :: one (A + 1) l)) (false :: one r (false :: one k (rep false m z))))
      (R s8 (false :: one B' (false :: one (A + 1) l))
        (one r (false :: one k (rep false m z)))) :=
    Go.stepR (act_60 f70 f80) _ _
  exact (((h1.plus h2).plus h3).plus h4).time (by omega)

/-- Complete inner loop at state `2` by induction on `b`, preserving the exact arithmetic
invariant `Φ(b, c, r, k) = (c + b - 1) * k' + k + b + 1 = n` and right-zero budget
`(c + b - 1) + m = d - 1`. -/
theorem div8_mid_loop (l z : Bits) (n d k' : ℕ)
    (hk' : n ≤ d * k') (hd : 1 ≤ d) :
    ∀ b c r k m,
      1 ≤ c →
      r + k + 1 = k' →
      (c + b - 1) * k' + k + b + 1 = n →
      (c + b - 1) + m = d - 1 →
      ∃ c' r' k_out m',
        1 ≤ c' ∧
        r' + k_out + 1 = k' ∧
        (c' - 1) * k' + k_out + 1 = n ∧
        (c' - 1) + m' = d - 1 ∧
        Run (DIV8_16T f70 f80) (div8_mid l b c r k m z) (div8_mid l 0 c' r' k_out m' z) := by
  intro b
  induction b with
  | zero =>
    intro c r k m hc hrk hphi hm
    refine ⟨c, r, k, m, hc, hrk, ?_, ?_, Run.refl _⟩
    · simpa using hphi
    · simpa using hm
  | succ b ih =>
    intro c r k m hc hrk hphi hm
    cases r with
    | succ r =>
      have hstep : Run (DIV8_16T f70 f80)
          (div8_mid l (b + 1) c (r + 1) k m z)
          (div8_mid l b (c + 1) r (k + 1) m z) :=
        Run.ofGo (div8_mid_step_pos f70 f80 l z b c r k m)
      have hphi' : (c + 1 + b - 1) * k' + (k + 1) + b + 1 = n := by
        have h1 : c + 1 + b - 1 = c + (b + 1) - 1 := by omega
        rw [h1]
        omega
      obtain ⟨c', r', k_out, m', hc', hrk', hphi_out, hm_out, hrun⟩ :=
        ih (c + 1) r (k + 1) m (by omega) (by omega) hphi' (by omega)
      exact ⟨c', r', k_out, m', hc', hrk', hphi_out, hm_out, hstep.trans hrun⟩
    | zero =>
      -- Since `r = 0`, `k + 1 = k'`, so `n = (c + b + 1) * k' + (b + 1) > (c + b + 1) * k'`.
      -- Combined with `n ≤ d * k'`, this forces `c + b + 1 < d`, hence `m ≥ 1`!
      have hk1 : k + 1 = k' := by omega
      have hmul_lt : (c + b + 1) * k' < d * k' := by
        have h1 : c + (b + 1) - 1 = c + b := by omega
        have h2 : (c + b) * k' + (k + 1) + (b + 1) = n := by
          rw [h1] at hphi
          omega
        rw [hk1] at h2
        have h3 : (c + b + 1) * k' = (c + b) * k' + k' := by rw [Nat.add_mul, Nat.one_mul]
        omega
      have hlt_d : c + b + 1 < d := Nat.lt_of_mul_lt_mul_right hmul_lt
      have hm_pos : 1 ≤ m := by omega
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hstep : Run (DIV8_16T f70 f80)
          (div8_mid l (b + 1) c 0 k (m' + 1) z)
          (div8_mid l b (c + 2) k 0 m' z) :=
        Run.ofGo (div8_mid_step_zero f70 f80 l z b c k m')
      have hphi' : (c + 2 + b - 1) * k' + 0 + b + 1 = n := by
        have h1 : c + 2 + b - 1 = (c + (b + 1) - 1) + 1 := by omega
        rw [h1, Nat.add_mul, Nat.one_mul]
        omega
      obtain ⟨c', r', k_out, m_out, hc', hrk', hphi_out, hm_out, hrun⟩ :=
        ih (c + 2) k 0 m' (by omega) (by omega) hphi' (by omega)
      exact ⟨c', r', k_out, m_out, hc', hrk', hphi_out, hm_out, hstep.trans hrun⟩

/-- Outer loop descending `k = n / d + t` down to `k* = n / d`, for any smallest divisor `d`
of `n` (purely constructive, no `Nat.minFac` or `Classical.choice`). -/
theorem div8_outer_loop_of (l z : Bits) (n d : ℕ) (hn : 2 ≤ n) (hmin : IsSmallestDivisor n d) :
    ∀ t A B R_rem K m,
      n / d + t < n →
      A + (n / d + t) = n →
      R_rem + K + 1 = n / d + t →
      B * (n / d + t) + (K + 1) = n →
      B + m = d - 1 →
      Run (DIV8_16T f70 f80) (div8_outer l A B R_rem K m z) (div8_exit_of d n l z) := by
  obtain ⟨hd_ge2, hd_dvd, hd_least⟩ := hmin
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
  have hkStar_pos : 1 ≤ n / d := by
    cases hk0 : n / d with
    | zero => rw [hk0, Nat.mul_zero] at hmul; omega
    | succ _ => omega
  intro t
  induction t with
  | zero =>
    intro A B R_rem K m _ hA hRK hBK hm
    simp only [Nat.add_zero] at hA hRK hBK
    have hK_dvd : (n / d) ∣ (K + 1) := by
      have hdvd_sum : (n / d) ∣ B * (n / d) + (K + 1) := by
        rw [hBK]
        exact ⟨d, by rw [Nat.mul_comm, hmul]⟩
      exact (Nat.dvd_add_right (Nat.dvd_mul_left (n / d) B)).mp hdvd_sum
    have hK_ge : n / d ≤ K + 1 := Nat.le_of_dvd (by omega) hK_dvd
    have hK_eq : K + 1 = n / d := by omega
    have hR_eq : R_rem = 0 := by omega
    have hB_mul : (B + 1) * (n / d) = d * (n / d) := by
      calc (B + 1) * (n / d)
          = B * (n / d) + (n / d) := by rw [Nat.add_mul, Nat.one_mul]
        _ = B * (n / d) + (K + 1) := by rw [hK_eq]
        _ = n := hBK
        _ = d * (n / d) := hmul.symm
    have hB1_eq : B + 1 = d := Nat.eq_of_mul_eq_mul_right (by omega) hB_mul
    have hB_eq : B = d - 1 := by omega
    have hm_eq : m = 0 := by omega
    have hA_eq : A = n - n / d := by omega
    have hK_sub : K = n / d - 1 := by omega
    subst hR_eq hB_eq hm_eq hA_eq hK_sub
    exact Run.refl _
  | succ t ih =>
    intro A B R_rem K m hlt hA hRK hBK hm
    cases R_rem with
    | zero =>
      exfalso
      have hK_eq : K + 1 = n / d + (t + 1) := by omega
      have hn_eq : (B + 1) * (n / d + (t + 1)) = n := by
        calc (B + 1) * (n / d + (t + 1))
            = B * (n / d + (t + 1)) + (n / d + (t + 1)) := by rw [Nat.add_mul, Nat.one_mul]
          _ = B * (n / d + (t + 1)) + (K + 1) := by rw [hK_eq]
          _ = n := hBK
      have hB1_dvd : (B + 1) ∣ n := ⟨n / d + (t + 1), hn_eq.symm⟩
      have hB1_ge2 : 2 ≤ B + 1 := by
        cases hB0 : B with
        | zero => rw [hB0, Nat.zero_add, Nat.one_mul] at hn_eq; omega
        | succ _ => omega
      have hd_le : d ≤ B + 1 := hd_least (B + 1) hB1_ge2 hB1_dvd
      have hmul_le : d * (n / d + (t + 1)) ≤ d * (n / d) :=
        calc d * (n / d + (t + 1))
            ≤ (B + 1) * (n / d + (t + 1)) := Nat.mul_le_mul_right _ hd_le
          _ = n := hn_eq
          _ = d * (n / d) := hmul.symm
      have hle_k : n / d + (t + 1) ≤ n / d :=
        Nat.le_of_mul_le_mul_left hmul_le (by omega)
      omega
    | succ R' =>
      let k' := n / d + t
      have hk'_bound : n ≤ d * k' := by
        rw [← hmul]
        exact Nat.mul_le_mul_left d (by omega)
      have h_enter : Run (DIV8_16T f70 f80)
          (div8_outer l A B (R' + 1) K m z)
          (div8_mid (one A l) B 1 R' K m z) :=
        Run.ofGo (div8_outer_enter f70 f80 l z A B R' K m)
      have hphi0 : (1 + B - 1) * k' + K + B + 1 = n := by
        have h1 : 1 + B - 1 = B := by omega
        rw [h1]
        have h2 : B * (k' + 1) = B * k' + B := by rw [Nat.mul_add, Nat.mul_one]
        have h3 : n / d + (t + 1) = k' + 1 := by omega
        rw [h3, h2] at hBK
        omega
      obtain ⟨c', r', k_out, m_out, hc', hrk', hphi_out, hm_out, h_mid⟩ :=
        div8_mid_loop f70 f80 (one A l) z n d k' hk'_bound (by omega)
          B 1 R' K m (by omega) (by omega) hphi0 (by omega)
      obtain ⟨B', rfl⟩ : ∃ B', c' = B' + 1 := ⟨c' - 1, by omega⟩
      have h_exit : Run (DIV8_16T f70 f80)
          (div8_mid (one A l) 0 (B' + 1) r' k_out m_out z)
          (div8_outer l (A + 1) B' r' k_out m_out z) :=
        Run.ofGo (div8_mid_exit f70 f80 l z A B' r' k_out m_out)
      have hphi_next : B' * (n / d + t) + (k_out + 1) = n := by
        rw [← Nat.add_assoc]
        simpa [k'] using hphi_out
      have h_next := ih (A + 1) B' r' k_out m_out
        (by omega) (by omega) (by omega) hphi_next (by omega)
      exact (h_enter.trans h_mid).trans (h_exit.trans h_next)

/-- Purely constructive main zipper theorem (`[propext, Quot.sound]` only!): for ALL `n ≥ 2`,
its smallest divisor `d ≥ 2`, arbitrary outer half-tapes `l, r : Bits`, and arbitrary fill
transitions `f70, f80`, `DIV8_16T` transitions in `> 0` steps from `div8_input_of d n l r` to
`div8_exit_of d n l r`, never crossing `minL = -2` or `maxR = n + d - 2`. -/
theorem div8_16t_run1_of (n d : ℕ) (hn : 2 ≤ n) (hmin : IsSmallestDivisor n d) (l r : Bits) :
    Run1 (DIV8_16T f70 f80) (div8_input_of d n l r) (div8_exit_of d n l r) := by
  have ⟨hd_ge2, hd_dvd, _⟩ := hmin
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
  have hkStar_lt : n / d < n := by
    have : 2 * (n / d) ≤ d * (n / d) := Nat.mul_le_mul_right (n / d) hd_ge2
    rw [hmul] at this
    have hk_pos : 1 ≤ n / d := by
      cases hk0 : n / d with
      | zero => rw [hk0, Nat.mul_zero] at hmul; omega
      | succ _ => omega
    omega
  have h_init_eq : div8_input_of d n l r =
      R s4 (false :: false :: l) (one ((n - 2) + 2) (false :: rep false (d - 2) r)) := by
    unfold div8_input_of
    have h1 : (n - 2) + 2 = n := by omega
    have h2 : d - 1 = (d - 2) + 1 := by omega
    rw [h1, h2]
    rfl
  have h_init : Run1 (DIV8_16T f70 f80)
      (div8_input_of d n l r) (div8_outer l 1 1 (n - 2) 0 (d - 2) r) := by
    rw [h_init_eq]
    exact Run1.ofGo (by omega) (div8_init f70 f80 (n - 2) (d - 2) l r)
  have h_loop : Run (DIV8_16T f70 f80)
      (div8_outer l 1 1 (n - 2) 0 (d - 2) r) (div8_exit_of d n l r) :=
    div8_outer_loop_of f70 f80 l r n d hn hmin (n - 1 - n / d) 1 1 (n - 2) 0 (d - 2)
      (by omega) (by omega) (by omega) (by rw [Nat.one_mul]; omega) (by omega)
  exact h_init.trans_run h_loop

/-- Purely constructive `Config 9` divisibility & primality specification (`[propext, Quot.sound]`). -/
theorem div8_16t_div_spec (n d : ℕ) (hn : 2 ≤ n) (hmin : IsSmallestDivisor n d) (l r : Bits) :
    reaches (DIV8_16T f70 f80) (view (div8_input_of d n l r)) (view (div8_exit_of d n l r)) :=
  (div8_16t_run1_of f70 f80 n d hn hmin l r).reaches

theorem isSmallestDivisor_minFac {n : ℕ} (hn : 2 ≤ n) : IsSmallestDivisor n n.minFac :=
  ⟨(Nat.minFac_prime (by omega)).two_le, Nat.minFac_dvd n,
    fun _ hm hdvd => Nat.minFac_le_of_dvd hm hdvd⟩

/-- Main zipper theorem instantiated at `d = n.minFac`. -/
theorem div8_16t_run1 (n : ℕ) (hn : 2 ≤ n) (l r : Bits) :
    Run1 (DIV8_16T f70 f80) (div8_input n l r) (div8_exit n l r) :=
  div8_16t_run1_of f70 f80 n n.minFac hn (isSmallestDivisor_minFac hn) l r

/-- Universal `Config 9` reachability theorem for arbitrary `f70, f80` and arbitrary outer
half-tapes `l, r : Bits` (strict left-wall `minL = -2` & right-wall `maxR = n + d - 2` safety). -/
theorem div8_16t_spec (n : ℕ) (hn : 2 ≤ n) (l r : Bits) :
    reaches (DIV8_16T f70 f80) (view (div8_input n l r)) (view (div8_exit n l r)) :=
  (div8_16t_run1 f70 f80 n hn l r).reaches

end Transitions

/-! ## 4. Non-Reachability of `7(0)` & First-Exit Halting at `8(0)` -/

theorem step_div8_clean_70 (t : ℤ → Bool) (h0 : t 0 = false) :
    step DIV8_16T_clean (s7, t) = none := by
  simp [step, h0, DIV8_16T_clean, DIV8_16T]

theorem step_div8_clean_80 (t : ℤ → Bool) (h0 : t 0 = false) :
    step DIV8_16T_clean (s8, t) = none := by
  simp [step, h0, DIV8_16T_clean, DIV8_16T]

/-- Purely constructive non-reachability of `7(0)` & first-exit halting at `8(0)`. -/
theorem div8_16t_never_visits_70_of (n d : ℕ) (hn : 2 ≤ n) (hmin : IsSmallestDivisor n d)
    (l r : Bits) :
    ∃ t : ℕ, 0 < t ∧
      run DIV8_16T_clean (view (div8_input_of d n l r)) t = some (view (div8_exit_of d n l r)) ∧
      step DIV8_16T_clean (view (div8_exit_of d n l r)) = none ∧
      (∀ s ≤ t, ∀ c, run DIV8_16T_clean (view (div8_input_of d n l r)) s = some c →
        ¬ (c.1 = s7 ∧ c.2 0 = false)) ∧
      (∀ s < t, ∀ c, run DIV8_16T_clean (view (div8_input_of d n l r)) s = some c →
        ¬ (c.1 = s8 ∧ c.2 0 = false)) := by
  obtain ⟨t, ht_pos, hrun⟩ := div8_16t_div_spec none none n d hn hmin l r
  refine ⟨t, ht_pos, hrun, ?_, ?_, ?_⟩
  · exact step_div8_clean_80 _ rfl
  · intro s hst c hcs ⟨hc1, hc0⟩
    rcases Nat.lt_or_eq_of_le hst with hlt | rfl
    · obtain ⟨x, hx, hne⟩ := run_some_step_ne_none hlt hrun
      rw [hcs] at hx
      cases hx
      have hnone : step DIV8_16T_clean c = none := by
        cases c with
        | mk st tape =>
          dsimp at hc1 hc0
          subst hc1
          exact step_div8_clean_70 tape hc0
      exact hne hnone
    · rw [hrun] at hcs
      cases hcs
      change s8 = s7 at hc1
      exact absurd hc1 (by decide)
  · intro s hlt c hcs ⟨hc1, hc0⟩
    obtain ⟨x, hx, hne⟩ := run_some_step_ne_none hlt hrun
    rw [hcs] at hx
    cases hx
    have hnone : step DIV8_16T_clean c = none := by
      cases c with
      | mk st tape =>
        dsimp at hc1 hc0
        subst hc1
        exact step_div8_clean_80 tape hc0
    exact hne hnone

/-- Instantiation of `div8_16t_never_visits_70_of` at `d = n.minFac`. -/
theorem div8_16t_never_visits_70_and_first_exit (n : ℕ) (hn : 2 ≤ n) (l r : Bits) :
    ∃ t : ℕ, 0 < t ∧
      run DIV8_16T_clean (view (div8_input n l r)) t = some (view (div8_exit n l r)) ∧
      step DIV8_16T_clean (view (div8_exit n l r)) = none ∧
      (∀ s ≤ t, ∀ c, run DIV8_16T_clean (view (div8_input n l r)) s = some c →
        ¬ (c.1 = s7 ∧ c.2 0 = false)) ∧
      (∀ s < t, ∀ c, run DIV8_16T_clean (view (div8_input n l r)) s = some c →
        ¬ (c.1 = s8 ∧ c.2 0 = false)) :=
  div8_16t_never_visits_70_of n n.minFac hn (isSmallestDivisor_minFac hn) l r

/-! ## 5. Exact `Config 9` Coordinate Alignment, Prime/Composite Right-Peek & Left-Wall Safety -/

/-- Exact standard input `Config 9`: state `4` at coordinate `0` on `1^n` (`0 ≤ i < n`). -/
def div8_inputConfig (n : ℕ) : Config 9 :=
  (s4, fun i : ℤ => decide (0 ≤ i ∧ i < (n : ℤ)))

/-- Exact exit `Config 9` at `8(0)` relative to the head at coordinate `0`:
  `1^{n - k*} 0 1^{d - 1} 0 [8:0] 1^{k* - 1}` where `d = n.minFac`, `k* = n / d`. -/
def div8_exitConfig (n : ℕ) : Config 9 :=
  let d : ℤ := n.minFac
  let k : ℤ := n / n.minFac
  (s8, fun i : ℤ => decide (
    (1 ≤ i ∧ i ≤ k - 1) ∨
    (-d ≤ i ∧ i ≤ -2) ∨
    (-d - 1 - ((n : ℤ) - k) ≤ i ∧ i ≤ -d - 2)))

/-- Exact prime exit `Config 9` at `8(0)`: `1^{n - 1} 0 1^{n - 1} 0 [8:0]` (all zeros for `i ≥ 0`). -/
def div8_primeExitConfig (n : ℕ) : Config 9 :=
  (s8, fun i : ℤ => decide (
    (-(n : ℤ) ≤ i ∧ i ≤ -2) ∨
    (-2 * (n : ℤ) ≤ i ∧ i ≤ -(n : ℤ) - 2)))

theorem view_div8_input_blank (n : ℕ) (hn : 2 ≤ n) :
    view (div8_input n [] []) = div8_inputConfig n := by
  apply Prod.ext
  · rfl
  · funext i
    unfold div8_input div8_inputConfig
    cases i with
    | ofNat j =>
      cases j with
      | zero =>
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        change true = decide (0 ≤ (0 : ℤ) ∧ (0 : ℤ) < ((m + 1 : ℕ) : ℤ))
        symm
        apply decide_eq_true
        omega
      | succ j =>
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        change (one m (rep false ((m + 1).minFac - 1) []))[j]?.getD false =
          decide (0 ≤ ((j + 1 : ℕ) : ℤ) ∧ ((j + 1 : ℕ) : ℤ) < ((m + 1 : ℕ) : ℤ))
        rw [getElem?_rep]
        rcases Nat.lt_or_ge j m with h | h
        · simp only [h, ↓reduceIte]
          symm
          apply decide_eq_true
          omega
        · have hn : ¬ (j < m) := by omega
          simp only [hn, ↓reduceIte, getElem?_rep_false_nil]
          symm
          apply decide_eq_false
          omega
    | negSucc j =>
      change (false :: false :: ([] : Bits))[j]?.getD false =
        decide (0 ≤ Int.negSucc j ∧ Int.negSucc j < (n : ℤ))
      have hL : (false :: false :: ([] : Bits))[j]?.getD false = false := by
        cases j with
        | zero => rfl
        | succ j =>
          cases j with
          | zero => rfl
          | succ j => simp
      rw [hL]
      symm
      apply decide_eq_false
      omega

theorem view_div8_exit_blank (n : ℕ) (hn : 2 ≤ n) :
    view (div8_exit n [] []) = div8_exitConfig n := by
  have hd_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hd_ge2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hd_dvd
  have hk_pos : 1 ≤ n / n.minFac := by
    cases hk0 : n / n.minFac with
    | zero => rw [hk0, Nat.mul_zero] at hmul; omega
    | succ _ => omega
  have hk_le : n / n.minFac ≤ n := by
    have : 1 * (n / n.minFac) ≤ n.minFac * (n / n.minFac) :=
      Nat.mul_le_mul_right (n / n.minFac) (by omega)
    rw [Nat.one_mul, hmul] at this
    exact this
  apply Prod.ext
  · rfl
  · funext i
    unfold div8_exit div8_exitConfig
    cases i with
    | ofNat j =>
      cases j with
      | zero =>
        change false = decide _
        simp only [Int.ofNat_eq_natCast, Nat.cast_zero]
        symm
        apply decide_eq_false
        omega
      | succ j =>
        change (one (n / n.minFac - 1) [])[j]?.getD false = decide _
        simp only [Int.ofNat_eq_natCast]
        rw [getElem?_rep]
        rcases Nat.lt_or_ge j (n / n.minFac - 1) with h | h
        · simp only [h, ↓reduceIte]
          symm
          apply decide_eq_true
          omega
        · have hnot : ¬ (j < n / n.minFac - 1) := by omega
          simp only [hnot, ↓reduceIte, List.getElem?_nil, Option.getD_none]
          symm
          apply decide_eq_false
          omega
    | negSucc j =>
      change (false :: one (n.minFac - 1) (false :: one (n - n / n.minFac) []))[j]?.getD false =
        decide _
      cases j with
      | zero =>
        change false = decide _
        symm
        apply decide_eq_false
        omega
      | succ j =>
        change (one (n.minFac - 1) (false :: one (n - n / n.minFac) []))[j]?.getD false = decide _
        rw [getElem?_rep]
        rcases Nat.lt_or_ge j (n.minFac - 1) with h1 | h1
        · simp only [h1, ↓reduceIte]
          symm
          apply decide_eq_true
          omega
        · have h1n : ¬ (j < n.minFac - 1) := by omega
          simp only [h1n, ↓reduceIte]
          cases hj : j - (n.minFac - 1) with
          | zero =>
            change false = decide _
            symm
            apply decide_eq_false
            omega
          | succ j' =>
            change (one (n - n / n.minFac) [])[j']?.getD false = decide _
            rw [getElem?_rep]
            rcases Nat.lt_or_ge j' (n - n / n.minFac) with h2 | h2
            · simp only [h2, ↓reduceIte]
              symm
              apply decide_eq_true
              omega
            · have h2n : ¬ (j' < n - n / n.minFac) := by omega
              simp only [h2n, ↓reduceIte, List.getElem?_nil, Option.getD_none]
              symm
              apply decide_eq_false
              omega

theorem div8_exitConfig_prime_eq {n : ℕ} (hp : Nat.Prime n) :
    div8_exitConfig n = div8_primeExitConfig n := by
  have hmf : n.minFac = n := hp.minFac_eq
  have hdiv : n / n = 1 := Nat.div_self hp.pos
  have h2 : 2 ≤ n := hp.two_le
  apply Prod.ext
  · rfl
  · funext i
    unfold div8_exitConfig div8_primeExitConfig
    simp only [hmf]
    rw [decide_eq_decide]
    omega

/-- Standard blank-background specification on `Config 9`: for all `n ≥ 2`, `DIV8_16T` reaches
`div8_exitConfig n` from `div8_inputConfig n`. -/
theorem div8_16t_blank_spec (f70 f80 : Option (Move 9)) (n : ℕ) (hn : 2 ≤ n) :
    reaches (DIV8_16T f70 f80) (div8_inputConfig n) (div8_exitConfig n) := by
  rw [← view_div8_input_blank n hn, ← view_div8_exit_blank n hn]
  exact div8_16t_spec f70 f80 n hn [] []

/-- Exact prime theorem: for every prime `p`, `DIV8_16T` reaches `1^{p-1} 0 1^{p-1} 0 [8:0]`,
and its 1-step right peek `(i = 1)` is `false` (in fact all cells `i ≥ 0` are `false`). -/
theorem div8_16t_prime (f70 f80 : Option (Move 9)) (p : ℕ) (hp : Nat.Prime p) :
    reaches (DIV8_16T f70 f80) (div8_inputConfig p) (div8_primeExitConfig p) ∧
    (∀ i : ℤ, 0 ≤ i → (div8_primeExitConfig p).2 i = false) := by
  have h2 : 2 ≤ p := hp.two_le
  refine ⟨?_, ?_⟩
  · rw [← div8_exitConfig_prime_eq hp]
    exact div8_16t_blank_spec f70 f80 p h2
  · intro i hi
    unfold div8_primeExitConfig
    apply decide_eq_false
    omega

/-- Exact composite theorem: for every composite `n ≥ 2`, `DIV8_16T` reaches `div8_exitConfig n`
encoding the smallest divisor `d = n.minFac` (`2 ≤ d < n`, `d ∣ n`) and cofactor `k = n / d ≥ 2`,
and its 1-step right peek `(i = 1)` is `true`. -/
theorem div8_16t_composite (f70 f80 : Option (Move 9)) (n : ℕ) (hn : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
    reaches (DIV8_16T f70 f80) (div8_inputConfig n) (div8_exitConfig n) ∧
    (div8_exitConfig n).2 1 = true ∧
    2 ≤ n.minFac ∧ n.minFac < n ∧ n.minFac ∣ n ∧ 2 ≤ n / n.minFac := by
  have hd_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hd_prime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  have hd_ge2 : 2 ≤ n.minFac := hd_prime.two_le
  have hd_le : n.minFac ≤ n := Nat.minFac_le (by omega)
  have hd_lt : n.minFac < n := by
    rcases Nat.lt_or_eq_of_le hd_le with hlt | heq
    · exact hlt
    · exfalso
      rw [heq] at hd_prime
      exact hnp hd_prime
  have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hd_dvd
  have hk_ge2 : 2 ≤ n / n.minFac := by
    cases hk : n / n.minFac with
    | zero => rw [hk, Nat.mul_zero] at hmul; omega
    | succ k' =>
      cases k' with
      | zero => rw [hk, Nat.mul_one] at hmul; omega
      | succ _ => omega
  refine ⟨div8_16t_blank_spec f70 f80 n hn, ?_, hd_ge2, hd_lt, hd_dvd, hk_ge2⟩
  unfold div8_exitConfig
  apply decide_eq_true
  omega

/-- Exact 1-step right-peek primality separation (`peekR1 = 0 ↔ Nat.Prime n`). -/
theorem div8_16t_peekR1_iff_prime (n : ℕ) (hn : 2 ≤ n) :
    (div8_exitConfig n).2 1 = false ↔ Nat.Prime n := by
  constructor
  · intro h0
    if hp : Nat.Prime n then
      exact hp
    else
      exfalso
      have h1 : (div8_exitConfig n).2 1 = true := (div8_16t_composite none none n hn hp).2.1
      rw [h0] at h1
      cases h1
  · intro hp
    rw [div8_exitConfig_prime_eq hp]
    exact (div8_16t_prime none none n hp).2 1 (by omega)

/-- Purely constructive left-wall safety (`minL = -2`, `[propext, Quot.sound]`): for ANY
arbitrary left prefix `l : Bits` placed behind `00` (coordinates `-3 - j`), `DIV8_16T` preserves
every bit of `l` untouched at the exact shifted coordinates `-(d + 2 + (n - n / d) + j)`. -/
theorem div8_16t_left_guard_untouched_of (d n : ℕ) (l r : Bits) (j : ℕ) :
    (view (div8_input_of d n l r)).2 (Int.negSucc (j + 2)) = l[j]?.getD false ∧
    (view (div8_exit_of d n l r)).2
      (Int.negSucc (1 + (d - 1) + 1 + (n - n / d) + j)) = l[j]?.getD false := by
  constructor
  · rfl
  · unfold div8_exit_of view
    change (false :: one (d - 1) (false :: one (n - n / d) l))[
      1 + (d - 1) + 1 + (n - n / d) + j]?.getD false = l[j]?.getD false
    have hidx : 1 + (d - 1) + 1 + (n - n / d) + j =
        ((d - 1) + 1 + (n - n / d) + j) + 1 := by omega
    rw [hidx]
    change (one (d - 1) (false :: one (n - n / d) l))[
      (d - 1) + 1 + (n - n / d) + j]?.getD false = l[j]?.getD false
    rw [getElem?_rep]
    have h1 : ¬ ((d - 1) + 1 + (n - n / d) + j < d - 1) := by omega
    have hs1 : (d - 1) + 1 + (n - n / d) + j - (d - 1) =
        ((n - n / d) + j) + 1 := by omega
    simp only [h1, ↓reduceIte, hs1]
    change (one (n - n / d) l)[(n - n / d) + j]?.getD false = l[j]?.getD false
    rw [getElem?_rep]
    have h2 : ¬ ((n - n / d) + j < n - n / d) := by omega
    have hs2 : (n - n / d) + j - (n - n / d) = j := by omega
    simp only [h2, ↓reduceIte, hs2]

/-- Left-wall safety instantiated at `d = n.minFac`. -/
theorem div8_16t_left_guard_untouched (n : ℕ) (l r : Bits) (j : ℕ) :
    (view (div8_input n l r)).2 (Int.negSucc (j + 2)) = l[j]?.getD false ∧
    (view (div8_exit n l r)).2
      (Int.negSucc (1 + (n.minFac - 1) + 1 + (n - n / n.minFac) + j)) = l[j]?.getD false :=
  div8_16t_left_guard_untouched_of n.minFac n l r j

end Goldbach18Div8Core16T

/-! ## Axiom Audit -/
#print axioms Goldbach18Div8Core16T.div8_16t_transition_count
#print axioms Goldbach18Div8Core16T.div8_16t_free_cells
#print axioms Goldbach18Div8Core16T.div8_16t_div_spec
#print axioms Goldbach18Div8Core16T.div8_16t_never_visits_70_of
#print axioms Goldbach18Div8Core16T.div8_16t_left_guard_untouched_of
#print axioms Goldbach18Div8Core16T.div8_16t_spec
#print axioms Goldbach18Div8Core16T.div8_16t_never_visits_70_and_first_exit
#print axioms Goldbach18Div8Core16T.div8_16t_blank_spec
#print axioms Goldbach18Div8Core16T.div8_16t_prime
#print axioms Goldbach18Div8Core16T.div8_16t_composite
#print axioms Goldbach18Div8Core16T.div8_16t_peekR1_iff_prime
#print axioms Goldbach18Div8Core16T.div8_16t_left_guard_untouched
