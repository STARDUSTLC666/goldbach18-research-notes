import Tape68

/-!
Outcome classification of the 24 labelled 16-state tables in e203-0.
Use index 0 for the first line, 23 for the last. Each table starts at G
(index 6), as in the supplied representatives. The classifications below
are for these explicit tables; no enumeration result is needed here.
-/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
namespace TM17.Prefix203

private abbrev go (b d : Bool) (s : Fin 16) : Option (Move 16) := some (b, d, s)
private abbrev zl := go false false
private abbrev zr := go false true
private abbrev ol := go true false
private abbrev oright := go true true

/-- The six control choices repeat in the second group of twelve,
with the turn back to K replaced by a turn to O. -/
def machine (i : Fin 24) : Machine 16 := fun s =>
  let v := (i.val % 12) / 2
  let alt := if i.val < 12 then ol 10 else ol 14
  match s.val with
  | 0 => (zl 3, if i.val % 2 = 0 then zl 2 else zl 13)
  | 1 => (zl 5, zl 1)
  | 2 => (zl 6, oright 2)
  | 3 => (match v with
           | 0 | 2 => zl 7
           | 1 | 4 => zl 15
           | _ => zl 9, zr 4)
  | 4 => (ol 0, oright 4)
  | 5 => (ol 11, ol 5)
  | 6 => (ol 12, ol 1)
  | 7 => (match v with
           | 1 | 4 => zr 9
           | 5 => zr 12
           | _ => zr 15, oright 7)
  | 8 => (zr 14, oright 8)
  | 9 => match v with
         | 0 => (zr 3, ol 6)
         | 1 | 4 => (zr 3, alt)
         | 2 => (zr 3, none)
         | _ => (zr 9, zr 4)
  | 10 => (zr 2, ol 4)
  | 11 => (zr 8, zr 7)
  | 12 => match v with
          | 0 => (oright 9, none)
          | 4 => (oright 15, none)
          | 5 => (oright 15, alt)
          | _ => (oright 12, ol 6)
  | 13 => (oright 13, oright 2)
  | 14 => (zr 13, zr 10)
  | _ => match v with
         | 0 | 2 => (zr 9, alt)
         | 1 => (zr 7, none)
         | 3 => (none, alt)
         | 4 => (zr 7, ol 6)
         | _ => (none, ol 6)

def stopTime (i : Fin 24) : Option ℕ :=
  match i.val % 12 with
  | 2 => some 237
  | 4 | 5 => some 208
  | 6 | 7 => some 203
  | 8 => some 444
  | 10 | 11 => some 204
  | _ => none

def onset (i : Fin 24) : ℕ :=
  match i.val % 12 with
  | 0 => 557
  | 1 => 336
  | _ => 244

def debris (i : Fin 24) : Bits :=
  match i.val % 12 with
  | 0 => [false,false,false,true,false,true,true,true,true,false]
  | 1 => [false,true,false,false,true,false,true,false,false]
  | _ => [true,false,false,false,false,true,false,false,false]

def sweep (tail : Bits) : Tape 16 := ⟨4, zero 3 tail, false, []⟩

def check (i : Fin 24) : Bool :=
  match stopTime i with
  | some t =>
    match iterate (machine i) (vacant 6) t with
    | some y => (finiteStep (machine i) y).isNone
    | none => false
  | none => decide (iterate (machine i) (vacant 6) (onset i) = some (sweep (debris i)))

theorem checked : ∀ i : Fin 24, check i = true := by decide +kernel

def localRules (M : Machine 16) (a b : Fin 16) : Prop :=
  act M 4 false = ol 0 ∧ act M 0 false = zl 3 ∧ act M 3 false = zl a ∧
  act M a false = zr b ∧ act M b false = zr 9 ∧ act M 9 false = zr 3 ∧
  act M 3 true = zr 4

instance (M : Machine 16) (a b : Fin 16) : Decidable (localRules M a b) := by
  unfold localRules
  infer_instance

theorem routes : ∀ i : Fin 24, stopTime i = none →
    localRules (machine i) 7 15 ∨ localRules (machine i) 15 7 := by decide +kernel

theorem seven {M : Machine 16} {a b : Fin 16} (h : localRules M a b) (l : Bits) :
    Go M 7 (sweep l) (sweep (false :: l)) := by
  obtain ⟨e, x, d, p, q, j, f⟩ := h
  have h1 := Go.stepL e (zero 3 l) []
  have h2 := Go.stepL x (zero 2 l) [true]
  have h3 := Go.stepL d (zero 1 l) [false,true]
  have h4 := Go.stepR p l [false,false,true]
  have h5 := Go.stepR q (zero 1 l) [false,true]
  have h6 := Go.stepR j (zero 2 l) [true]
  have h7 := Go.stepR f (zero 3 l) []
  exact (((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7

theorem drift {i : Fin 24} (h : stopTime i = none) (n : ℕ) :
    run (machine i) (blank 6) (onset i + 7*n) =
      some (view (sweep (zero n (debris i)))) := by
  rw [← view_vacant]
  apply iterate_sound
  change Go _ _ _ _
  induction n with
  | zero =>
    have base := checked i
    unfold check at base
    rw [h] at base
    change decide (iterate (machine i) (vacant 6) (onset i) = some (sweep (debris i))) = true at base
    rw [decide_eq_true_eq] at base
    exact base
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    rcases routes i h with h' | h'
    · exact ih.plus (seven h' _)
    · exact ih.plus (seven h' _)

def HaltAt (M : Machine 16) (t : ℕ) : Prop :=
  ∃ x, run M (blank 6) t = some x ∧ step M x = none

theorem finish {i : Fin 24} {t : ℕ} (h : stopTime i = some t) : HaltAt (machine i) t := by
  have v := checked i
  simp only [check, h] at v
  cases r : iterate (machine i) (vacant 6) t with
  | none => rw [r] at v; contradiction
  | some y =>
    rw [r] at v
    have p : finiteStep (machine i) y = none := Option.isNone_iff_eq_none.mp v
    have q : act (machine i) y.s y.here = none := Option.map_eq_none_iff.mp p
    refine ⟨view y, ?_, ?_⟩
    · rw [← view_vacant]
      exact iterate_sound r
    · change (act (machine i) y.s y.here).map _ = none
      rw [q]
      rfl

theorem gone {M : Machine 16} {t u : ℕ} (h : HaltAt M t) (lt : t < u) :
    run M (blank 6) u = none := by
  obtain ⟨x,hx,hs⟩ := h
  have first : run M (blank 6) (t+1) = none := by
    change (run M (blank 6) t).bind _ = _
    rw [hx]
    exact hs
  rw [show u = (t+1) + (u-(t+1)) by omega, run_add,first]
  rfl

theorem exactStop (i : Fin 24) (t : ℕ) : HaltAt (machine i) t ↔ stopTime i = some t := by
  refine ⟨fun h => ?_, finish⟩
  cases e : stopTime i with
  | none =>
    have f := drift e (t+1)
    rw [gone (u := onset i + 7*(t+1)) h (by omega)] at f
    contradiction
  | some u =>
    have hu := finish e
    obtain ⟨x,hx,_⟩ := h
    rcases Nat.lt_trichotomy t u with lt|eq|gt
    · have g := gone (M := machine i) (u := u) ⟨x,hx,by assumption⟩ lt
      obtain ⟨y,hy,_⟩ := hu
      rw [g] at hy
      contradiction
    · rw [eq]
    · rw [gone hu gt] at hx
      contradiction

end TM17.Prefix203
#print axioms TM17.Prefix203.exactStop
#print axioms TM17.Prefix203.drift
