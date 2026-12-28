import Cuts64
/-! A sparse certificate can constrain any subset of the five slots.
An R0 wildcard removes all 73 digits on each matching GKLM row. -/
set_option autoImplicit false
set_option maxHeartbeats 4700000
namespace Goldbach18.RMask64
open Cross49 Masks61 Cuts64

abbrev Row := Digit × Digit × Digit × Digit

structure Cube where
  g : Option Digit
  k : Option Digit
  l : Option Digit
  m : Option Digit
  r : Option Digit

abbrev Record := Cube × Trace
abbrev Log := List Record

def row (w : Word) : Row := (w 12,w 20,w 22,w 24)

def peg (i : Slot) (a : Option Digit) : Pin := a.map (i,·)

def fix (s : Start) (x : Cube) : Plan :=
  pin (pin (pin (pin (pin (plan s true true) (peg 12 x.g))
    (peg 20 x.k)) (peg 22 x.l)) (peg 24 x.m)) (peg 34 x.r)

def accepts (a : Option Digit) (k : Digit) : Bool :=
  match a with
  | none => true
  | some v => decide (v=k)

def full : ℕ := 2^73-1

def column (a : Option Digit) : ℕ :=
  match a with
  | none => full
  | some v => 2^v.val

def mask (x : Cube) (t : Row) : ℕ :=
  if accepts x.g t.1 && accepts x.k t.2.1 && accepts x.l t.2.2.1 && accepts x.m t.2.2.2
  then column x.r else 0

def verify (s : Start) (d : Record) := check (fix s d.1) d.2
def audit (s : Start) (D : Log) := D.all (verify s)

def removed (D : Log) (t : Row) : ℕ :=
  D.foldr (fun d n => mask d.1 t ||| n) 0

def remaining (D : Log) (t : Row) : ℕ := full ^^^ removed D t

variable {s : Start} {w : Word} {z : Fin 18} {x : Cube} {d : Record} {D E : Log}

lemma whole (v : Digit) : full.testBit v.val = true := by
  rw [full,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true v.isLt

lemma atColumn (a : Option Digit) (v : Digit) :
    (column a).testBit v.val = accepts a v := by
  cases a with
  | none => exact whole v
  | some u =>
    rw [column,Nat.testBit_two_pow,accepts]
    simp [Fin.ext_iff]

lemma matched {a : Option Digit} {i : Slot} (h : accepts a (w i)=true) : Holds w (peg i a) := by
  cases a with
  | none => trivial
  | some v => exact (of_decide_eq_true h : v=w i).symm

lemma member (h : w ∈ space (plan s true true))
    (hit : (mask x (row w)).testBit (w 34).val=true) : w ∈ space (fix s x) := by
  unfold mask row at hit
  split at hit
  next g =>
    simp only [Bool.and_eq_true] at g
    rw [atColumn] at hit
    exact addPin
      (addPin (addPin (addPin (addPin h (matched g.1.1.1)) (matched g.1.1.2))
        (matched g.1.2)) (matched g.2)) (matched hit)
  rw [Nat.zero_testBit] at hit
  contradiction

theorem single (ok : verify s d=true) (h : w ∈ space (plan s true true))
    (v : Valid (machine w) 14 z) : (mask d.1 (row w)).testBit (w 34).val=false := by
  cases e : (mask d.1 (row w)).testBit (w 34).val
  · rfl
  exact False.elim (Cuts64.sound (member h e) d.2 ok v)

theorem union (ok : audit s D=true) (h : w ∈ space (plan s true true))
    (v : Valid (machine w) 14 z) : (removed D (row w)).testBit (w 34).val=false := by
  induction D with
  | nil => exact Nat.zero_testBit _
  | cons d D ih =>
    change (verify s d && audit s D)=true at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    change (mask d.1 (row w) ||| removed D (row w)).testBit _=_
    rw [Nat.testBit_or,single a h v,ih b]
    rfl

theorem sound (ok : audit s D=true) (h : w ∈ space (plan s true true))
    (v : Valid (machine w) 14 z) : (remaining D (row w)).testBit (w 34).val=true := by
  rw [remaining,Nat.testBit_xor,whole,union ok h v]
  rfl

theorem closed (ok : audit s D=true) (h : w ∈ space (plan s true true))
    (cut : removed D (row w)=full) : ¬Valid (machine w) 14 z := by
  intro v
  have b := union ok h v
  rw [cut,whole] at b
  contradiction

theorem append (a : audit s D=true) (b : audit s E=true) : audit s (D++E)=true := by
  simpa only [audit,List.all_append,Bool.and_eq_true] using And.intro a b

lemma join (D E : Log) (t : Row) : removed (D++E) t = removed D t ||| removed E t := by
  induction D with
  | nil => simp [removed]
  | cons d D ih =>
    change mask d.1 t ||| removed (D++E) t = mask d.1 t ||| removed D t ||| removed E t
    rw [ih,Nat.or_assoc]

end Goldbach18.RMask64
#print axioms Goldbach18.RMask64.single
#print axioms Goldbach18.RMask64.union
#print axioms Goldbach18.RMask64.sound
#print axioms Goldbach18.RMask64.closed
#print axioms Goldbach18.RMask64.append
#print axioms Goldbach18.RMask64.join
