import Sets66
/-! For a fixed choice of the first two switches, bit 73*l + m
represents the assignment L0=l, M0=m. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Goldbach18.Sets66
open Cross49 Masks61 RMask64

def pos (l m : Digit) := 73*l.val + m.val
def bitsOf {α : Type} (L : List α) (f : α → ℕ) := L.foldr (fun x t => f x ||| t) 0

lemma hit {α : Type} {L : List α} {f : α → ℕ} {i : ℕ} :
    (bitsOf L f).testBit i=true ↔ ∃ x ∈ L, (f x).testBit i=true := by
  induction L with
  | nil => simp [bitsOf]
  | cons x L ih =>
    change (f x ||| bitsOf L f).testBit i=true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih]
    simp

def push (l : Digit) (v : ℕ) := v <<< (73*l.val)
def band (a b : Option Digit) :=
  match a with
  | some i => push i (column b)
  | none => bitsOf (List.finRange 73) (fun l => push l (column b))

lemma sameBit (l m : Digit) (v : ℕ) :
    (push l v).testBit (pos l m) = v.testBit m.val := by
  rw [push,pos,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel_left]

lemma within {a : Option Digit} {j : ℕ} (h : (column a).testBit j=true) : j<73 := by
  cases a with
  | none =>
    rw [column,full,Nat.testBit_two_pow_sub_one] at h
    exact of_decide_eq_true h
  | some x =>
    rw [column,Nat.testBit_two_pow] at h
    exact (of_decide_eq_true h : x.val=j) ▸ x.isLt

lemma unique {l m i : Digit} {b : Option Digit}
    (h : (push i (column b)).testBit (pos l m)=true) :
    i=l ∧ accepts b m=true := by
  have e : i=l := by
    rw [push,pos,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    have z := within h.2
    apply Fin.ext
    omega
  subst i
  exact ⟨rfl,by rwa [sameBit,atColumn] at h⟩

lemma matchBand {l m : Digit} {a b : Option Digit}
    (h : (band a b).testBit (pos l m)=true) : accepts a l=true ∧ accepts b m=true := by
  cases a with
  | none =>
    obtain ⟨i,_,x⟩ := hit.mp (show (bitsOf (List.finRange 73)
      (fun i => push i (column b))).testBit (pos l m)=true from h)
    exact ⟨rfl,(unique (i:=i) (l:=l) (m:=m) (b:=b) x).2⟩
  | some i =>
    obtain ⟨rfl,t⟩ := unique (i:=i) (b:=b) (l:=l) (m:=m) h
    exact ⟨by simp [accepts],t⟩

end Goldbach18.Sets66
#print axioms Goldbach18.Sets66.hit
#print axioms Goldbach18.Sets66.sameBit
#print axioms Goldbach18.Sets66.within
#print axioms Goldbach18.Sets66.unique
#print axioms Goldbach18.Sets66.matchBand
