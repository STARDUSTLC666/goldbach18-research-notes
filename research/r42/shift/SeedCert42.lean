import SeedMap42
/-! A positive certificate consists of a trace with a witnessed mismatch
at every step, ending in a missing action or a ray on fresh blanks.
Exhausting fuel never proves an exclusion. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Goldbach18.Mirror41.Shift.Seed42
open Trace
variable {k : ℕ} {M : Machine k} (s : Shift M)

def encode (x : Tape 19) : Config k :=
  box (s.role42 x.s) x.left x.here x.right

def cross (x : Tape 19) (m : Move 19) : Tape 19 :=
  if m.2.1 then
    ⟨m.2.2,push m.1 x.left,x.right[0]?.getD false,x.right.tail⟩
  else
    ⟨m.2.2,x.left.tail,x.left[0]?.getD false,push m.1 x.right⟩

def mismatch (a : Bool) (r : Bits) : Bool :=
  !(a && r[3]?.getD false && r[5]?.getD false)

def escape (q : Fin 19) (l : Bits) (a : Bool) (r : Bits) (d : Bool) (t : Fin 19) : Bool :=
  !a && if d then r.isEmpty && decide (t = q)
    else l.isEmpty && (decide (t = q) || decide (t = 16) || decide (t = 17))

def cert (T : Machine 19) : ℕ → Tape 19 → Bool
  | 0, _ => false
  | n+1, x =>
      mismatch x.here x.right &&
      match act T x.s x.here with
      | none => !x.here
      | some m => escape x.s x.left x.here x.right m.2.1 m.2.2 || cert T n (cross x m)

variable {q t : Fin 19} {l r : Bits} {a b d : Bool}

theorem escape_sound (hw : s.leftVW s.w)
    (h : act M (s.role42 q) a = some (b,d,s.role42 t))
    (e : escape q l a r d t = true) : Lost s (box (s.role42 q) l a r) := by
  cases d with
  | true =>
    simp [escape] at e
    rcases e with ⟨rfl,rfl,rfl⟩
    exact ray s h l
  | false =>
    simp [escape] at e
    rcases e with ⟨rfl,rfl,(rfl|rfl)|rfl⟩
    · exact ray s h r
    · apply left s h _ _ 0 (by change false ≠ true; decide)
      exact vw_miss s hw (q := s.v) (by simp) (push b r)
    · apply left s h _ _ 0 (by change false ≠ true; decide)
      exact vw_miss s hw (q := s.w) (by simp) (push b r)

theorem mismatch_sound (q : Fin k) (l : Bits) (h : mismatch a r = true) :
    ∃ i : ℤ, (box q l a r).2 i ≠ (Goal s).2 i := by
  by_contra! same
  have h0 : a = true := same 0
  have h4 : r[3]?.getD false = true := same 4
  have h6 : r[5]?.getD false = true := same 6
  simp [mismatch,h0,h4,h6] at h

theorem cert_sound {T : Machine 19} (f : s.models42 T) (hw : s.leftVW s.w)
    {n : ℕ} {x : Tape 19} (c : cert T n x = true) : Lost s (encode s x) := by
  induction n generalizing x with
  | zero => contradiction
  | succ n ih =>
    rcases x with ⟨q,l,a,r⟩
    rw [cert,Bool.and_eq_true] at c
    obtain ⟨m,c⟩ := c
    change mismatch a r = true at m
    have h := f q a
    cases e : act T q a with
    | none =>
      rw [e] at h
      simp [e] at c
      subst a
      exact stuck s h l r
    | some y =>
      rcases y with ⟨b,d,t⟩
      rw [e] at h
      change act M (s.role42 q) a = some (b,d,s.role42 t) at h
      simp only [e,Bool.or_eq_true] at c
      rcases c with esc|later
      · exact escape_sound s hw h esc
      obtain ⟨i,hi⟩ := mismatch_sound s (s.role42 q) l m
      cases d with
      | false => exact left s h l r i hi (ih later)
      | true => exact right s h l r i hi (ih later)

def start (q : Fin 19) (rightSeed : Bool) : Tape 19 :=
  if rightSeed then ⟨q,[],false,[true]⟩ else ⟨q,[true],false,[]⟩

def allowed (i j : Bool) (q : Fin 19) (d : Bool) :=
  !i && !j && decide (q = 5) && d

def test (i j : Bool) (r : Fin 4) (q : Fin 19) (d : Bool) :=
  allowed i j q d || cert (machine i j r) 90 (start q d)

end Goldbach18.Mirror41.Shift.Seed42
#print axioms Goldbach18.Mirror41.Shift.Seed42.escape_sound
#print axioms Goldbach18.Mirror41.Shift.Seed42.cert_sound
