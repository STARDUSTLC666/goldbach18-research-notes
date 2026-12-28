import Check62
/-! A finite known region with a single arbitrary suffix.
A guarded run can never read or enter that suffix. The opposite
half-tape may contain any finite string followed by blank cells. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 7000
namespace Goldbach18.Drift64
open Patch60 Seed54

variable {r k j : ℕ} {A : Machine r} {d : Bool} {x y : Tape r}

/-- The direction d points away from the unspecified suffix. -/
def known (d : Bool) (x : Tape r) : Bits :=
  if d then x.left else x.right

def attach (d : Bool) (x : Tape r) (u : Bits) : Tape r :=
  if d then {x with left:=x.left ++ u} else {x with right:=x.right ++ u}

def clip (d : Bool) (j : ℕ) (x : Tape r) : Tape r :=
  if d then ⟨x.s,x.left.take j,x.here,trim x.right⟩
  else ⟨x.s,trim x.left,x.here,x.right.take j⟩

def guard (A : Machine r) (d : Bool) (x : Tape r) : Option (Tape r) :=
  (act A x.s x.here).bind fun a =>
    if a.2.1=d ∨ known d x ≠ [] then some (moveTape x a) else none

def replay (A : Machine r) (d : Bool) (x : Tape r) (k : ℕ) : Option (Tape r) :=
  Nat.rec (motive:=fun _ => Option (Tape r)) (some x)
    (fun _ prev => prev.bind (guard A d)) k

lemma step_attach (h : guard A d x=some y) (u : Bits) :
    finiteStep A (attach d x u) = some (attach d y u) := by
  obtain ⟨a,f,e⟩ := Option.bind_eq_some_iff.mp h
  have t : finiteStep A (attach d x u) =
      (act A x.s x.here).map (moveTape (attach d x u)) := by
    cases d <;> rfl
  rw [t,f]
  split at e
  next w =>
    cases e
    obtain ⟨s,l,b,v⟩ := x
    obtain ⟨c,m,o⟩ := a
    cases d <;> cases m
    · rfl
    · cases v <;> first | rfl | simp [known] at w
    · cases l <;> first | rfl | simp [known] at w
    rfl
  contradiction

theorem unrestricted (h : replay A d x k=some y) (u : Bits) :
    iterate A (attach d x u) k = some (attach d y u) := by
  induction k generalizing y with
  | zero => cases h; rfl
  | succ k ih =>
    change (replay A d x k).bind (guard A d)=some y at h
    obtain ⟨z,a,b⟩ := Option.bind_eq_some_iff.mp h
    change (iterate A (attach d x u) k).bind (finiteStep A)=_
    rw [ih a]
    exact step_attach b u

lemma rejoin (d : Bool) (j : ℕ) (x : Tape r) (u : Bits) :
    view (attach d (clip d j x) ((known d x).drop j ++ u)) =
      view (attach d x u) := by
  cases d
  · simp only [attach,clip,known,Bool.false_eq_true,ite_false,
      ←List.append_assoc,List.take_append_drop]
    refine Prod.ext rfl ?_
    funext i
    cases i with
    | negSucc n => exact consult _ _
    | ofNat n => cases n <;> rfl
  simp only [attach,clip,known,ite_true,←List.append_assoc,List.take_append_drop]
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc n => rfl
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => exact consult _ _

lemma trim_blank (l : Bits) (j : ℕ) :
    trim (l ++ List.replicate j false) = trim l := by
  induction l with
  | nil =>
    simp only [List.nil_append]
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [List.replicate_succ,trim.eq_2,ih]
      rfl
  | cons a l ih =>
    rw [List.cons_append,trim,ih]
    exact (trim.eq_2 _ _).symm

lemma pad (d : Bool) (j : ℕ) (x : Tape r) :
    view (attach d x (List.replicate j false)) = view x := by
  rw [←view_trim (attach d x _),←view_trim x]
  cases d <;> simp [canonical,attach,trim_blank]

lemma initial (d : Bool) (j : ℕ) (x : Tape r) :
    ∃ u, view x = view (attach d (clip d j (attach d x (List.replicate j false))) u) := by
  let y := attach d x (List.replicate j false)
  refine ⟨(known d y).drop j ++ [],?_⟩
  rw [rejoin]
  have e : attach d y []=y := by cases d <;> simp [attach]
  rw [e]
  exact (pad d j x).symm

end Goldbach18.Drift64
#print axioms Goldbach18.Drift64.step_attach
#print axioms Goldbach18.Drift64.unrestricted
#print axioms Goldbach18.Drift64.rejoin
#print axioms Goldbach18.Drift64.initial
