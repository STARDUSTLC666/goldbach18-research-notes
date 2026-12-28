import FourStarts
/-!
A finite piece of a tape can carry an arbitrary suffix on one chosen side.
Reject each simulated move that would cross into this suffix. A successful
return to the piece then certifies unbounded execution with growing tails.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Recover.Stride
open Fold.Clock (Pays)

def attach (d : Bool) (x : Tape 17) (w : Bits) : Tape 17 :=
  if d then {x with left:=x.left ++ w} else {x with right:=x.right ++ w}

def trim (d : Bool) (p : ℕ) (x : Tape 17) : Tape 17 :=
  if d then {x with left:=x.left.take p} else {x with right:=x.right.take p}

def rest (d : Bool) (p : ℕ) (x : Tape 17) : Bits :=
  if d then x.left.drop p else x.right.drop p

theorem restoreSide (d : Bool) (p : ℕ) (x : Tape 17) :
    attach d (trim d p x) (rest d p x)=x := by
  cases d <;> simp [attach,trim,rest]

theorem attachTwice (d : Bool) (x : Tape 17) (u v : Bits) :
    attach d (attach d x u) v=attach d x (u++v) := by
  cases d <;> simp [attach]

def allowed (d : Bool) (x : Tape 17) (m : Move 17) :=
  m.2.1 == d || !(if d then x.left else x.right).isEmpty

def safeStep (M : Machine 17) (d : Bool) (x : Tape 17) :=
  (act M x.s x.here).bind fun m =>
    if allowed d x m then some (moveTape x m) else none

variable {M : Machine 17} {d : Bool} {x y : Tape 17} {t : ℕ}

theorem safeMove (m : Move 17) (g : allowed d x m=true) (v : Bits) :
    moveTape (attach d x v) m = attach d (moveTape x m) v := by
  obtain ⟨w,r,u⟩ := m
  obtain ⟨s,l,b,a⟩ := x
  cases d <;> cases r
  · rfl
  · cases a <;> first | rfl | contradiction
  · cases l <;> first | rfl | contradiction
  rfl

theorem safeOne (g : safeStep M d x=some y) (v : Bits) :
    finiteStep M (attach d x v)=some (attach d y v) := by
  obtain ⟨m,a,e⟩ := Option.bind_eq_some_iff.mp g
  split at e
  · rename_i ok
    obtain rfl := Option.some.inj e
    change (act M (attach d x v).s (attach d x v).here).map _=_
    have hs : (attach d x v).s=x.s := by cases d <;> rfl
    have hb : (attach d x v).here=x.here := by cases d <;> rfl
    rw [hs,hb,a,Option.map_some,safeMove _ ok]
  contradiction

def safe (M : Machine 17) (d : Bool) (x : Tape 17) : ℕ → Option (Tape 17)
  | 0 => some x
  | n+1 => (safe M d x n).bind (safeStep M d)

theorem guarded (g : safe M d x t=some y) (v : Bits) :
    Go M t (attach d x v) (attach d y v) := by
  induction t generalizing y with
  | zero =>
    obtain rfl := Option.some.inj g
    exact Go.refl _ _
  | succ n ih =>
    obtain ⟨z,a,b⟩ := Option.bind_eq_some_iff.mp g
    exact (ih a).plus (show Go _ 1 _ _ from safeOne b v)

def ray (M : Machine 17) (s : Fin 17) (a k p : ℕ) (d : Bool) : Bool :=
  match iterate M (vacant s) a with
  | none => false
  | some z =>
    match safe M d (trim d p z) (k+1) with
    | none => false
    | some y => decide (trim d p y=trim d p z)

theorem infinite {s : Fin 17} {a k p : ℕ} (h : ray M s a k p d=true) (t : ℕ) :
    ¬Rows.HaltAt M (blank s) t := by
  unfold ray at h
  cases e : iterate M (vacant s) a with
  | none => rw [e] at h; contradiction
  | some z =>
    rw [e] at h
    dsimp only at h
    cases g : safe M d (trim d p z) (k+1) with
    | none => rw [g] at h; contradiction
    | some y =>
      rw [g] at h
      have eq : trim d p y=trim d p z := of_decide_eq_true h
      have paths (i : ℕ) : ∃ j v, i≤j ∧ Go M j (vacant s) (attach d (trim d p z) v) := by
        induction i with
        | zero => exact ⟨a,rest d p z,by omega,by rwa [restoreSide]⟩
        | succ i ih =>
          obtain ⟨j,v,le,f⟩ := ih
          have endPath := f.plus (guarded g v)
          have link : y=attach d (trim d p z) (rest d p y) := by
            rw [←eq,restoreSide]
          conv at endPath => rhs; arg 2; rw [link]
          rw [attachTwice] at endPath
          exact ⟨_,_,by omega,endPath⟩
      obtain ⟨j,v,le,f⟩ := paths (t+1)
      have b := iterate_sound f
      rw [view_vacant] at b
      rintro ⟨z,hz,hf⟩
      have dead : run M (blank s) (t+1)=none := by
        change (run M (blank s) t).bind _=none
        rw [hz,Option.bind_some,hf]
      rw [show j=t+1+(j-(t+1)) by omega,run_add,dead] at b
      contradiction

theorem unpaid {s : Fin 17} {n a k p : ℕ} (h : ray M s a k p d=true) :
    ¬Pays (Label.number M s) n := by
  rintro ⟨t,g,_⟩
  exact infinite h t ((Label.halted _ _ _).mp g)

def brief (M : Machine 17) (s : Fin 17) (a : ℕ) : Bool :=
  match iterate M (vacant s) a with
  | none => false
  | some z => decide (a<4094 ∧ act M z.s z.here=none)

theorem premature {s : Fin 17} {n a : ℕ} (bad : Rows.Bad n) (h : brief M s a=true) :
    ¬Pays (Label.number M s) n := by
  unfold brief at h
  cases e : iterate M (vacant s) a with
  | none => rw [e] at h; contradiction
  | some z =>
    rw [e] at h
    obtain ⟨u,b⟩ : a<4094 ∧ act M z.s z.here=none := of_decide_eq_true h
    have stop : Rows.HaltAt M (blank s) a := by
      refine ⟨view z,by rw [←view_vacant];exact iterate_sound e,?_⟩
      exact Option.map_eq_none_iff.mpr b
    rintro ⟨t,g,l⟩
    have := Fold.Clock.unique g ((Label.halted _ _ _).mpr stop)
    exact Fold.shortRange (by omega) bad

end TM17.Recover.Stride
#print axioms TM17.Recover.Stride.infinite
#print axioms TM17.Recover.Stride.premature
