import OrbitBase
/-! Discard the half-tape behind the head. Verify one block without
reading that half. If the state, scanned bit and forward half-tape
recur, the block is valid for every possible discarded half. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
namespace TM17.OrbitCheck

def same : Bits → Bits → Bool
  | [],r => r.all (· == false)
  | l,[] => l.all (· == false)
  | b::l,c::r => (b==c) && same l r

def rear (d : Bool) (x : Cell) := if d then x.left else x.right
def ahead (d : Bool) (x : Cell) := if d then x.right else x.left
def attach (d : Bool) (x : Cell) (l : Bits) : Cell :=
  if d then {x with left:=x.left++l} else {x with right:=x.right++l}
def cut (d : Bool) (x : Cell) : Cell :=
  if d then {x with left:=[]} else {x with right:=[]}

def safe (d : Bool) (x : Cell) (u : Action) :=
  u.2.1 == d || !(rear d x).isEmpty

def walk (p : Plan) (d : Bool) : ℕ → Cell → Option Cell
  | 0,x => some x
  | i+1,x =>
    if pos x=2 then none else
    match p x.s x.here with
    | none => none
    | some u => if safe d x u then walk p d i (moveTape x u) else none

def repeats (p : Plan) (d : Bool) (k : ℕ) (x : Cell) : Bool :=
  match walk p d (k+1) (cut d x) with
  | none => false
  | some y => x.s==y.s && x.here==y.here && same (ahead d x) (ahead d y)

def escape (p : Plan) (d : Bool) (k : ℕ) : ℕ → Cell → Bool
  | 0,x => repeats p d k x
  | i+1,x =>
    if pos x=2 then false else
    match p x.s x.here with
    | none => false
    | some u => escape p d k i (moveTape x u)

variable {m : Machine 17} {p : Plan} {x y : Cell} {u : Action} {d : Bool} {k t i : ℕ}

theorem allEmpty {l : Bits} (h : l.all (· == false)=true) : AllZero l := by
  induction l with
  | nil => exact allZero_nil
  | cons b l ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    exact h.1.symm ▸ allZero_cons (ih h.2)

theorem sameBits {l r : Bits} (h : same l r=true) (j : ℕ) :
    l[j]?.getD false = r[j]?.getD false := by
  induction l generalizing r j with
  | nil =>
    rw [same] at h
    exact (allEmpty h j).symm
  | cons b l ih =>
    cases r with
    | nil =>
      change (b::l).all (· == false)=true at h
      exact allEmpty h j
    | cons c r =>
      rw [same,Bool.and_eq_true,beq_iff_eq] at h
      cases j with
      | zero => exact h.1
      | succ j => exact ih h.2 j

theorem extendView (s : x.s=y.s) (b : x.here=y.here)
    (w : same (ahead d x) (ahead d y)=true) (l : Bits) :
    view (attach d y l) = view (attach d (cut d x) (rear d y++l)) := by
  cases d
  · refine Prod.ext s.symm ?_
    funext i
    cases i with
    | ofNat j => cases j; exact b.symm; rfl
    | negSucc j => exact (sameBits w j).symm
  · refine Prod.ext s.symm ?_
    funext i
    cases i with
    | ofNat j => cases j with
      | zero => exact b.symm
      | succ j => exact (sameBits w j).symm
    | negSucc j => rfl

theorem safeMove (h : safe d x u=true) (l : Bits) :
    moveTape (attach d x l) u=attach d (moveTape x u) l := by
  obtain ⟨s,a,b,c⟩ := x
  obtain ⟨w,r,q⟩ := u
  cases d <;> cases r
  · rfl
  · cases c <;> first | rfl | contradiction
  · cases a <;> first | rfl | contradiction
  · rfl

theorem shorten (a : act m x.s x.here=some u) (no : pos x≠2)
    (h : Hit m t (view x)) : ∃ j, j+1=t ∧ Hit m j (view (moveTape x u)) := by
  obtain ⟨z,r,b⟩ := h
  cases t with
  | zero =>
    change some (view x)=some z at r
    cases r
    exact (no (seen.mp b)).elim
  | succ t =>
    rw [oneMore,a,Option.bind_some] at r
    exact ⟨t,rfl,z,r,b⟩

theorem block (o : Completes m p) (g : walk p d k x=some y) (l : Bits)
    (h : Hit m t (view (attach d x l))) :
    ∃ j, j+k=t ∧ Hit m j (view (attach d y l)) := by
  induction k generalizing x t with
  | zero =>
    rw [walk] at g
    cases g
    exact ⟨t,rfl,h⟩
  | succ k ih =>
    rw [walk] at g
    split at g
    · contradiction
    rename_i no
    cases a : p x.s x.here with
    | none => rw [a] at g; contradiction
    | some u =>
      rw [a] at g
      dsimp only at g
      split at g
      · rename_i ok
        have f : act m (attach d x l).s (attach d x l).here=some u := by
          cases d <;> exact o _ _ _ a
        have b : pos (attach d x l)≠2 := by cases d <;> exact no
        obtain ⟨j,e,r⟩ := shorten f b h
        rw [safeMove ok l] at r
        obtain ⟨v,z,w⟩ := ih g r
        exact ⟨v,by omega,w⟩
      · contradiction

theorem repeatForever (o : Completes m p) (g : repeats p d k x=true) :
    ¬ Hit m t (view x) := by
  unfold repeats at g
  split at g
  · contradiction
  rename_i y eq
  simp only [Bool.and_eq_true,beq_iff_eq] at g
  have no (l : Bits) (j : ℕ) : ¬Hit m j (view (attach d (cut d x) l)) := by
    induction j using Nat.strong_induction_on generalizing l with
    | ind j ih =>
      intro h
      obtain ⟨v,e,r⟩ := block o eq l h
      rw [extendView g.1.1 g.1.2 g.2 l] at r
      exact ih v (by omega) _ r
  have init : attach d (cut d x) (rear d x)=x := by cases d <;> rfl
  exact init ▸ no (rear d x) t

theorem noHit (o : Completes m p) (g : escape p d k i x=true) : ¬Hit m t (view x) := by
  induction i generalizing x t with
  | zero => rw [escape] at g; exact repeatForever o g
  | succ i ih =>
    rw [escape] at g
    split at g
    · contradiction
    rename_i no
    cases a : p x.s x.here with
    | none => rw [a] at g; contradiction
    | some u =>
      rw [a] at g
      intro h
      obtain ⟨j,_,r⟩ := shorten (o _ _ _ a) no h
      exact ih g r

end TM17.OrbitCheck
#print axioms TM17.OrbitCheck.noHit
