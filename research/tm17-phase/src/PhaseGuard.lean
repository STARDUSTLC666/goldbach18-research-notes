import PhaseFour
/-! Arbitrary residue remains visible between growth epochs.
Use this to compare infinite tapes, even after leaving the original
finite interval. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace TM17.Phase.Guard
open Shift Four

variable {k : ℕ} {m : Machine k} {x y : Tape k} {t : ℕ}

def addLeft (x : Tape k) (l : Bits) := {x with left := x.left ++ l}

theorem move (x : Tape k) (a : Move k) (e : span x = span (moveTape x a)) (l : Bits) :
    moveTape (addLeft x l) a = addLeft (moveTape x a) l := by
  rcases x with ⟨s,u,b,v⟩
  rcases a with ⟨w,d,q⟩
  cases d
  · cases u
    · simp [span,moveTape] at e
    rfl
  rfl

theorem prefixLift (g : Go m t x y) (e : span x = span y)
    (l : Bits) (i : ℕ) (h : i≤t) :
    ∃ z, Go m i (addLeft x l) (addLeft z l) := by
  induction i generalizing t x with
  | zero => exact ⟨_,Go.refl _ _⟩
  | succ i ih =>
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨u,b,r⟩ := dropStep g
      have a := fit (show Go m 1 x u from b)
      have c := fit r
      obtain ⟨z,v⟩ := ih r (by omega) (by omega)
      have w : Go m 1 (addLeft x l) (addLeft u l) := by
        unfold finiteStep at b
        obtain ⟨op,eq,rfl⟩ := Option.map_eq_some_iff.mp b
        change (act m x.s x.here).map (moveTape (addLeft x l))=_
        change act m x.s x.here=_ at eq
        rw [eq,Option.map_some,move x op (by omega)]
      exact ⟨z,(w.plus v).time (by omega)⟩

theorem number (n : ℕ) (l : Bits) : (one n l).length = n+l.length := by
  induction n with
  | zero => simp [one,rep]
  | succ n ih =>
    change (true::one n l).length=_
    rw [List.length_cons,ih]
    omega

theorem fixed (p : ℕ) :
    span (state p [] [false,false]) = span (state (p+2) [] []) := by
  change (one (p+1) [false]).length+4+4=(one (p+2+1) [false]).length+4+2
  rw [number,number]
  omega

theorem appendOnes (n : ℕ) (u l : Bits) : one n (u++l) = one n u ++ l := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons true) ih

theorem extend (p : ℕ) (l : Bits) :
    state p l [false,false] = addLeft (state p [] [false,false]) l := by
  have h : one (p+1) (false::l) = one (p+1) [false] ++ l :=
    appendOnes (p+1) [false] l
  unfold state
  rw [h]
  rfl

theorem retained (v : Free) (p : ℕ) (l : Bits) (i : ℕ) :
    ∃ z, run (table v) (epoch p l) i=some (view (addLeft z l)) := by
  induction i using Nat.strong_induction_on generalizing p with
  | ind i ih =>
    rw [pad]
    by_cases done : i≤cost p
    · obtain ⟨z,g⟩ := prefixLift (grow v p [] []) (fixed p) l i done
      rw [extend]
      exact ⟨z,iterate_sound g⟩
    have pos : 0<cost p := by unfold cost;omega
    obtain ⟨z,g⟩ := ih (i-cost p) (by omega) (p+2)
    refine ⟨z,?_⟩
    rw [show i=cost p+(i-cost p) by omega,run_add,iterate_sound (grow v p l []),Option.bind_some]
    exact g

def target := view (point 8 4 [] [])
theorem excludes (z : Tape 17) : view (addLeft z residue) ≠ target := by
  intro h
  have mark : (view (addLeft z residue)).2 (.negSucc (z.left.length+7))=true := by
    change (z.left++residue)[z.left.length+7]?.getD false=true
    rw [List.getElem?_append_right (by omega),show z.left.length+7-z.left.length=7 by omega]
    rfl
  by_cases e : z.left.length≤1
  · have a : (view (addLeft z residue)).2 (.negSucc z.left.length)=true := by
      change (z.left++residue)[z.left.length]?.getD false=true
      rw [List.getElem?_append_right (by omega),Nat.sub_self]
      rfl
    rw [h] at a
    rcases show z.left.length=0 ∨ z.left.length=1 by omega with j|j <;> rw [j] at a <;> contradiction
  rw [h] at mark
  obtain ⟨b,q⟩ : ∃ b,z.left.length+7=b+9 := ⟨z.left.length-2,by omega⟩
  rw [q] at mark
  change [false,false][b]?.getD false=true at mark
  rw [show [false,false][b]?.getD false=false from allZero_zero 2 allZero_nil b] at mark
  contradiction

theorem after (v : Free) (t : ℕ) :
    run (table v) (epoch 5 residue) t ≠ some target := by
  obtain ⟨z,g⟩ := retained v 5 residue t
  rw [g]
  exact fun h => excludes z (Option.some.inj h)
end TM17.Phase.Guard
#print axioms TM17.Phase.Guard.retained
#print axioms TM17.Phase.Guard.after
