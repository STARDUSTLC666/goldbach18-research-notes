import Counter17
import Counter3
/-! An exact prefix argument for the ordinary branches. At no time
within such a branch can the control trace recognize two primes. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM17.LocalTrace
variable {k : ℕ} {M : Machine k} {x y : Tape k} {n i : ℕ}

def width (x : Tape k) := x.left.length + x.right.length
def extra (x : Tape k) (r : Bits) := {x with right:=x.right++r}

theorem stepSize (h : finiteStep M x = some y) : width x ≤ width y := by
  obtain ⟨⟨b,d,s⟩,_,rfl⟩ := Option.map_eq_some_iff.mp h
  cases d <;> simp [width,moveTape] <;> omega

theorem stepExtend (h : finiteStep M x = some y) (eq : width x = width y) (r : Bits) :
    finiteStep M (extra x r) = some (extra y r) := by
  obtain ⟨⟨b,d,s⟩,a,rfl⟩ := Option.map_eq_some_iff.mp h
  apply Option.map_eq_some_iff.mpr
  refine ⟨(b,d,s),a,?_⟩
  cases d
  · rfl
  · cases e : x.right with
    | nil =>
      simp [width,moveTape,e] at eq
    | cons c cs =>
      simp [extra,moveTape,e]

theorem splitLast (h : Go M (n+1) x y) :
    ∃ u, Go M n x u ∧ finiteStep M u = some y := by
  change (iterate M x n).bind (finiteStep M)=some y at h
  cases e : iterate M x n with
  | none => rw [e] at h; contradiction
  | some u => exact ⟨u,e,by rw [e] at h;exact h⟩

theorem size (h : Go M n x y) : width x ≤ width y := by
  induction n generalizing y with
  | zero =>
    change some x=some y at h
    cases h
    exact le_rfl
  | succ n ih =>
    obtain ⟨u,a,b⟩ := splitLast h
    exact (ih a).trans (stepSize b)

theorem all (h : Go M n x y) (eq : width x = width y) (le : i≤n) :
    ∃ u, Go M i x u ∧ ∀ r, Go M i (extra x r) (extra u r) := by
  induction n generalizing i y with
  | zero =>
    rw [show i=0 by omega]
    exact ⟨x,rfl,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨u,a,b⟩ := splitLast h
    have lo := size a
    have hi := stepSize b
    have ew : width x = width u := by omega
    by_cases early : i≤n
    · exact ih a ew early
    rw [show i=n+1 by omega]
    obtain ⟨v,hv,hx⟩ := ih (i:=n) a ew le_rfl
    have ev : v=u := Option.some.inj (hv.symm.trans a)
    subst v
    refine ⟨y,h,fun r => (hx r).plus ?_⟩
    exact stepExtend b (by omega) r

abbrev Read (k : ℕ) := Fin k × Bool × ℕ
def log (M : Machine k) (x : Tape k) (n i : ℕ) : Option (Read k) :=
  if i≤n then (iterate M x i).map (fun y => (y.s,y.here,y.left.length)) else none

theorem same (h : Go M n x y) (eq : width x = width y) (r : Bits) :
    log M (extra x r) n=log M x n := by
  funext i
  unfold log
  by_cases le : i≤n
  · obtain ⟨u,a,b⟩ := all h eq le
    unfold Go at a b
    rw [a,b]
    rfl
  · rw [ite_eq_right le,ite_eq_right le]

theorem len (b : Bool) (n : ℕ) (r : Bits) : (rep b n r).length=n+r.length := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp [rep,ih];omega

theorem impossible {f : ℕ → ℕ → ℕ → Option (Read k)}
    (eq : ∀ a b, f a b=f a 0) :
    ¬∃ test : (ℕ → Option (Read k)) → Prop, ∀ a b,
      test (f a b) ↔ (2*a+3).Prime ∧ (2*b+3).Prime := by
  rintro ⟨test,yes⟩
  have both := (yes 0 0).mpr (by decide +kernel)
  rw [←eq 0 3] at both
  exact (show ¬ (2*3+3 : ℕ).Prime by decide +kernel) ((yes 0 3).mp both).2

end TM17.LocalTrace

namespace TM17.Counter17
open LocalTrace

def record (a b : ℕ) := log table (pair (2*a+3) (2*b+3)) (5*(2*a+3)+33)

theorem independent (a b : ℕ) : record a b=record a 0 := by
  have h := shift a []
  have e : width (frame (2*a+3) [true]) = width (frame (2*a+1) [true,true,true]) := by
    simp [width,frame,L,one,len]
  exact (same h e (one (2*b+3) [])).trans (same h e (one 3 [])).symm

theorem noPrimeSignal :
    ¬∃ test : (ℕ → Option (Read 17)) → Prop, ∀ a b,
      test (record a b) ↔ (2*a+3).Prime ∧ (2*b+3).Prime :=
  impossible independent

end TM17.Counter17

namespace TM17.Counter3
open LocalTrace

def record (a b : ℕ) := log table (point (2*a+3) (2*b+3)) 6
theorem independent (a b : ℕ) : record a b=record a 0 := by
  have h := many (2*a) 0 2
  have e : width (point (2*a+3) 0) = width (point (2*a+1) 2) := by
    simp [width,point,one,len]
  exact (same h e (one (2*b+3) [])).trans (same h e (one 3 [])).symm

theorem noPrimeSignal :
    ¬∃ test : (ℕ → Option (Read 3)) → Prop, ∀ a b,
      test (record a b) ↔ (2*a+3).Prime ∧ (2*b+3).Prime :=
  impossible independent

end TM17.Counter3
#print axioms TM17.Counter17.noPrimeSignal
#print axioms TM17.Counter3.noPrimeSignal

namespace TM17

def slot {k : ℕ} (M : Machine k) (x : Tape k) (t : ℕ) :=
  (iterate M x t).map fun y => (y.s,y.here)

namespace Counter17
theorem rowEnd (a q : ℕ) :
    slot table (pair (2*a+1) q) 7 = some (5,false) ↔ a=0 := by
  cases a with
  | zero => exact iff_of_true rfl rfl
  | succ a =>
    cases a with
    | zero =>
      change some ((16:Fin 17),true) = some (5,false) ↔ (1:ℕ)=0
      decide
    | succ a =>
      cases a with
      | zero =>
        change some ((9:Fin 17),false)=some (5,false) ↔ (2:ℕ)=0
        decide
      | succ a =>
        rw [show 2*(a+1+1+1)+1=2*a+7 by omega]
        exact iff_of_false (show some ((15:Fin 17),true)≠some (5,false) by decide) (by omega)
end Counter17

namespace Counter3
theorem rowEnd (a q : ℕ) :
    slot table (point (a+1) q) 2 = some (2,false) ↔ a=0 := by
  cases a with
  | zero => exact iff_of_true rfl rfl
  | succ a => exact iff_of_false (show some ((2:Fin 3),true)≠some (2,false) by decide) (by omega)
end Counter3

end TM17
#print axioms TM17.Counter17.rowEnd
#print axioms TM17.Counter3.rowEnd
