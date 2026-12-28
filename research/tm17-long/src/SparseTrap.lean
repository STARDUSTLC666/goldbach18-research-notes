import SparseShift
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-! The designated sparse controller abandons the left input after the
right test. Its blank starts and its right exits both drift forever. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Sparse
open Split (mark testTime)

def Drifts (M : Machine 17) (x : Tape 17) : Prop :=
  ∃ (s : Fin 17) (w d : Bool) (u : Bits) (m : ℕ),
    act M s false = some (w,d,s) ∧
    Run M x (if d then R s u (zero m []) else L s (zero m []) u)

theorem Drifts.forever {M : Machine 17} {x : Tape 17} (h : Drifts M x) (n : ℕ) :
    ∃ y, run M (view x) n = some y := by
  obtain ⟨s,w,d,u,m,hstep,k,path⟩ := h
  have grow (n : ℕ) (u : Bits) (m : ℕ) :
      ∃ z, Go M n (if d then R s u (zero m []) else L s (zero m []) u) z := by
    induction n generalizing u m with
    | zero => exact ⟨_,Go.refl _ _⟩
    | succ n ih =>
      obtain ⟨z,g⟩ := ih (w::u) (m-1)
      have stepOne : Go M 1 (if d then R s u (zero m []) else L s (zero m []) u)
          (if d then R s (w::u) (zero (m-1) []) else L s (zero (m-1) []) (w::u)) := by
        cases d <;> cases m with
        | zero => unfold Go; change Option.map _ (act M s false) = _; rw [hstep]; rfl
        | succ m =>
          cases m <;> unfold Go <;> change Option.map _ (act M s false) = _ <;> rw [hstep] <;> rfl
      exact ⟨_,(stepOne.plus g).time (by omega)⟩
  obtain ⟨z,g⟩ := grow n u m
  have far := iterate_sound (path.plus g)
  rw [Nat.add_comm, run_add] at far
  cases e : run M (view x) n with
  | some y => exact ⟨_,rfl⟩
  | none => rw [e] at far; contradiction

theorem forcedStarts (o : Ctrl) (s : Fin 17)
    (c : s≠2) (d : s≠3) (j : s≠9) (p : s≠15) :
    Drifts (table o) (vacant s) := by
  fin_cases s
  · exact ⟨0,false,true,[],0,rfl,0,rfl⟩
  · exact ⟨1,false,true,[],0,rfl,0,rfl⟩
  · exact (c rfl).elim
  · exact (d rfl).elim
  · exact ⟨6,false,false,[true],0,rfl,1,rfl⟩
  · exact ⟨5,false,true,[],0,rfl,0,rfl⟩
  · exact ⟨6,false,false,[],0,rfl,0,rfl⟩
  · exact ⟨11,true,true,[false],0,rfl,2,rfl⟩
  · exact ⟨11,true,true,[false],0,rfl,1,rfl⟩
  · exact (j rfl).elim
  · exact ⟨13,false,true,[true],0,rfl,1,rfl⟩
  · exact ⟨11,true,true,[],0,rfl,0,rfl⟩
  · exact ⟨6,false,false,[true],0,rfl,1,rfl⟩
  · exact ⟨13,false,true,[],0,rfl,0,rfl⟩
  · exact ⟨1,false,true,[true,false],0,rfl,2,rfl⟩
  · exact (p rfl).elim
  · exact ⟨1,false,true,[true],0,rfl,1,rfl⟩

variable (u : Hole)

theorem blankForever (s : Fin 17) (n : ℕ) :
    ∃ y, run (table (ctrl u)) (blank s) n = some y := by
  have h : Drifts (table (ctrl u)) (vacant s) := by
    by_cases c : s=2
    · subst s; exact ⟨2,false,true,[],0,rfl,0,rfl⟩
    by_cases d : s=3
    · subst s; exact ⟨2,false,true,[false],0,rfl,1,rfl⟩
    by_cases j : s=9
    · subst s; exact ⟨15,false,false,[true],0,rfl,1,rfl⟩
    by_cases p : s=15
    · subst s; exact ⟨15,false,false,[],0,rfl,0,rfl⟩
    exact forcedStarts _ s c d j p
  rw [← view_vacant]
  exact h.forever n
theorem Drifts.before {M : Machine 17} {x y : Tape 17} {k : ℕ}
    (a : Go M k x y) (b : Drifts M y) : Drifts M x := by
  obtain ⟨s,w,d,v,m,h,r⟩ := b
  exact ⟨s,w,d,v,m,h,(Run.ofGo a).trans r⟩

theorem focusDrift (n : ℕ) (hn : 2≤n) (l : Bits) (m : ℕ) :
    Drifts (table (ctrl u)) (focus n l (zero (m+2) [])) := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    have first : Go (table (ctrl u)) (testTime n) (focus n l (zero (m+2) []))
        (gate n (mark n) l (zero (m+2) [])) := by
      have t := (test (ctrl u) hn l (zero (m+2) [])).2
      unfold trial at t
      rw [show n-2+1=n-1 by omega] at t
      exact t
    apply Drifts.before first
    have h := (test (ctrl u) hn l []).1
    by_cases e : mark n = 0
    · rw [e]
      exact ⟨1,false,true,true::false::true::zero (n+1) (true::l),m,rfl,3,rfl⟩
    obtain ⟨a,f⟩ : ∃ a,mark n=a+1 := ⟨mark n-1,by omega⟩
    have lt := h.proper
    rw [f]
    apply Drifts.before (slide u hn (a:=a) (by omega) l (zero (m+1) []))
    exact ih (n-1) (by omega) (by omega) (m+1)

theorem rightForever {p q : ℕ} (hp : p.Prime) (hq : 3≤q) (l : Bits) (t : ℕ) :
    ∃ y, run (table (ctrl u)) (view (pair p q l [])) t = some y := by
  have path := afterRight u hp (show 2≤q by omega) l []
  exact (Drifts.before path (focusDrift u (q-1) (by omega) _ 0)).forever t

end TM17.Sparse
#print axioms TM17.Sparse.forcedStarts
#print axioms TM17.Sparse.blankForever
#print axioms TM17.Sparse.rightForever

