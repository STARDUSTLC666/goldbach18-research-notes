import PairWeb
/-! The input, read directly in integer coordinates relative to the head. -/
set_option autoImplicit false
namespace TM101.Row
open ZeroStart S

def double (n : ℕ) : Frame := (0,fun i => decide (i=(n:ℤ)-4 ∨ i=(n:ℤ)-2))
def single (n : ℕ) : Frame := (0,fun i => decide (i=(n:ℤ)-3))
def blank : Frame := (0,fun _ => false)

theorem sparse (k i : ℕ) :
    (pad false k [true,false,true,false,false,false]).getD i false=true ↔ i=k ∨ i=k+2 := by
  induction k generalizing i with
  | zero =>
    change [true,false,true,false,false,false].getD i false=true ↔ _
    iterate 6
      cases i
      · decide
      rename_i i
    change false=true ↔ _
    simp
  | succ k ih =>
    rw [pad_s]
    cases i with
    | zero => simp
    | succ i => simpa using ih i

theorem lone (k i : ℕ) :
    (pad false k [true,false,false,false,false]).getD i false=true ↔ i=k := by
  induction k generalizing i with
  | zero =>
    change [true,false,false,false,false].getD i false=true ↔ _
    iterate 5
      cases i
      · decide
      rename_i i
    change false=true ↔ _
    simp
  | succ k ih =>
    rw [pad_s]
    cases i with
    | zero => simp
    | succ i => simpa using ih i

theorem quiet (i : Nat) : [false,false,false,false].getD i false=false := by
  iterate 4
    cases i
    · rfl
    rename_i i
  rfl

theorem doubleShape (n : ℕ) (big : 5 ≤ n) : double n=view (start n 2) := by
  refine Prod.ext rfl (funext fun i => ?_)
  apply Bool.eq_iff_iff.mpr
  cases i with
  | ofNat i =>
    change decide (_ ∨ _)=true ↔ (pad false (n-2-2) [true,false,true,false,false,false]).getD i false=true
    rw [decide_eq_true_iff,sparse]
    generalize h : Int.ofNat i = x
    have t : (i:ℤ)=x := h
    omega
  | negSucc i =>
    change decide (_ ∨ _)=true ↔ [false,false,false,false].getD i false=true
    rw [decide_eq_true_iff,quiet]
    have z : Int.negSucc i < 0 := Int.negSucc_lt_zero _
    simp only [Bool.false_eq_true,iff_false]
    omega

theorem singleShape (n : ℕ) (big : 5 ≤ n) : single n=view (start n 1) := by
  refine Prod.ext rfl (funext fun i => ?_)
  apply Bool.eq_iff_iff.mpr
  cases i with
  | ofNat i =>
    change decide (_ = _)=true ↔ (pad false (n-1-2) [true,false,false,false,false]).getD i false=true
    rw [decide_eq_true_iff,lone]
    generalize h : Int.ofNat i = x
    have t : (i:ℤ)=x := h
    omega
  | negSucc i =>
    change decide (_ = _)=true ↔ [false,false,false,false].getD i false=true
    rw [decide_eq_true_iff,quiet]
    have z : Int.negSucc i < 0 := Int.negSucc_lt_zero _
    simp only [Bool.false_eq_true,iff_false]
    omega

theorem doubleIff (n : ℕ) (big : 5 ≤ n) :
    (∃ t, Stops step (double n) t) ↔ ¬ HasPair n := by
  rw [doubleShape n big]
  exact classify (two n big)

theorem singleIff (n : ℕ) (big : 5 ≤ n) :
    (∃ t, Stops step (single n) t) ↔ ¬ (n-1).Prime ∧ ¬ HasPair n := by
  rw [singleShape n big]
  rcases one n big with ⟨a,p⟩|⟨a,b⟩
  · obtain ⟨t,e⟩ := liftPath p
    have live : Live (view (special n)) := by
      refine ⟨rfl,?_⟩
      intro i h
      cases i with
      | negSucc i => omega
      | ofNat i =>
        iterate 3
          cases i
          · rfl
          rename_i i
        rfl
    constructor
    · rintro ⟨v,y⟩
      exact False.elim (forever live _ (stop_split e y).2)
    · exact fun f => False.elim (f.1 a)
  rw [classify b]
  exact ⟨fun y => ⟨a,y⟩,And.right⟩

theorem time {n q t : ℕ} (hp : q+2 ≤ n)
    (h : Stops step (view (start n q)) t) : n ≤ t+q+1 := by
  have e : iter step (view (start n q)) (n-q-1)=some (view (point (n-q) q [] (pad false 2 []))) := by
    rw [iterObserve]
    unfold go
    rw [reach n q hp]
    rfl
  have := (stop_split e h).1
  omega

theorem doubleBound (n t : ℕ) (big : 5 ≤ n) (h : Stops step (double n) t) : n ≤ t+3 := by
  rw [doubleShape n big] at h
  exact time (by omega) h
theorem singleBound (n t : ℕ) (big : 5 ≤ n) (h : Stops step (single n) t) : n ≤ t+2 := by
  rw [singleShape n big] at h
  exact time (by omega) h

theorem blankNever (t : ℕ) : ¬ Stops step blank t :=
  forever ⟨rfl,fun _ _ => rfl⟩ t
end TM101.Row
#print axioms TM101.Row.doubleIff
#print axioms TM101.Row.singleIff
#print axioms TM101.Row.doubleBound
#print axioms TM101.Row.singleBound
#print axioms TM101.Row.blankNever
