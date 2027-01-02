import Delay107
/-! At every row boundary the timing difference equals twice the
number of earlier rows with no representation. The reference Clock
depends only on the run of Quick16. -/
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace Shape107
open ZeroStart QuickStream

def observed : ℕ → ℕ
  | 0 => 0
  | k+1 => observed k + if alarm (trace k) then 1 else 0

theorem observedSync (j : ℕ) : observed (sync j)=count j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [tickSync,index,offset,count]
    by_cases h : alarm (trace (sync j))
    · rw [ite_eq_left h, observed,ite_eq_right (neutral h), observed,
          ite_eq_right (pulse h).2.2.1,observed,ih,Nat.add_zero]
    · rw [ite_eq_right h,observed,ih]

theorem quiet {a b : ℕ} (h : a≤b)
    (q : ∀ i, a ≤ i → i<b → ¬alarm (trace i)) : observed b=observed a := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases e : a=b+1
    · rw [e]
    rw [observed,ite_eq_right (q b (by omega) (by omega)),Nat.add_zero]
    exact ih (by omega) (fun i l g => q i l (by omega))

open scoped Classical in
noncomputable def failures (k : ℕ) :=
  ((Finset.range k).filter (fun i => BadEven (rowN i))).card

open scoped Classical in
theorem failures_succ (k : ℕ) : failures (k+1)=failures k +
    (if BadEven (rowN k) then 1 else 0) := by
  classical
  unfold failures
  rw [Finset.range_add_one,Finset.filter_insert]
  split
  next h => simp [h]
  next _ => simp

variable {T R : ℕ → ℕ} (c : Clock T R)
include c in
theorem countRows (k : ℕ) : observed (T k)=failures k := by
  classical
  induction k with
  | zero =>
    rw [c.initial,quiet (Nat.zero_le 175) (fun i _ l => bootTime.2 i l)]
    simp [observed,failures]
  | succ k ih =>
    obtain ⟨l,g⟩ := c.between k
    have a := quiet l (fun i x y h => by
      have := ((c.signals k i x (by omega)).mp h).2
      omega)
    have b := quiet (show R k+1≤T (k+1) by omega) (fun i x y h => by
      have := ((c.signals k i (by omega) y).mp h).2
      omega)
    rw [b,observed,a,ih,failures_succ]
    have z := c.signals k (R k) l g
    simp only [z,and_true]

theorem atG (i : ℕ) (q : (trace i).1=6) : ∃ j, sync j=i := by
  obtain ⟨j,b,g⟩ := locate i
  refine ⟨j,?_⟩
  rw [tickSync,index,offset] at g
  split at g
  next h =>
    by_contra e
    rcases (show i=sync j+1 ∨ i=sync j+2 by omega) with r|r
    · rw [r,trace_succ] at q
      simp only [go,h.1,h.2.1] at q
      exact absurd (show (2 : S)=6 from q) (by decide)
    · rw [r,(pulse h).2.2.2] at q
      exact absurd (show (0 : S)=6 from q) (by decide)
  next => omega

include c in
theorem arrival {v : V} (g : 2≤v.val) (k : ℕ) :
    ∃ j, T k=j+2*failures k ∧ atTime v j=line (rowN k) := by
  obtain ⟨j,e⟩ := atG (T k) (by rw [c.cut];rfl)
  refine ⟨j,?_,?_⟩
  · rw [←countRows c k,←e,observedSync]
    exact delay j
  · have a := (fastStep g j).1
    rw [e,c.cut] at a
    refine Prod.ext ?_ a.1.symm
    have m := a.2.2
    change (atTime v j).1 ∈ seats v 6 _ _ _ at m
    change (atTime v j).1=6
    simpa [seats] using m

theorem faster :
    ∃ T R, Clock T R ∧ ∀ v : V, 2≤v.val → ∀ k, ∃ j,
      T k=j+2*failures k ∧ atTime v j=line (rowN k) := by
  obtain ⟨T,R,c⟩ := clock
  exact ⟨T,R,c,fun _ g => arrival c g⟩
end Shape107
#print axioms Shape107.faster
