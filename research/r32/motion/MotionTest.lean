import FourMoves
import PairBudget
/-! Observe four directions at any unbounded sequence of times. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace New18.Motion
open Tick
variable {i j t n k : ℕ}

def move (i : ℕ) := dir (run fullStep fullBlank i)
def alarm (i : ℕ) := alt (move i) (move (i+1)) (move (i+2)) (move (i+3))

theorem alarm_iff (i : ℕ) :
    alarm i ↔ ∃ k, FirstBad (2*k+4) ∧ schedule (k+1)<i := by
  constructor
  · intro a
    have h : run fullStep fullBlank i = run fullStep fullBlank (i+2) :=
      (frozen _ a).symm
    obtain ⟨k,f,w,_⟩ := (collision_iff (by omega : i<i+2)).mp h
    exact ⟨k,f,w⟩
  rintro ⟨k,f,w⟩
  change swings (run fullStep fullBlank i)
  rw [full_run,show i=schedule (k+1)+(i-schedule (k+1)-1+1) by omega,run_add,at_bad f]
  rcases unit_tail (2*k+3) (i-schedule (k+1)-1) with v|v <;> rw [v]
  · change alt true false true false
    decide +kernel
  change alt false true false true
  decide +kernel

theorem revisit (i : ℕ) :
    alarm i ↔ ∃ j, i<j ∧ run fullStep fullBlank i = run fullStep fullBlank j := by
  constructor
  · intro a
    exact ⟨i+2,by omega,(frozen _ a).symm⟩
  rintro ⟨j,l,e⟩
  obtain ⟨k,f,w,_⟩ := (collision_iff l).mp e
  exact (alarm_iff i).mpr ⟨k,f,w⟩

theorem sampled (s : ℕ → ℕ) (unbounded : ∀ b, ∃ k, b<s k) :
    FullNoRepeat ↔ ∀ k, ¬alarm (s k) := by
  constructor
  · rintro f k a
    obtain ⟨_,l,e⟩ := (revisit _).mp a
    exact f _ _ l e
  intro ok i j l e
  obtain ⟨u,f,t,_⟩ := (collision_iff l).mp e
  obtain ⟨k,h⟩ := unbounded i
  exact ok k ((alarm_iff _).mpr ⟨u,f,by omega⟩)

theorem late (ok : ¬alarm t) (ev : n%2=0) (lo : 4≤n) (b : n^5≤10*t) :
    Represents n := by
  by_contra no
  obtain ⟨m,f⟩ := first_bad_of_failure ev lo no
  have l : m≤n := le_of_not_gt (fun h => no (f.2.2.2 _ h ev lo))
  have := f.1
  have := f.2.1
  obtain ⟨k,rfl⟩ : ∃ k, m=2*k+4 := ⟨(m-4)/2,by omega⟩
  have u := (Checkpoint.fifth k).trans_le ((Nat.pow_le_pow_left l 5).trans b)
  exact ok ((alarm_iff t).mpr ⟨k,f,by omega⟩)

theorem pow2_test : GB ↔ ∀ k : ℕ, ¬alarm (2^k) := by
  rw [←full_equivalence]
  exact sampled _ (fun b => ⟨b+1,(Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))⟩)

theorem initial (h : t≤87480001944000043200000360000028) : ¬alarm t := by
  intro a
  obtain ⟨j,u,e⟩ := (revisit t).mp a
  exact full_never_revisited u h e
end New18.Motion
#print axioms New18.Motion.alarm_iff
#print axioms New18.Motion.revisit
#print axioms New18.Motion.sampled
#print axioms New18.Motion.late
#print axioms New18.Motion.pow2_test
#print axioms New18.Motion.initial
