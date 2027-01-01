import HalfBinary
/-! Exact terminating execution from arbitrary data, with arbitrary
older frames to the right. -/
set_option autoImplicit false
namespace TM103.Half
open ZeroStart TM16.Nine TM16.Port

def emit (n : ℕ) (r : Bits) : Bits :=
  if n = 0 then r else emit (n/2) (frame (n%2 == 1) (n/2) r)
termination_by n
decreasing_by omega

def duration (n : ℕ) : ℕ :=
  if n = 0 then 8 else
    (if n%2 = 1 then Oclock (n/2+1)+2 else Eclock (n/2+1)+5) + duration (n/2)
termination_by n
decreasing_by omega

theorem complete (n m : ℕ) (big : 2*n+3 ≤ m) (r : Bits) :
    ∃ a, Go binary (duration n) (input n (pad false m []) r)
      (out (pad false a []) (emit n r)) := by
  induction n using Nat.strong_induction_on generalizing m r with
  | ind n ih =>
    obtain ⟨h,rfl⟩ : ∃ h, m=h+3 := ⟨m-3,by omega⟩
    rw [pad_s false (h+2),pad_s false (h+1),pad_s false h]
    rw [duration,emit]
    by_cases hn : n=0
    · subst n
      exact ⟨h+1,done _ _⟩
    simp only [hn,↓reduceIte]
    have lt : n/2 < n := by omega
    by_cases b : n%2=1
    · have hh := oddBit (n/2) (pad false h []) r
      rw [show 2*(n/2)+1=n by omega] at hh
      obtain ⟨a,g⟩ := ih _ lt (h+2) (by omega) (frame true (n/2) r)
      rw [pad_s false (h+1),pad_s false h] at g
      simp only [b,↓reduceIte,beq_self_eq_true]
      exact ⟨a,hh.chain g⟩
    · have hh := evenBit (n/2) (by omega) (pad false h []) r
      rw [show 2*(n/2)=n by omega] at hh
      obtain ⟨a,g⟩ := ih _ lt (h+1) (by omega) (frame false (n/2) r)
      rw [pad_s false h] at g
      simp only [show n%2=0 by omega]; simp
      exact ⟨a,hh.chain g⟩

theorem run (n : ℕ) (r : Bits) :
    ∃ a, Go binary (duration n) (probe mark tint (n+2) (pad false (2*n) []) r)
      (out (pad false a []) (emit n r)) := by
  rw [←entry,←pad_s,←pad_s,←pad_s]
  exact complete _ _ le_rfl _

end TM103.Half
#print axioms TM103.Half.run
