import HeadRecord
/-! A two-time bound independent of arithmetic success, with sublinear
growth at every time. A reverse fifth-power bound characterizes escape. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace New18.Head
open Tick (schedule width Prior active increasing lower_schedule bad_before)
variable {k t i j : ℕ}

theorem retreat (h : i≤j) : pos i≤3*pos j+13 := by
  by_cases s : i<26
  · have := (boot.2 ⟨i,by omega⟩).2
    change pos i≤6 at this
    have := all_left j
    omega
  obtain ⟨k,l,r⟩ := active (show 26≤i by omega)
  by_cases p : Prior k
  · by_cases b : Represents (2*k+4)
    · by_cases q : j<schedule (k+1)
      · rw [relative p l,relative p (l.trans h)]
        rw [schedule] at q
        have z := (successful b).retreat (i:=i-schedule k) (j:=j-schedule k)
          (by omega) (by omega)
        omega
      have := future (next p b) (show schedule (k+1)≤j by omega)
      have := (band p l r.le).2
      omega
    have := future p (l.trans h)
    have := (maximum_of_failure (k:=k) ⟨by omega,by omega,b,p⟩).2 i
    omega
  obtain ⟨m,v,f⟩ := bad_before p
  have a : schedule (m+1)≤i := (increasing.monotone v).trans l
  have := unit_range f a
  have := unit_range f (a.trans h)
  omega

/-- Universal sublinear growth. The right excess above 9
obeys a fourth-power upper bound even if a failure exists. -/
theorem upper (i : ℕ) : 2*(pos i-9).toNat^4≤243*i := by
  by_cases h : i<26
  · have a : pos i≤6 := (boot.2 ⟨i,by omega⟩).2
    rw [show (pos i-9).toNat=0 by omega]
    simp
  obtain ⟨k,l,u⟩ := active (show 26≤i by omega)
  suffices ∃ r : ℕ, pos i≤3*(r:ℤ)+9 ∧ 2*r^4≤3*i by
    obtain ⟨r,a,b⟩ := this
    have z := Nat.pow_le_pow_left (show (pos i-9).toNat≤3*r by omega) 4
    linarith only [z,b]
  by_cases p : Prior k
  · exact ⟨k,(band p l u.le).2,(lower_schedule p).trans (Nat.mul_le_mul_left _ l)⟩
  obtain ⟨r,v,f⟩ := bad_before p
  have a : schedule (r+1)≤i := (increasing.monotone v).trans l
  have z := unit_range f a
  exact ⟨r,by omega,(lower_schedule (k:=r) f.2.2.2).trans
    (Nat.mul_le_mul_left _ ((increasing v).le.trans l))⟩

theorem lower (g : GB) (h : 26≤t) : 10*t < (2*(pos t+4).toNat)^5 := by
  obtain ⟨k,l,u⟩ := active h
  have p : Prior k := fun n _ => g n
  have b := (band p l u.le).1
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ u.le)
    ((Checkpoint.fifth k).trans_le (Nat.pow_le_pow_left (by omega) 5))

theorem escape : GB ↔
    ∀ t, 26≤t → 10*t < (2*(pos t+4).toNat)^5 := by
  refine ⟨fun g _ h => lower g h,fun g => ?_⟩
  apply full_equivalence.mp
  rw [unbounded]
  intro z
  let i := (2*(z+4).toNat)^5+26
  refine ⟨i,?_⟩
  by_contra! b
  have w := g i (by unfold i;omega)
  have a := Nat.pow_le_pow_left (show 2*(pos i+4).toNat≤2*(z+4).toNat by omega) 5
  unfold i at *
  omega

theorem escape_after (g : GB) (l : (2*k+4)^5≤10*i) : (k:ℤ)-1≤pos i := by
  have h : Prior (k+1) := fun n _ => g n
  have a := Checkpoint.fifth k
  have := future h (show schedule (k+1)≤i by omega)
  omega

theorem finite_visits : FullNoRepeat ↔
    ∀ z : ℤ, ∃ b, ∀ i, b≤i → z<pos i := by
  constructor
  · intro h z
    have a : Prior (z.toNat+3) := fun n _ => full_equivalence.mp h n
    exact ⟨_,fun i l => by have := future a (i:=i) l;omega⟩
  intro g
  apply unbounded.mpr
  intro z
  obtain ⟨b,a⟩ := g z
  exact ⟨b,a b le_rfl⟩
end New18.Head
#print axioms New18.Head.retreat
#print axioms New18.Head.upper
#print axioms New18.Head.escape
#print axioms New18.Head.finite_visits
