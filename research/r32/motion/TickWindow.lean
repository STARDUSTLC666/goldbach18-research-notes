import TickGap
/-! The zeroth and all later windows have fixed endpoints
(16m)^4 and (16(m+1))^4. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace New18.Tick
variable {k m n t : ℕ}

def epoch (m : ℕ) := (16*m)^4
def Seen (m : ℕ) := ∃ y, epoch m < y ∧ y ≤ epoch (m+1) ∧ bit y=false

lemma level_bound (hm : 1≤m) (b : 2*k^4 ≤ 3*epoch m) : k<18*m := by
  by_contra! h
  have v := Nat.pow_le_pow_left h 4
  unfold epoch at b
  have z : 0<m^4 := by positivity
  linarith only [b,v,z]

lemma cover (hm : 1≤m) (b : 2*k^4 ≤ 3*epoch m) :
    epoch m + 4*(2*k+4)^3 + 3 ≤ epoch (m+1) := by
  have l := level_bound hm b
  have v := Nat.pow_le_pow_left (show 2*k+4 ≤ 38*m by omega) 3
  unfold epoch
  linarith only [v,Nat.zero_le m,Nat.zero_le (m^2),Nat.zero_le (m^3)]

theorem seen_of_finite (m : ℕ)
    (f : ∀ n, n%2=0 → 4≤n → n≤36*m+2 → Represents n) : Seen m := by
  by_cases h : m=0
  · subst m
    exact ⟨2,by decide,by decide,rfl⟩
  have hm : 1≤m := by omega
  have l : 26≤epoch m := le_trans (by decide : 26 ≤ (16*1:ℕ)^4)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 hm) _)
  obtain ⟨k,y,b,g,u,z⟩ := detect l (by
    intro n e lo v
    have := level_bound hm v
    exact f n e lo (by omega))
  exact ⟨y,g,u.trans (cover hm b),z⟩

theorem schedule_le (k : ℕ) : schedule k ≤ 26+4*k*(2*k+4)^4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [schedule]
    have z := width_le k
    have v := Nat.mul_le_mul_left (4*(k+1))
      (Nat.pow_le_pow_left (show 2*k+4 ≤ 2*(k+1)+4 by omega) 4)
    linarith only [ih,z,v]

theorem deadline (k : ℕ) : schedule (k+1) ≤ 2*(2*k+4)^5 := by
  rw [schedule]
  have v := schedule_le k
  have w := width_le k
  have u := Nat.pow_le_pow_left (by omega : 4 ≤ 2*k+4) 4
  linarith only [v,w,u]

theorem finite_of_late (z : bit t=false) (ev : n%2=0) (lo : 4≤n) (b : 2*n^5<t) :
    Represents n := by
  by_contra no
  obtain ⟨m,f⟩ := first_bad_of_failure ev lo no
  have l : m≤n := le_of_not_gt (fun h => no (f.2.2.2 _ h ev lo))
  have := f.1
  have := f.2.1
  obtain ⟨k,rfl⟩ : ∃ k, m=2*k+4 := ⟨(m-4)/2,by omega⟩
  have u := (deadline k).trans_lt ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left l 5)).trans_lt b)
  rw [from_unit (at_bad f) u] at z
  contradiction

theorem finite_of_seen (a : Seen m) (ev : n%2=0) (lo : 4≤n) (b : 2*n^5≤epoch m) :
    Represents n := by
  obtain ⟨_,l,_,z⟩ := a
  exact finite_of_late z ev lo (b.trans_lt l)

theorem full_windows : FullNoRepeat ↔ ∀ m, Seen m := by
  refine ⟨fun h m => seen_of_finite m (fun n e l _ => full_equivalence.mp h n e l),?_⟩
  intro f
  apply left_forever.mpr
  intro m
  obtain ⟨y,a,_,z⟩ := f m
  have u : 16*m ≤ epoch m := Nat.le_self_pow (by decide : 4≠0) _
  exact ⟨y,by omega,z⟩

theorem checked_windows (hm : m≤5000000) : Seen m :=
  seen_of_finite m (fun _ e l b => finiteGB e l (by omega))

end New18.Tick
#print axioms New18.Tick.seen_of_finite
#print axioms New18.Tick.deadline
#print axioms New18.Tick.finite_of_late
#print axioms New18.Tick.full_windows
#print axioms New18.Tick.checked_windows
