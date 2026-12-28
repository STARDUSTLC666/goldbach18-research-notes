import FlowGlobal57
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow57
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55 Flow56 Finset
variable {i j k t u a b n m r s p q L x T : ℕ}


open Flow36 Control

lemma trial_head (t d k q : ℕ) (h : t ≤ k) (e : t+d=2*k+1) :
    ∃ v, v+laps t d=Flow36.cost (2*k+2) ∧
      run step (pair (2*k+2) q) v=trial [false] (rtape q) t d ∧
      shift (pair (2*k+2) q) v = (2*k+3:ℤ) := by
  induction t generalizing d with
  | zero =>
    have first := Head.right (Motion.initialRight [false] (rtape q)
      (show 2 ≤ 2*k+2 by omega))
    rw [at_pair,show 2*k+2-1=d by omega] at first
    exact ⟨_,by unfold Flow36.cost;rw [show 2*k+2-1=d by omega],first.reach,by rw [first.net];omega⟩
  | succ t ih =>
    obtain ⟨v,w,y,r⟩ := ih (d+1) (by omega) (by omega)
    obtain ⟨z,f,m⟩ := inner_uniform t 1 0 d
    obtain ⟨b,hb⟩ : ∃ b,rotate t 0 d=b+1 :=
      ⟨d-t-1,by rw [no_wrap _ _ _ (by omega)];omega⟩
    have a := (Head.left (Motion.initialLeft [false] (rtape q) t d)).next (m _ _)
    rw [hb] at a f
    have b' := a.next (Head.failTrace [false] (rtape q) t z b)
    rw [show z+(b+1)=d by omega] at b'
    rw [laps,ite_eq_right (show rotate t 0 d≠0 by omega)] at w
    refine ⟨v+(d+4+moves t 1 0 d+(1+(t+1+(1+(1+(b+(1+z))))))),by omega,?_⟩
    constructor
    · rw [run_add,y,b'.reach]
    rw [shift_add,y,b'.net,r];omega

def pace (s b : ℕ) := 2*s+2*b+7
def spanTime (s b : ℕ) := s*pace s b
def mount (q u s b : ℕ) := inner [false] (rtape q) (u+s) 1 0 (b+s)
def foot (q u s b : ℕ) := inner [false] (rtape q) u (s+1) s b

lemma inner_cost (m s u a b : ℕ) :
    m*(2*(s+m)+2*b+5) ≤ moves (u+m) s a (b+m) := by
  induction m generalizing s a with
  | zero => simp
  | succ m ih =>
    have d := ih (s+1) (a+1)
    rw [show s+1+m=s+(m+1) by omega] at d
    rw [←Nat.add_assoc u m,←Nat.add_assoc b m,moves,Nat.succ_mul]
    omega

/-- A scan in a specified column reaches the same physical starting
square whenever the sum r+u is held fixed. -/
theorem mount_at (v : Cell r j) (e : 2*j=2*s+b+u) (p : 0 < s) (h : u ≤ b) :
    ∃ t, later r j ≤ t ∧ t+spanTime s b < later r j + drag j ∧
      Reached t (mount (Flow54.tail r j) u s b) ((r:ℤ)+u+s-1) := by
  obtain ⟨a,c,d,f⟩ := trial_head (s+u) (b+s+1) j (Flow54.tail r j) (by omega) (by omega)
  have y := Head.left (Motion.initialLeft [false] (rtape (Flow54.tail r j)) (s+u) (b+s))
  have z := inner_cost s 1 u 0 b
  rw [show u+s=s+u by omega,show 2*(1+s)+2*b+5=pace s b by unfold pace;omega] at z
  rw [laps] at c
  refine ⟨later r j + (a+(b+s+4)),by omega,?_,?_,?_⟩
  · unfold spanTime drag lag;split at c <;> omega
  · rw [run_add,v.real.config,run_add,d,y.reach,mount,Nat.add_comm u]
  rw [Span47.follow v.real,shift_add,d,y.net,f];omega

end New18.Room.Flow57
#print axioms New18.Room.Flow57.trial_head
#print axioms New18.Room.Flow57.inner_cost
#print axioms New18.Room.Flow57.mount_at
