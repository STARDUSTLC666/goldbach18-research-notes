import FlowRead57
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow57
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55 Flow56 Finset
variable {i j k t u a b n m r s p q L x T : ℕ}


open Flow36 Control

lemma no_wrap (t a b : ℕ) (h : t ≤ b) : rotate t a b=b-t := by
  induction t generalizing a b with
  | zero => rfl
  | succ t ih =>
    obtain ⟨b,rfl⟩ : ∃ n, b=n+1 := ⟨b-1,by omega⟩
    rw [rotate,ih (a+1) b (by omega)];omega

lemma at_trial (t d k : ℕ) (h : t ≤ k) (e : t+d=2*k+1) :
    ∃ v, v+laps t d=Flow36.cost (2*k+2) ∧
      run step (pair (2*k+2) 2) v=trial [false] (rtape 2) t d := by
  induction t generalizing d with
  | zero =>
    have q := Head.right (Motion.initialRight [false] (rtape 2)
      (show 2 ≤ 2*k+2 by omega))
    rw [at_pair,show 2*k+2-1=d by omega] at q
    exact ⟨_,by unfold Flow36.cost;rw [show 2*k+2-1=d by omega],q.reach⟩
  | succ t ih =>
    obtain ⟨v,w,y⟩ := ih (d+1) (by omega) (by omega)
    obtain ⟨z,f,m⟩ := inner_uniform t 1 0 d
    obtain ⟨b,hb⟩ : ∃ b,rotate t 0 d=b+1 :=
      ⟨d-t-1,by rw [no_wrap _ _ _ (by omega)];omega⟩
    have a := (Head.left (Motion.initialLeft [false] (rtape 2) t d)).next (m _ _)
    rw [hb] at a f
    have b' := a.next (Head.failTrace [false] (rtape 2) t z b)
    rw [show z+(b+1)=d by omega] at b'
    rw [laps,ite_eq_right (show rotate t 0 d≠0 by omega)] at w
    refine ⟨v+(d+4+moves t 1 0 d+(1+(t+1+(1+(1+(b+(1+z))))))),by omega,?_⟩
    rw [run_add,y,b'.reach]

lemma inside (l r : Tape) (m t s a b : ℕ) :
    ∃ v, v+moves t (s+m) (a+m) b=moves (t+m) s a (b+m) ∧
      run step (inner l r (t+m) s a (b+m)) v=inner l r t (s+m) (a+m) b := by
  induction m generalizing s a with
  | zero => exact ⟨0,by simp,rfl⟩
  | succ m ih =>
    obtain ⟨v,e,y⟩ := ih (s+1) (a+1)
    have g := Head.advance l r (t+m) s a (b+m)
    rw [←Nat.add_assoc t m,←Nat.add_assoc b m,
      show s+(m+1)=s+1+m by omega,show a+(m+1)=a+1+m by omega,moves]
    refine ⟨(1+(s+(1+(b+m+1+(1+(1+(b+m+(1+(s+1)))))))))+v,by omega,?_⟩
    rw [run_add,g.reach,y]

def gateIn (u s b : ℕ) := inner [false] (rtape 2) (u+1) s (s-1) (b+1)
def gateOut (u s b : ℕ) := inner [false] (rtape 2) u (s+1) s b

/-- For given s and b the same wave occurs in different rows, with
an adjustable number u of iterations still pending at its end. -/
theorem at_wave (g : Good k) (e : 2*k=2*s+b+u) (p : 0 < s) (h : u ≤ b) :
    ∃ v, Flow54.start k ≤ v ∧ v+(wave s b).length+s+1 ≤ Flow54.start k + drag k ∧
      run step blank v=gateIn u s b := by
  obtain ⟨v,c,d⟩ := at_trial (s+u) (b+s+1) k (by omega) (by omega)
  obtain ⟨w,a,m⟩ := inside [false] (rtape 2) (s-1) (u+1) 1 0 (b+1)
  rw [show 1+(s-1)=s by omega,zero_add,show u+1+(s-1)=s+u by omega,
    show b+1+(s-1)=b+s by omega] at a m
  have y := Head.left (Motion.initialLeft [false] (rtape 2) (s+u) (b+s))
  have z := (diagonal g (by omega)).stops
  rw [show later k k=Flow54.start k by simp [later,atRow,Flow54.start]] at z
  unfold drag lag at z
  rw [laps] at c
  rw [moves] at a
  refine ⟨Flow54.start k + (v+(b+s+4)+w),by omega,by rw [wave_size];unfold drag lag;split at c <;> omega,?_⟩
  rw [run_add,(beginning g).config,run_add,run_add,d,y.reach,m]
  rfl

end New18.Room.Flow57
#print axioms New18.Room.Flow57.at_trial
#print axioms New18.Room.Flow57.inside
#print axioms New18.Room.Flow57.at_wave
