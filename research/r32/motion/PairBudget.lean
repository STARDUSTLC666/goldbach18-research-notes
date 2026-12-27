import PairOracle
/-! Summing the triangular inner-loop costs gives a strict quintic
deadline with coefficient 1/10. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace New18.Checkpoint
open Tick
variable {p q n d t k : ℕ}

lemma part_taper (e : t+d+1=n) (hd : 0<d) :
    part n t d ≤ (t+1)*(2*n+5) := by
  have h := inside_le t 1 0 (d-1)
  rw [show 2*(t+1+0+(d-1))+7=2*n+5 by omega] at h
  unfold part
  rw [Nat.add_one_mul]
  split <;> omega

lemma scan_taper (e : t+d+1=n) :
    2*(scan n t d).2 ≤ d*(2*t+d+1)*(2*n+5) := by
  induction d generalizing t with
  | zero => simp [scan]
  | succ d ih =>
    have h := part_taper e (by omega)
    rw [scan]
    split
    · change 2*part n t (d+1) ≤ _
      linarith only [h,Nat.zero_le (d*t),Nat.zero_le (d*t*n),
        Nat.zero_le (d^2),Nat.zero_le (d^2*n),Nat.zero_le d,Nat.zero_le (d*n)]
    change 2*(part n t (d+1)+(scan n (t+1) d).2) ≤ _
    linarith only [h,ih (t:=t+1) (by omega)]

lemma block_taper (h : 2≤p) :
    2*blockCost p+3*p ≤ 2*p^3+3*p^2+2 := by
  obtain ⟨j,rfl⟩ : ∃ j, p=j+1 := ⟨p-1,by omega⟩
  have z := scan_taper (n:=j+1) (t:=0) (d:=j) (by omega)
  rw [blockCost,Nat.add_sub_cancel]
  linarith only [z]

lemma control_taper (hp : 2≤p) (hq : 2≤q) :
    turn p q ≤ blockCost p + blockCost q + 3*(p+q)+15 := by
  unfold turn
  by_cases lp : p.Prime
  · rw [ite_eq_left lp]
    by_cases rq : q.Prime
    · rw [ite_eq_left rq];omega
    obtain ⟨b,vb,_⟩ := (block_time [] [] q hq).2 rq
    rw [ite_eq_right rq];omega
  obtain ⟨b,vb,_⟩ := (block_time [] [] p hp).2 lp
  rw [ite_eq_right lp];omega

theorem turn_taper (hp : 2≤p) (hq : 2≤q) (e : p+q=n) :
    turn p q+n^2 ≤ n^3 := by
  by_cases lo : n<5
  · rw [show p=2 by omega,show q=2 by omega,show n=4 by omega]
    decide +kernel
  have y : 2*n ≤ p*q+4 := by
    subst n
    nlinarith only [hp,hq]
  have z : 15*n+58 ≤ 7*n^2 := by nlinarith only [show 5≤n by omega]
  have a := Nat.mul_le_mul_left (n+1) y
  subst n
  linarith only [a,z,block_taper hp,block_taper hq,control_taper hp hq]

lemma layer_taper (hp : 1≤p) (hq : 2≤q) (e : p+q=n) :
    layer p q + (p-1)*n^2 ≤ (p-1)*n^3 := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero => simp [layer]
    | succ p =>
      rw [layer,Nat.succ_sub_one,Nat.succ_mul p,Nat.succ_mul p]
      have h := turn_taper (by omega : 2≤p+2) hq e
      have y := ih (q:=q+1) (by omega) (by omega) (by omega)
      rw [Nat.succ_sub_one] at y
      split <;> omega

theorem fifth (k : ℕ) : 10*schedule (k+1) < (2*k+4)^5 := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [schedule,width]
    have z := layer_taper (p:=2*(k+1)+2) (q:=2) (by omega) (by omega)
      (n:=2*(k+1)+4) (by omega)
    rw [show 2*(k+1)+2-1=2*k+3 by omega] at z
    linarith only [ih,z,Nat.zero_le k,Nat.zero_le (k^2)]

theorem cutoff (x : run fullStep fullBlank t = fullPair p q) : 10*t < (p+q)^5 := by
  obtain ⟨h,rfl⟩ := (visit_iff t p q).mp x
  have a := fifth (rank p q)
  rw [index_eq h] at a
  exact (Nat.mul_le_mul_left 10 (Nat.sub_le _ _)).trans_lt a

theorem capped (p q : ℕ) :
    (∃ t, run fullStep fullBlank t = fullPair p q) ↔
      ∃ t, 10*t < (p+q)^5 ∧ run fullStep fullBlank t = fullPair p q :=
  ⟨fun ⟨t,e⟩ => ⟨t,cutoff e,e⟩,fun ⟨t,_,e⟩ => ⟨t,e⟩⟩

theorem late (z : bit t=false) (ev : n%2=0) (lo : 4≤n) (b : n^5≤10*t) :
    Represents n := by
  by_contra no
  obtain ⟨m,f⟩ := first_bad_of_failure ev lo no
  have l : m≤n := le_of_not_gt (fun h => no (f.2.2.2 _ h ev lo))
  have := f.1
  have := f.2.1
  obtain ⟨k,rfl⟩ : ∃ k, m=2*k+4 := ⟨(m-4)/2,by omega⟩
  have u := (fifth k).trans_le ((Nat.pow_le_pow_left l 5).trans b)
  rw [from_unit (at_bad f) (by omega : schedule (k+1)<t)] at z
  contradiction
end New18.Checkpoint
#print axioms New18.Checkpoint.turn_taper
#print axioms New18.Checkpoint.fifth
#print axioms New18.Checkpoint.cutoff
#print axioms New18.Checkpoint.capped
#print axioms New18.Checkpoint.late
