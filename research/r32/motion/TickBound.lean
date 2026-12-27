import TickProbe
/-! A uniform cubic ceiling for the time until the next ordinary pair. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace New18.Tick
variable {p q n d t k : ℕ}

theorem inside_le (u s a b : ℕ) :
    inside u s a b ≤ u * (2*(u+s+a+b)+7) := by
  induction u generalizing s a b with
  | zero => simp [inside]
  | succ u ih =>
    cases b with
    | zero =>
      rw [inside, Nat.succ_mul u]
      have h := ih (s+1) 0 a
      rw [show u+(s+1)+0+a=u+1+s+a+0 by omega] at h
      omega
    | succ b =>
      rw [inside, Nat.succ_mul u]
      have h := ih (s+1) (a+1) b
      rw [show u+(s+1)+(a+1)+b=u+1+s+a+(b+1) by omega] at h
      omega

theorem part_le (e : t+d+1=n) (hd : 0<d) :
    part n t d ≤ (n+1)*(2*n+5) := by
  have h := inside_le t 1 0 (d-1)
  rw [show 2*(t+1+0+(d-1))+7=2*n+5 by omega] at h
  have y := Nat.mul_le_mul_right (2*n+5) (show t≤n by omega)
  unfold part
  rw [Nat.add_mul,one_mul]
  split <;> omega

theorem scan_le (e : t+d+1=n) :
    (scan n t d).2 ≤ d*((n+1)*(2*n+5)) := by
  induction d generalizing t with
  | zero => simp [scan]
  | succ d ih =>
    have h := part_le e (by omega)
    rw [scan, Nat.succ_mul d]
    split
    · exact h.trans (Nat.le_add_left _ _)
    have r := ih (t:=t+1) (by omega)
    exact (add_le_add h r).trans (le_of_eq (Nat.add_comm _ _))

theorem block_le (hp : 2≤p) (l : p+2≤n) :
    blockCost p ≤ 3*n^2*p := by
  have h := scan_le (t:=0) (d:=p-1) (n:=p) (by omega)
  have x := Nat.mul_le_mul (show p+1≤n by omega) (show 2*p+5 ≤ 3*n by omega)
  have y := Nat.mul_le_mul_left (p-1) x
  have e : (p-1)*(n*(3*n))+3*n^2=3*n^2*p := by
    rw [show n*(3*n)=3*n^2 by ring, ←Nat.add_one_mul,Nat.sub_add_cancel (by omega)]
    ring
  unfold blockCost
  have q : 1+p ≤ 3*n^2 := by nlinarith
  omega

theorem turn_le (hp : 2≤p) (hq : 2≤q) (e : p+q=n) : turn p q ≤ 4*n^3 := by
  have u := block_le hp (by omega : p+2≤n)
  have v := block_le hq (by omega : q+2≤n)
  have joint : blockCost p + blockCost q ≤ 3*n^3 := by
    apply (add_le_add u v).trans
    rw [←Nat.mul_add,e]
    exact le_of_eq (by ring)
  have spare : 4*n+20 ≤ n^3 := by
    have h : 16 ≤ n^2 := (Nat.pow_le_pow_left (show 4≤n by omega) 2)
    have x := Nat.mul_le_mul_right n h
    rw [←pow_succ,show (2:ℕ)+1=3 by rfl] at x
    omega
  unfold turn
  by_cases lp : p.Prime
  · rw [ite_eq_left lp]
    by_cases rq : q.Prime
    · rw [ite_eq_left rq];omega
    obtain ⟨b,vb,_⟩ := (block_time [] [] q hq).2 rq
    rw [ite_eq_right rq];omega
  obtain ⟨b,vb,_⟩ := (block_time [] [] p hp).2 lp
  rw [ite_eq_right lp];omega

theorem layer_le (hp : 1≤p) (hq : 2≤q) (e : p+q=n) :
    layer p q ≤ (p-1)*(4*n^3) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero => simp [layer]
    | succ p =>
      rw [layer,Nat.succ_sub_one,Nat.succ_mul]
      have h := turn_le (by omega : 2≤p+2) hq e
      have y := ih (q:=q+1) (by omega) (by omega) (by omega)
      rw [Nat.succ_sub_one] at y
      split <;> omega

theorem width_le (k : ℕ) : width k ≤ 4*(2*k+4)^4 := by
  have h := layer_le (p:=2*k+2) (q:=2) (by omega) (by omega) (n:=2*k+4) (by omega)
  apply h.trans
  apply (Nat.mul_le_mul_right _ (show 2*k+2-1≤2*k+4 by omega)).trans
  exact le_of_eq (by ring)

end New18.Tick
#print axioms New18.Tick.turn_le
#print axioms New18.Tick.width_le
