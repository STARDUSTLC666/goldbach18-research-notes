import TickMarks
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace New18.Tick
open Control
variable {p q t d n : ℕ}

theorem part_near (l r : Tape) (e : t+d+1=n) (hd : 0<d) :
    Near (trial l r t d) (part n t d) (3*n+10) := by
  have a : At (trial l r t d) (inner l r t 1 0 (d-1)) (d+3) := by
    have h := startTrace l r t (d-1)
    rw [Nat.sub_add_cancel hd] at h
    unfold At
    convert (h.erase (by intro x; cases x)).1 using 2
    omega
  have b := (shallow (by omega : d+3≤2*n+7) _).thenAt a (innerMark _ _ _ _ _ _ le_rfl)
    (inside_near _ _ _ _ _ _ n le_rfl (by omega))
  unfold part
  exact b.pad (by split <;> omega)

theorem scan_near (l r : Tape) (e : t+d+1=n) (hd : 0<d) :
    Near (trial l r t d) (scan n t d).2 (3*n+10) := by
  induction d generalizing t with
  | zero => omega
  | succ d ih =>
    have a := part_near l r e hd
    rw [scan]
    split
    · exact a
    rename_i no
    have x : 0<d := by
      by_contra! v
      rw [show d=0 by omega] at no
      exact no (one_dvd n)
    have h := part_time l r n t (d+1) hd e
    rw [ite_eq_right no,Nat.add_sub_cancel] at h
    exact a.thenAt (h.erase (by intro x;cases x)).1 (trialMark _ _ _ _ x)
      (ih (t:=t+1) (by omega) x)

theorem block_near (l r : Tape) (hn : 2≤n) : Near (entry l r n) (blockCost n) (3*n+10) := by
  have a : At (entry l r n) (trial l r 0 (n-1)) (1+n) := by
    rw [At,run_add]
    exact ((initTrace l r n hn).erase (by intro x;cases x)).1
  unfold blockCost
  exact (shallow (by omega) _).thenAt a (trialMark _ _ _ _ (by omega))
    (scan_near _ _ (by omega) (by omega))

theorem turn_near (hp : 2≤p) (hq : 2≤q) :
    Near (pair p q) (turn p q) (6*(p+q)+22) := by
  rw [←at_pair p q]
  have a := block_near [false] (rtape q) hp
  have b := block_near (ltape p) (z 2) hq
  unfold turn
  by_cases lp : p.Prime
  · rw [ite_eq_left lp,← Nat.add_assoc]
    have h := join ((block_time [false] (rtape q) p hp).1 lp) (second p q)
    apply Near.thenAt (a.pad (by omega)) h (enterMark _ _ _)
    by_cases rq : q.Prime
    · rw [ite_eq_left rq]
      exact b.pad (by omega)
    obtain ⟨c,t,_⟩ := (block_time [] [] q hq).2 rq
    rw [ite_eq_right rq]
    exact b.pad (by omega)
  obtain ⟨c,t,_⟩ := (block_time [] [] p hp).2 lp
  rw [ite_eq_right lp]
  exact a.pad (by omega)

end New18.Tick
#print axioms New18.Tick.turn_near
