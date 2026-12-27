import Rules
namespace New18
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem initTrace (l r : Tape) (n : ℕ) (hn : 2 ≤ n) :
    Track (step (entry l r n)) (trial l r 0 (n-1)) n := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
  unfold entry trial
  simp only [List.append_assoc]
  rw [ws,List.cons_append, rstep (show action .O true = (true,true,.M) from rfl)]
  rw [ws,List.cons_append]
  have v := (M1 (true::false::l) (w (k+1) ++ false::r)).next (Fs (k+1) _ _)
  rw [Nat.add_comm 1] at v
  exact v

theorem beginBlock : InitLaw := by
  intro l r n h
  have tr := initTrace l r n h
  exact onward (move _) (tr.go (by intro e; cases e))

theorem startTrace (l r : Tape) (t b : ℕ) :
    Track (trial l r t (b+1)) (inner l r t 1 0 b) (1+(1+(b+(1+1)))) := by
  unfold trial inner
  simp only [List.append_assoc]
  rw [flipR]
  refine Track.next (F0 _ _) ?_
  rw [zs,List.cons_append]
  refine Track.next (M0 _ _) ?_
  refine Track.next (Gs b _ _) ?_
  rw [ws,List.cons_append]
  refine Track.next (G1 _ _) ?_
  rw [ws,List.cons_append]
  exact H1 _ _

theorem beginTrial : StartLaw := by
  intro l r t b
  exact (startTrace l r t b).go (by intro e; cases e)

theorem advance (l r : Tape) (u s a b : ℕ) :
    Track (inner l r (u+1) s a (b+1)) (inner l r u (s+1) (a+1) b)
      (1+(s+(1+(b+1+(1+(1+(b+(1+(s+1))))))))) := by
  unfold inner
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [ws,List.cons_append,flipL]
  refine Track.next (I1 _ _) ?_
  refine Track.next (Ls s _ _) ?_
  refine Track.next (L1 _ _) ?_
  refine Track.next (Bs (b+1) _ _) ?_
  rw [ws,List.cons_append,flipR]
  refine Track.next (B1 _ _) ?_
  rw [zs,List.cons_append]
  refine Track.next (M0 _ _) ?_
  refine Track.next (Gs b _ _) ?_
  refine Track.next (G1 _ _) ?_
  refine Track.next (Hs s _ _) ?_
  exact H1 _ _

theorem wrapTrace (l r : Tape) (u s a : ℕ) :
    Track (inner l r (u+1) s a 0) (inner l r u (s+1) 0 a)
      (1+(s+(1+(1+(1+(a+1+(1+(1+(a+(1+(s+1))))))))))) := by
  unfold inner
  simp only [List.append_assoc,List.cons_append,List.nil_append,z0]
  rw [ws,List.cons_append,flipL]
  refine Track.next (I1 _ _) ?_
  refine Track.next (Ls s _ _) ?_
  refine Track.next (L1 _ _) ?_
  rw [ws,List.cons_append,flipR]
  refine Track.next (B1 _ _) ?_
  rw [flipL]
  refine Track.next (M1 _ _) ?_
  rw [show true::(w a ++ false::r) = w (a+1) ++ false::r by rfl]
  refine Track.next (Fs (a+1) _ _) ?_
  rw [flipR]
  refine Track.next (F0 _ _) ?_
  rw [zs,List.cons_append]
  refine Track.next (M0 _ _) ?_
  refine Track.next (Gs a _ _) ?_
  refine Track.next (G1 _ _) ?_
  refine Track.next (Hs s _ _) ?_
  exact H1 _ _

theorem iteration : IterLaw := by
  intro l r u s a b _
  cases b with
  | zero =>
    rw [ite_eq_left rfl]
    exact (wrapTrace l r u s a).go (by intro e; cases e)
  | succ b =>
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    exact (advance l r u s a b).go (by intro e; cases e)

theorem doneTrace (l r : Tape) (t a : ℕ) :
    Track (inner l r 0 (t+1) a 0) (finish l r (t+3) a) (1+(t+1+(1+1))) := by
  unfold inner finish
  simp only [List.append_assoc,List.cons_append,List.nil_append,w0,z0]
  rw [flipL]
  refine Track.next (I0 _ _) ?_
  refine Track.next (As (t+1) _ _) ?_
  refine Track.next (A1 _ _) ?_
  rw [ws,List.cons_append]
  exact K1 _ _

theorem failTrace (l r : Tape) (t a b : ℕ) :
    Track (inner l r 0 (t+1) a (b+1)) (trial l r (t+1) (a+(b+1))) (1+(t+1+(1+(1+(b+(1+a)))))) := by
  unfold inner trial
  simp only [List.append_assoc,List.cons_append,List.nil_append,w0]
  rw [flipL]
  refine Track.next (I0 _ _) ?_
  refine Track.next (As (t+1) _ _) ?_
  refine Track.next (A1 _ _) ?_
  rw [zs,List.cons_append]
  refine Track.next (K0 _ _) ?_
  refine Track.next (Ns b _ _) ?_
  rw [ws,List.cons_append]
  refine Track.next (N1 _ _) ?_
  rw [show z (a+(b+1)) = z a ++ false::z b by
    induction a with
    | zero => rw [zero_add];rfl
    | succ a ih => rw [Nat.succ_add,zs,zs,List.cons_append,ih],List.append_assoc,List.cons_append]
  exact Fs a _ _

theorem endTrial : EndLaw := by
  intro l r t a b
  cases b with
  | zero =>
    rw [ite_eq_left rfl]
    exact (doneTrace l r t a).go (by intro e; cases e)
  | succ b =>
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    exact (failTrace l r t a b).go (by intro e; cases e)
end New18
#print axioms New18.iteration
#print axioms New18.endTrial
