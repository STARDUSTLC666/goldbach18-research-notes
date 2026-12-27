import HeadSteps
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
namespace New18.Head
open Motion
theorem advance (l r : Tape) (u s a b : ℕ) :
    Box (inner l r (u+1) s a (b+1)) (inner l r u (s+1) (a+1) b)
      (1+(s+(1+(b+1+(1+(1+(b+(1+(s+1))))))))) (-1) (-1) (s+b+3:ℤ) := by
  unfold inner
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [ws,List.cons_append,flipL]
  apply Trace.pad
  apply Trace.next (I1 _ _)
  apply Trace.next (Ls s _ _)
  apply Trace.next (L1 _ _)
  apply Trace.next (Bs (b+1) _ _)
  rw [ws,List.cons_append,flipR]
  apply Trace.next (B1 _ _)
  rw [zs,List.cons_append]
  apply Trace.next (M0 _ _)
  apply Trace.next (Gs b _ _)
  apply Trace.next (G1 _ _)
  apply Trace.next (Hs s _ _)
  exact H1 _ _
  · omega
  intro i j s0 t0
  repeat' apply And.intro
  all_goals omega

theorem wrapTrace (l r : Tape) (u s a : ℕ) :
    Box (inner l r (u+1) s a 0) (inner l r u (s+1) 0 a)
      (1+(s+(1+(1+(1+(a+1+(1+(1+(a+(1+(s+1))))))))))) (-1) (-1) (s+a+3:ℤ) := by
  unfold inner
  simp only [List.append_assoc,List.cons_append,List.nil_append,z0]
  rw [ws,List.cons_append,flipL]
  apply Trace.pad
  apply Trace.next (I1 _ _)
  apply Trace.next (Ls s _ _)
  apply Trace.next (L1 _ _)
  rw [ws,List.cons_append,flipR]
  apply Trace.next (B1 _ _)
  rw [flipL]
  apply Trace.next (M1 _ _)
  rw [show true::(w a ++ false::r) = w (a+1) ++ false::r by rfl]
  apply Trace.next (Fs (a+1) _ _)
  rw [flipR]
  apply Trace.next (F0 _ _)
  rw [zs,List.cons_append]
  apply Trace.next (M0 _ _)
  apply Trace.next (Gs a _ _)
  apply Trace.next (G1 _ _)
  apply Trace.next (Hs s _ _)
  exact H1 _ _
  · omega
  intro i j s0 t0
  repeat' apply And.intro
  all_goals omega

theorem doneTrace (l r : Tape) (t a : ℕ) :
    Box (inner l r 0 (t+1) a 0) (finish l r (t+3) a) (1+(t+1+(1+1))) (t+4:ℤ) 0 (t+4:ℤ) := by
  unfold inner finish
  simp only [List.append_assoc,List.cons_append,List.nil_append,w0,z0]
  rw [flipL]
  apply Trace.pad
  apply Trace.next (I0 _ _)
  apply Trace.next (As (t+1) _ _)
  apply Trace.next (A1 _ _)
  rw [ws,List.cons_append]
  exact K1 _ _
  · omega
  intro i j s0 t0
  repeat' apply And.intro
  all_goals omega

theorem failTrace (l r : Tape) (t a b : ℕ) :
    Box (inner l r 0 (t+1) a (b+1)) (trial l r (t+1) (a+(b+1))) (1+(t+1+(1+(1+(b+(1+a)))))) (t+a+b+5:ℤ) 0 (t+a+b+5:ℤ) := by
  unfold inner trial
  simp only [List.append_assoc,List.cons_append,List.nil_append,w0]
  rw [flipL]
  apply Trace.pad
  apply Trace.next (I0 _ _)
  apply Trace.next (As (t+1) _ _)
  apply Trace.next (A1 _ _)
  rw [zs,List.cons_append]
  apply Trace.next (K0 _ _)
  apply Trace.next (Ns b _ _)
  rw [ws,List.cons_append]
  apply Trace.next (N1 _ _)
  rw [show z (a+(b+1)) = z a ++ false::z b by
    induction a with
    | zero => rw [zero_add];rfl
    | succ a ih => rw [Nat.succ_add,zs,zs,List.cons_append,ih],List.append_assoc,List.cons_append]
  exact Fs a _ _
  · omega
  intro i j s0 t0
  repeat' apply And.intro
  all_goals omega

end New18.Head
#print axioms New18.Head.advance
#print axioms New18.Head.wrapTrace
