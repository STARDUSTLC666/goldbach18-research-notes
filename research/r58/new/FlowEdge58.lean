import FlowLocal57
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow58
open Head Rotor34 Flow41 Orbit31 Control Contact36
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}


lemma low_empty (v : Box X Y n d l h) (z : c < l) :
    journal X c n=[] := absent fun _ y => by have := v.fits y.le;omega

lemma outbound (u : 0 < n) (a : shift X n=n) :
    journal X 0 n=[token X] := by
  obtain ⟨n,rfl⟩ : ∃ k,n=1+k := ⟨n-1,by omega⟩
  rw [join,absent (x:=run step X 1) (c:=0-shift X 1) (n:=n) ?_,List.append_nil]
  · rfl
  intro i v e
  have q := Contact36.span X (show 1+i ≤ 1+n by omega)
  rw [shift_add,e] at q
  omega

/-- The one-step overshoot to the left occurs only at the end. -/
def Safe (X Y : Conf) (n : ℕ) (d l : ℤ) :=
  run step X n=Y ∧ shift X n=d ∧ ∀ i<n, l ≤ shift X i

lemma via (v : Box X Y m d l h) (w : Safe Y Z n e f) :
    Safe X Z (m+n) (d+e) (min l (d+f)) := by
  refine ⟨by rw [run_add,v.reach,w.1],by rw [shift_add,v.reach,v.net,w.2.1],?_⟩
  intro i u
  by_cases z : i≤m
  · exact (min_le_left _ _).trans (v.fits z).1
  have y := w.2.2 (i-m) (by omega)
  rw [show i=m+(i-m) by omega,shift_add,v.net,v.reach];omega

lemma final_step (v : Box X Y 1 d l h) : Safe X Y 1 d 0 :=
  ⟨v.reach,v.net,fun i u => by rw [show i=0 by omega,shift]⟩

lemma pad (v : Safe X Y n d l) (a : d=e) (b : f≤l) : Safe X Y n e f :=
  ⟨v.1,v.2.1.trans a,fun i w => b.trans (v.2.2 i w)⟩

lemma earlyAdvance (l r : Tape) (u s a b : ℕ) :
    Safe (inner l r (u+1) s a (b+1)) (inner l r u (s+1) (a+1) b)
      (1+(s+(1+(b+1+(1+(1+(b+(1+(s+1))))))))) (-1) 0 := by
  unfold inner
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [ws,List.cons_append,flipL]
  apply pad
  apply via (Head.I1 _ _)
  apply via (Head.Ls s _ _)
  apply via (Head.L1 _ _)
  apply via (Head.Bs (b+1) _ _)
  rw [ws,List.cons_append,flipR]
  apply via (Head.B1 _ _)
  rw [zs,List.cons_append]
  apply via (Head.M0 _ _)
  apply via (Head.Gs b _ _)
  apply via (Head.G1 _ _)
  apply via (Head.Hs s _ _)
  exact final_step (Head.H1 _ _)
  · omega
  omega

lemma earlyWrap (l r : Tape) (u s a : ℕ) :
    Safe (inner l r (u+1) s a 0) (inner l r u (s+1) 0 a)
      (1+(s+(1+(1+(1+(a+1+(1+(1+(a+(1+(s+1))))))))))) (-1) 0 := by
  unfold inner
  simp only [List.append_assoc,List.cons_append,List.nil_append,z0]
  rw [ws,List.cons_append,flipL]
  apply pad
  apply via (Head.I1 _ _)
  apply via (Head.Ls s _ _)
  apply via (Head.L1 _ _)
  rw [ws,List.cons_append,flipR]
  apply via (Head.B1 _ _)
  rw [flipL]
  apply via (Head.M1 _ _)
  rw [show true::(w a ++ false::r) = w (a+1) ++ false::r by rfl]
  apply via (Head.Fs (a+1) _ _)
  rw [flipR]
  apply via (Head.F0 _ _)
  rw [zs,List.cons_append]
  apply via (Head.M0 _ _)
  apply via (Head.Gs a _ _)
  apply via (Head.G1 _ _)
  apply via (Head.Hs s _ _)
  exact final_step (Head.H1 _ _)
  · omega
  omega

end New18.Room.Flow58
#print axioms New18.Room.Flow58.earlyAdvance
#print axioms New18.Room.Flow58.earlyWrap
