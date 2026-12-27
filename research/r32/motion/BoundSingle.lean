import BoundLoop
/-! Even the malformed singleton block is harmless. Its initial M0 step
can expose another run on the right. The remainder-loop law therefore
has to be invoked with arbitrary initial counter, not just counter zero. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace New18.Room.Orbit31
open Control

lemma trial_exit (l r : Tape) (t d : ℕ) (hd : 0<d) :
    ∃ k b, Go (trial l r t d) (finish l r k b) ∧ k+b=t+d+2 := by
  induction d generalizing t with
  | zero => omega
  | succ d ih =>
    have h := trial_division beginTrial iteration endTrial l r (t+(d+1)+1) t (d+1) hd rfl
    by_cases v : d+1 ∣ t+(d+1)+1
    · rw [ite_eq_left v] at h
      exact ⟨_,_,h,by omega⟩
    rw [ite_eq_right v,Nat.add_sub_cancel] at h
    have pd : 0<d := by
      by_contra z
      rw [show d=0 by omega] at v
      exact v (one_dvd _)
    obtain ⟨k,b,g,e⟩ := ih (t+1) pd
    exact ⟨k,b,chain h g,by omega⟩

lemma inner_exit (l r : Tape) (t s a : ℕ) (hs : 1≤s) :
    ∃ k b, Go (inner l r t s a 0) (finish l r k b) ∧ k+b=t+s+a+2 := by
  have h := remainder_loop iteration l r (a+1) t s a 0 hs rfl
  let v := (a+t)%(a+1)
  let u := a-v
  have vu : v+u=a := by
    have : v<a+1 := Nat.mod_lt _ (by omega)
    unfold u;omega
  let i := t+s-1
  have hi : t+s=i+1 := by unfold i;omega
  rw [hi,Nat.add_sub_cancel] at h
  have q := endTrial l r i v u
  by_cases e : u=0
  · rw [ite_eq_left e] at q
    exact ⟨_,_,chain h q,by omega⟩
  rw [ite_eq_right e] at q
  obtain ⟨k,b,g,m⟩ := trial_exit l r (i+1) (v+u) (by omega)
  exact ⟨k,b,chain (chain h q) g,by omega⟩

lemma finish_next (l r : Tape) (k b : ℕ) :
    ∃ u v, Go (finish l r k b) (checkpoint u v) ∧
      marks u+marks v=marks l+marks r+k+b := by
  cases b with
  | zero =>
    exact ⟨w k ++ false::l,r,into (s:=.D) (a:=false) (b:=false) (t:=.O) rfl _ _,
      by simp;omega⟩
  | succ b =>
    obtain ⟨u,v,g,e⟩ := recoil_done l (w (k+b+1) ++ false::r)
    exact ⟨u,false::v,chain (rewind _ _ _ _) g,by simp at e ⊢;omega⟩

lemma single_start (l r : Tape) :
    Go (checkpoint l (true::false::r)) (L .H (false::l) (true::true::r)) := by
  apply chain (into (s:=.O) (a:=true) (b:=true) (t:=.M) rfl (false::l) (false::r))
  apply chain (back (s:=.M) (a:=false) (b:=true) (t:=.G) rfl (true::false::l) r)
  exact back (s:=.G) (a:=true) (b:=true) (t:=.H) rfl _ _

lemma single_init (l r : Tape) (t s a : ℕ) :
    Go (checkpoint (z s ++ (w (t+1) ++ false::l)) (true::false::(w a ++ false::r)))
       (inner l r t (s+2) a 0) := by
  apply chain (single_start _ _)
  apply chain ((Hs (s+1) (w (t+1) ++ false::l)
    (true::true::(w a ++ false::r))).go (by intro h;cases h))
  unfold inner
  simp only [List.append_assoc,List.cons_append,List.nil_append,z0]
  rw [ws t,ws a,List.cons_append,List.cons_append]
  exact back (s:=.H) (a:=true) (b:=false) (t:=.I) rfl _ _

variable {x : Conf} {M : ℕ}

lemma Top.no_single (p : Top x M) (l r : Tape)
    (e : High x M l (true::false::r)) : False := by
  rcases split_zeros l with hl|⟨s,y,rfl⟩
  · have g := chain e.1 (single_start l r)
    have h : norm (false::l)=norm [] := by change push false (norm l)=[];rw [hl];rfl
    rw [same_L h] at g
    exact p.no_H _ g
  obtain ⟨t,u,hy,_⟩ := split_ones y
  obtain ⟨a,v,hr,_⟩ := split_ones r
  have g := e.1
  rw [same_left (norm_append (norm_cons hy true) (z s)),
    same_right (norm_cons (norm_cons hr false) true)] at g
  have ig := chain g (single_init u v t s a)
  obtain ⟨k,b,f,m⟩ := inner_exit u v t (s+2) a (by omega)
  obtain ⟨c,d,n,j⟩ := finish_next u v k b
  have h := p.cap c d (chain (chain ig f) n)
  have ay := marks_eq hy
  have ar := marks_eq hr
  have ae := e.2
  simp at ay ar ae
  omega

end New18.Room.Orbit31
#print axioms New18.Room.Orbit31.Top.no_single
