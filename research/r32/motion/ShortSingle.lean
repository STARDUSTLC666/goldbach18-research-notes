import ShortSkip
set_option autoImplicit false
set_option maxHeartbeats 4100000
namespace New18.Room.Time32.Short
open Orbit31

lemma finish_same (l r : Tape) (k b : ℕ) (pos : 0<k+b) :
    ∃ u v, Path (finish l r k b) (checkpoint u v) ∧
      marks u+marks v=marks l+marks r+k+b ∧
      P (checkpoint u v)=P (checkpoint l (w (k+b) ++ false::r)) := by
  cases b with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      exact ⟨w (k+1) ++ false::l,r,right (s:=.D) (a:=false) (b:=false) (t:=.O) rfl _ _,
        by simp;omega,(cross l r k).symm⟩
  | succ b =>
    obtain ⟨u,v,g,e,_,j⟩ := backwards l (w (k+b+1) ++ false::r) rfl
    exact ⟨u,false::v,seq (rewind _ _ _ _) g,by simp at e ⊢;omega,j.symm⟩

lemma single_sum (l r : Tape) (s t a : ℕ) :
    P (checkpoint (z s ++ (w (t+1) ++ false::l)) (true::false::(w a ++ false::r))) ≤
      P (checkpoint l (w (t+s+a+4) ++ false::r)) := by
  have hi : height (z s ++ (w (t+1) ++ false::l)) true =
      (size l:ℤ)+t+s+2 := by
    change height (z s ++ true::(w t ++ false::l)) true = _
    rw [height_z,Control.norm_ones]
    simp [w,size];omega
  rw [P_ck,P_ck,show (w (t+s+a+4) ++ false::r).headD false=true from rfl,
    List.headD_cons,hi]
  simp [height]
  have z : (0:ℤ) ≤ (s:ℤ)*s+2*s*(t:ℤ)+2*s*(size l:ℤ)+7*s+4*t+4*(size l:ℤ) := by
    positivity
  linarith

lemma single_up {y : Conf} (l r : Tape)
    (e : Land (step (checkpoint l (true::false::r))) y) :
    Up (checkpoint l (true::false::r)) y := by
  rcases split_zeros l with hl|⟨s,u,rfl⟩
  · have g := e.pass (single_start l r)
    have h : norm (false::l)=norm [] := by change push false (norm l)=[];rw [hl];rfl
    rw [same_L h] at g
    exfalso
    apply g.exclude (fun z => ∃ t,z=L .H [] t) ⟨_,rfl⟩
    · rintro _ ⟨t,rfl⟩
      exact ⟨false::t,rfl⟩
    rintro _ ⟨t,rfl⟩
    intro d;cases d
  obtain ⟨t,b,hy,_⟩ := split_ones u
  obtain ⟨a,v,hr,_⟩ := split_ones r
  rw [same_left (norm_append (norm_cons hy true) (z s)),
    same_right (norm_cons (norm_cons hr false) true)] at e ⊢
  obtain ⟨k,d,f,m⟩ := inner_exit b v t (s+2) a (by omega)
  obtain ⟨c,q,n,j,p⟩ := finish_same b v k d (by omega)
  rw [e.eq (seq (seq (single_init b v t s a) f) n) rfl]
  left
  constructor
  · simp;omega
  rw [p,m]
  rw [show t+(s+2)+a+2=t+s+a+4 by omega]
  exact (single_sum b v s t a).trans (by omega)

end New18.Room.Time32.Short
#print axioms New18.Room.Time32.Short.single_up

