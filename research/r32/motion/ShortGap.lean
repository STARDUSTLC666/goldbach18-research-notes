import ShortSkip
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace New18.Room.Time32.Short
open Orbit31

lemma shorter (l r : Tape) (n : ℕ) :
    Up (checkpoint l (false::(w (n+2) ++ false::r)))
      (checkpoint (false::l) (w (n+1) ++ false::true::r)) := by
  right
  refine ⟨by simp;omega,.inl ?_⟩
  unfold T
  rw [here_ck,here_ck,zero_frame,one_frame,mark,P_ck,P_ck,
      show (w (n+1) ++ false::true::r).headD false=true from rfl]
  simp [height]
  linarith

lemma shift (l r : Tape) :
    Up (checkpoint l (false::true::false::r)) (checkpoint (false::true::false::l) r) := by
  right
  refine ⟨by simp;omega,.inl ?_⟩
  have dp : P (checkpoint l (false::true::false::r)) ≤
      P (checkpoint (false::true::false::l) r)+2 := by
    rw [P_ck,P_ck,show height (false::true::false::l) (r.headD false)=(size l:ℤ)+1+2 from height_z 1 (false::l) _]
    have h := height_hi l false
    have k := mul_le_mul_of_nonneg_right h
      (show (0:ℤ) ≤ (marks l:ℤ)+marks r+1 by omega)
    simp [size] at k ⊢
    linarith
  have da : (here (checkpoint l (false::true::false::r))).1+2 ≤
      (here (checkpoint (false::true::false::l) r)).1 := by
    rw [here_ck,here_ck,zero_frame]
    have e : size (true::false::l)=size l+2 := size_append 0 l
    unfold frame
    split
    · rw [mark];exact e.ge
    exact e.ge.trans (size_push _)
  unfold T
  omega

lemma empty_near (l r : Tape) (n : ℕ) :
    Up (checkpoint (z n ++ true::false::l) (false::false::r))
      (checkpoint (false::true::l) (w (n+2) ++ r)) := by
  left
  refine ⟨by simp,?_⟩
  have h : (norm (false::l)).length ≤ (norm l).length + 1 := by
    change (push false (norm l)).length ≤ _
    cases norm l <;> simp [push]
  have ww : ((norm (false::l)).length:ℤ) ≤ (norm l).length+1 := by omega
  have g := mul_le_mul_of_nonneg_right ww
    (show (0:ℤ) ≤ (marks l:ℤ)+marks r+1 by omega)
  rw [P_ck,P_ck,height_z,
    show height (false::true::l) ((w (n+2) ++ r).headD false)=
      ((norm l).length:ℤ)+1+2 from height_z 1 l _]
  simp
  have p : (0:ℤ) ≤ (n:ℤ)*n + 2*n*(norm l).length + 11*n + 4*(norm l).length := by positivity
  linarith

lemma empty_far (l r : Tape) (a k n : ℕ) :
    Up (checkpoint (z n ++ true::(w (k+1) ++ false::(w a ++ false::l))) (false::false::r))
      (checkpoint (false::l) (w a ++ (w (k+1) ++ false::true::(w (n+2) ++ r)))) := by
  left
  refine ⟨by simp;omega,?_⟩
  have h : (size l:ℤ) ≤ size (false::l) := by exact_mod_cast size_push l
  have g := mul_le_mul_of_nonneg_right h
    (show (0:ℤ) ≤ (marks l:ℤ)+marks r+a+k+n+4 by omega)
  have hd : (w a ++ (w (k+1) ++ false::true::(w (n+2) ++ r))).headD false=true := by
    cases a <;> rfl
  have hm : ((norm (w (k+1) ++ false::(w a ++ false::l))).length:ℤ) ≤
      (size l:ℤ)+a+k+2 := by
    rw [Control.norm_ones,List.length_append,
      show (norm (false::(w a ++ false::l))).length=size (w a ++ false::l) from rfl]
    cases a with
    | zero =>
      have t := size_twice l
      simp [w];omega
    | succ a =>
      rw [size_append]
      simp [w];omega
  have u := mul_le_mul_of_nonneg_right hm
    (show (0:ℤ) ≤ (marks l:ℤ)+marks r+a+k+2 by omega)
  rw [P_ck,P_ck,height_z,hd]
  simp [height]
  have p : (0:ℤ) ≤ 2*(a:ℤ)*n+2*k*(n:ℤ)+(n:ℤ)*n+2*n*(size l:ℤ)+
       4*a+2*k+11*n+4*(size l:ℤ) := by positivity
  linarith

lemma empty_up {y : Conf} (l r : Tape)
    (e : Land (step (checkpoint l (false::false::r))) y) :
    Up (checkpoint l (false::false::r)) y := by
  have f := e.pass (open_gap l r)
  rcases split_zeros l with h|⟨n,t,rfl⟩
  · have z : norm (false::false::l)=norm [] := by
      change push false (push false (norm l))=[]
      rw [h];rfl
    rw [same_L z] at f
    exfalso
    apply f.exclude (fun b => ∃ u,b=L .P [] u) ⟨_,rfl⟩
    · rintro _ ⟨u,rfl⟩
      exact ⟨true::u,rfl⟩
    rintro _ ⟨u,rfl⟩
    intro a;cases a
  have d := f.pass (fill_gap t r n)
  obtain ⟨m,u,g,_⟩ := split_ones t
  rw [same_L g] at d
  rw [same_left (norm_append (norm_cons g true) (z n))]
  cases m with
  | zero =>
    rw [d.eq (skip_one _ _) rfl]
    exact empty_near u r n
  | succ k =>
    obtain ⟨a,v,h,_⟩ := split_ones u
    have p := norm_append (norm_cons h false) (w (k+1))
    rw [same_L p] at d
    rw [same_left (norm_append (norm_cons p true) (z n)),d.eq (skip_many _ _ _ _) rfl]
    exact empty_far v r a k n

end New18.Room.Time32.Short
#print axioms New18.Room.Time32.Short.shorter
#print axioms New18.Room.Time32.Short.shift
#print axioms New18.Room.Time32.Short.empty_up
