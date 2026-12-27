import ShortMoment
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace New18.Room.Time32.Short
open Orbit31

def T (x : Conf) : ℤ := P x + 2*(here x).1

def Up (x y : Conf) : Prop :=
  (mass x<mass y ∧ P x ≤ P y + 4*(mass x:ℤ)+4) ∨
  mass x=mass y ∧ (T x<T y ∨ T x=T y ∧
    x.h=true ∧ (y.h=false ∨ x.l.length < y.l.length))

lemma cross (l r : Tape) (k : ℕ) :
    P (checkpoint l (w (k+1) ++ false::r)) =
    P (checkpoint (w (k+1) ++ false::l) r) := by
  rw [P_ck,P_ck,height_w,show (w (k+1) ++ false::r).headD false=true from rfl]
  simp [height]
  ring

lemma edge (l r : Tape) (h : r.headD false=true) :
    P (checkpoint (false::l) r)=P (checkpoint l (false::r)) := by
  rw [P_ck,P_ck,h]
  simp [height]
  ring

lemma backwards (l r : Tape) (v : r.headD false=true) :
    ∃ a b : Tape, Path (recoil l r) (checkpoint a (false::b)) ∧
      marks a+marks b=marks l+marks r ∧
      frame a (false::b)=mark l false (lead r) ∧
      P (checkpoint l r)=P (checkpoint a (false::b)) := by
  generalize e : l.length = k
  induction k using Nat.strong_induction_on generalizing l r with
  | ind k ih =>
    obtain ⟨n,t,g,h⟩ := split_ones l
    have eq := marks_eq g
    rw [show recoil l r = recoil (w n ++ false::t) r from same_L g _ _,
      ←mark_norm l,g,mark_norm,same_left g]
    cases n with
    | zero =>
      exact ⟨t,r,return_zero _ _,by simp at eq;omega,rfl,edge _ _ v⟩
    | succ n =>
      obtain ⟨a,b,u,z,j,p⟩ := ih t.length (by omega) t (w (n+1) ++ false::r) rfl rfl
      rw [lead_w] at j
      rw [mark_run]
      exact ⟨a,b,seq (return_ones _ _ _) u,by simp at z eq;omega,j,(cross _ _ n).symm.trans p⟩

lemma ahead (l r : Tape) (k : ℕ) :
    Up (checkpoint l (w (k+1) ++ false::r)) (checkpoint (w (k+1) ++ false::l) r) := by
  right
  refine ⟨by simp;omega,?_⟩
  unfold T
  rw [cross,here_ck,here_ck,one_frame]
  have g := size_jump l k
  unfold frame
  split
  · rw [mark_run]
    exact .inr ⟨rfl,rfl,.inr g⟩
  left
  have v := lt_of_le_of_lt (mark_le l false (k+1)).1 g
  simp only
  omega

lemma block_up {y : Conf} (l r : Tape) (k : ℕ) (lo : 2≤k)
    (g : Land (step (checkpoint l (w (k+1) ++ false::r))) y) :
    Up (checkpoint l (w (k+1) ++ false::r)) y := by
  obtain ⟨d,a,_,_,_,h,u⟩ := Tick.scanned l r k 0 (k-1)
    (by omega) (by omega) (by intro b t f;omega)
  let v := (Tick.scan k 0 (k-1)).1
  change v+d=k+2 at h
  have p : Land (finish l r v (d-1)) y := g.pass ⟨_,(initTrace l r k lo).next u⟩
  by_cases one : d=1
  · rw [one,show v=k+1 by omega] at p
    have z : Path (finish l r (k+1) 0) (checkpoint (w (k+1) ++ false::l) r) :=
      right (s:=.D) (a:=false) (b:=false) (t:=.O) rfl _ _
    rw [p.eq z rfl]
    exact ahead _ _ _
  obtain ⟨b,eb⟩ : ∃ b : ℕ, d-1=b+1 := ⟨d-2,by omega⟩
  rw [eb] at p
  have q := p.pass (rewind l r v b)
  rw [show v+b+1=k+1 by omega] at q
  obtain ⟨c,t,w,e,j,pq⟩ := backwards l (w (k+1) ++ false::r) rfl
  rw [q.eq w rfl]
  right
  refine ⟨by simp at e ⊢;omega,.inr ?_⟩
  rw [lead_w] at j
  unfold T
  rw [pq,here_ck,here_ck,one_frame,j]
  exact ⟨rfl,rfl,.inl rfl⟩


end New18.Room.Time32.Short
#print axioms New18.Room.Time32.Short.block_up
