import TimeRecoil
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace New18.Room.Time32
open Orbit31

lemma trial_exit (l r : Tape) (t d : ℕ) (hd : 0<d) :
    ∃ k b, Path (trial l r t d) (finish l r k b) ∧ k+b=t+d+2 := by
  induction d generalizing t with
  | zero => omega
  | succ d ih =>
    have h := Tick.part_time l r (t+(d+1)+1) t (d+1) hd rfl
    by_cases v : d+1 ∣ t+(d+1)+1
    · rw [ite_eq_left v] at h
      exact ⟨_,_,⟨_,h⟩,by omega⟩
    rw [ite_eq_right v,Nat.add_sub_cancel] at h
    have pd : 0<d := by
      by_contra z
      rw [show d=0 by omega] at v
      exact v (one_dvd _)
    obtain ⟨k,b,⟨_,g⟩,e⟩ := ih (t+1) pd
    exact ⟨k,b,⟨_,h.next g⟩,by omega⟩

lemma inner_exit (l r : Tape) (t s a : ℕ) (hs : 1≤s) :
    ∃ k b, Path (inner l r t s a 0) (finish l r k b) ∧ k+b=t+s+a+2 := by
  have h := Tick.inner_time l r (a+1) t s a 0 rfl
  let v := (a+t)%(a+1)
  let u := a-v
  have vu : v+u=a := by
    have : v<a+1 := Nat.mod_lt _ (by omega)
    unfold u;omega
  let i := t+s-1
  have hi : t+s=i+1 := by unfold i;omega
  rw [hi,Nat.add_sub_cancel] at h
  by_cases e : u=0
  · change Track _ (inner l r 0 (i+1) v u) _ at h
    rw [e] at h
    exact ⟨_,_,⟨_,h.next (doneTrace l r i v)⟩,by omega⟩
  obtain ⟨b,q⟩ : ∃ b : ℕ,u=b+1 := ⟨u-1,by omega⟩
  change Track _ (inner l r 0 (i+1) v u) _ at h
  rw [q] at h
  obtain ⟨k,d,g,m⟩ := trial_exit l r (i+1) (v+(b+1)) (by omega)
  exact ⟨k,d,seq ⟨_,h.next (failTrace l r i v b)⟩ g,by omega⟩

lemma finish_next (l r : Tape) (k b : ℕ) :
    ∃ u v, Path (finish l r k b) (checkpoint u v) ∧
      marks u+marks v=marks l+marks r+k+b := by
  cases b with
  | zero =>
    exact ⟨w k ++ false::l,r,right (s:=.D) (a:=false) (b:=false) (t:=.O) rfl _ _,
      by simp;omega⟩
  | succ b =>
    obtain ⟨u,v,g,e,_⟩ := backward l (w (k+b+1) ++ false::r)
    exact ⟨u,false::v,seq (rewind _ _ _ _) g,by simp at e ⊢;omega⟩

lemma single_start (l r : Tape) :
    Path (step (checkpoint l (true::false::r))) (L .H (false::l) (true::true::r)) := by
  rw [checkpoint,rstep (show action .O true=(true,true,.M) from rfl)]
  apply seq (left (s:=.M) (a:=false) (b:=true) (t:=.G) rfl (true::false::l) r)
  exact left (s:=.G) (a:=true) (b:=true) (t:=.H) rfl _ _

lemma single_init (l r : Tape) (t s a : ℕ) :
    Path (step (checkpoint (z s ++ (w (t+1) ++ false::l)) (true::false::(w a ++ false::r))))
       (inner l r t (s+2) a 0) := by
  apply seq (single_start _ _)
  apply seq ⟨_,Hs (s+1) (w (t+1) ++ false::l)
    (true::true::(w a ++ false::r))⟩
  unfold inner
  simp only [List.append_assoc,List.cons_append,List.nil_append,z0]
  rw [ws t,ws a,List.cons_append,List.cons_append]
  exact left (s:=.H) (a:=true) (b:=false) (t:=.I) rfl _ _


lemma singleton_growth {y : Conf} (l r : Tape)
    (e : Land (step (checkpoint l (true::false::r))) y) :
    Rise (checkpoint l (true::false::r)) y := by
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
  obtain ⟨c,q,n,j⟩ := finish_next b v k d
  rw [e.eq (seq (seq (single_init b v t s a) f) n) rfl]
  left
  simp
  omega

lemma no_double {y : Conf} (l r : Tape)
    (g : Land (step (checkpoint l (true::true::false::r))) y) : False := by
  let a := R .M (true::false::l) (true::false::r)
  let b := R .F (true::true::false::l) (false::r)
  rw [checkpoint,rstep (show action .O true=(true,true,.M) from rfl)] at g
  apply g.exclude (fun z => z=a ∨ z=b) (.inl rfl)
  · rintro _ (rfl|rfl)
    · exact .inr (rstep (s:=.M) (a:=true) (b:=true) (t:=.F) rfl _ _)
    · exact .inl rfl
  rintro _ (rfl|rfl) <;> intro e <;> cases e

end New18.Room.Time32
#print axioms New18.Room.Time32.singleton_growth
#print axioms New18.Room.Time32.no_double
