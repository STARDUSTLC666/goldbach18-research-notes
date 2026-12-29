import Locality
/-! Generated from the R99 path lemmas by generate.py. The finite
control, the uninterrupted trace and all row configurations are shared. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace TM16.Bridge
open ZeroStart S

def delay_alarm : Zipper S → Bool
  | ⟨Q,_,true::r⟩ => !(r.getD 1 false)
  | _ => false

def delay_watch (x : Zipper S) : Option (Zipper S) :=
  if delay_alarm x then none else tick prog x

variable {i j : S} {a b : Bool}
theorem delay_free (h : safe i a=true) (l r : Bits) : delay_alarm ⟨i,l,a::r⟩=false := by
  cases i <;> cases a <;> first | rfl | contradiction

theorem delay_goRight (h : InstrOK i a (b,true,j)) (l r : Bits) :
    Path delay_watch ⟨i,l,a::r⟩ ⟨j,b::l,r⟩ := by
  apply ZeroStart.Path.step
  rw [delay_watch,delay_free h.2]
  change (prog i a).map _ = _
  rw [h.1]
  rfl

theorem delay_goLeft (h : InstrOK i a (b,false,j)) (l r : Bits) :
    Path delay_watch ⟨i,l,a::r⟩ (Lpos j l (b::r)) := by
  apply ZeroStart.Path.step
  rw [delay_watch,delay_free h.2]
  change (prog i a).map _ = _
  rw [h.1]
  rfl

theorem delay_wrapRight (l r : Bits) :
    Path delay_watch ⟨M,l,false::true::r⟩ ⟨O,false::l,true::r⟩ :=
  ZeroStart.Path.step rfl

theorem delay_returnOK (l r : Bits) :
    Path delay_watch ⟨Q,l,true::true::true::r⟩ (Lpos M l (false::true::true::r)) :=
  ZeroStart.Path.step rfl

theorem delay_goAcross (h : InstrOK i a (b,true,i)) (n : Nat) (l r : Bits) :
    Path delay_watch ⟨i,l,pad a n r⟩ ⟨i,pad b n l,r⟩ := by
  induction n generalizing l with
  | zero => exact ZeroStart.Path.refl _ _
  | succ n ih =>
    rw [pad_s]
    have v := ih (b::l)
    rw [pad_append] at v
    exact (delay_goRight h _ _).trans v

theorem delay_goBack (h : InstrOK i a (b,false,i)) (n : Nat) (l r : Bits) :
    Path delay_watch (Lpos i (pad a n l) r) (Lpos i l (pad b n r)) := by
  induction n generalizing r with
  | zero => exact ZeroStart.Path.refl _ _
  | succ n ih =>
    rw [pad_s]
    have v := ih (b::r)
    rw [pad_append] at v
    exact (delay_goLeft h _ _).trans v
variable {q : Labels S} {c : Code}

structure delay_Rotor (q : Labels S) (c : Code) : Prop where
  count : InstrOK q.i c.x (c.z,true,q.l)
  leave : InstrOK q.i (!c.x) (!c.x,true,q.a)
  initialRun : InstrOK q.l c.r (!c.z,true,q.l)
  middle : InstrOK q.l (!c.r) (c.w,true,q.f)
  advance : InstrOK q.f c.v (!c.w,true,q.f)
  turn : InstrOK q.f (!c.v) (c.u,false,q.m)
  wrap : ∃ y, (∀ l r, Path delay_watch ⟨q.m,l,c.w::c.u::r⟩ ⟨y,c.w::l,c.u::r⟩) ∧
    InstrOK y c.u (!c.w,true,q.b)
  reenter : InstrOK q.m (!c.w) (!c.v,false,q.g)
  erase : InstrOK q.b c.u (!c.w,true,q.b)
  beginTrial : InstrOK q.b (!c.u) (!c.u,false,q.entry)
  first : InstrOK q.entry (!c.w) (!c.v,false,q.g)
  restoreR : InstrOK q.g (!c.w) (c.v,false,q.g)
  divide : InstrOK q.g c.w (!c.r,false,q.h)
  restoreL : InstrOK q.h (!c.z) (c.r,false,q.h)
  again : InstrOK q.h c.z (c.r,false,q.i)
  finishL : InstrOK q.a c.r (c.x,true,q.a)
  see : InstrOK q.a (!c.r) (c.z,true,q.k)
  enterNext : InstrOK q.k c.v (c.w,true,q.n)
  clear : InstrOK q.n c.v (!c.w,true,q.n)
  last : InstrOK q.n (!c.v) (!c.w,true,q.b)

theorem delay_rebuild (h : delay_Rotor q c) (a b s t : Nat) (l r : Bits) :
    Path delay_watch (swept q c a b s t l r) (ringPos q c a b (s+1) t l r) := by
  unfold swept ringPos
  rw [pad_s c.r]
  apply (delay_goBack h.restoreR b _ _).trans
  apply (delay_goLeft h.divide _ _).trans
  apply (delay_goBack h.restoreL s _ _).trans
  exact delay_goLeft h.again _ _

theorem delay_launch (h : delay_Rotor q c) (e t : Nat) (l r : Bits) :
    Path delay_watch (trial q c e t l r) (ringPos q c 0 e 1 t l r) := by
  unfold trial
  rw [pad_s]
  apply (delay_goLeft h.beginTrial _ _).trans
  apply (delay_goLeft h.first _ _).trans
  exact delay_rebuild h 0 e 0 t l r

theorem delay_depart (h : delay_Rotor q c) (a b s t : Nat) (l r : Bits) :
    Path delay_watch (ringPos q c a b s (t+1) l r) (forward q c a b s t l r) := by
  unfold ringPos ZeroStart.guard
  rw [pad_s c.x]
  apply (delay_goRight h.count _ _).trans
  apply (delay_goAcross h.initialRun s _ _).trans
  exact delay_goRight h.middle _ _

theorem delay_rotateStep (h : delay_Rotor q c) (a b s t : Nat) (l r : Bits) :
    Path delay_watch (ringPos q c a (b+1) s (t+1) l r)
      (ringPos q c (a+1) b (s+1) t l r) := by
  apply (delay_depart h _ _ _ _ _ _).trans
  unfold forward
  apply (delay_goAcross h.advance (b+1) _ _).trans
  rw [pad_s (!c.w)]
  apply (delay_goLeft h.turn _ _).trans
  apply (delay_goLeft h.reenter _ _).trans
  have v := delay_rebuild h (a+1) b s t l r
  unfold swept trail at v
  rw [pad_s c.u] at v
  exact v

theorem delay_rotateReset (h : delay_Rotor q c) (a s t : Nat) (l r : Bits) :
    Path delay_watch (ringPos q c a 0 s (t+1) l r)
      (ringPos q c 0 a (s+1) t l r) := by
  apply (delay_depart h _ _ _ _ _ _).trans
  unfold forward
  apply (delay_goLeft h.turn _ _).trans
  obtain ⟨y,turn,finish⟩ := h.wrap
  apply (turn _ _).trans
  apply (delay_goRight finish _ _).trans
  have scan := delay_goAcross h.erase a ((!c.w)::c.w :: pad (!c.z) s (c.z :: ZeroStart.guard c t l)) ((!c.u)::r)
  rw [pad_append] at scan
  apply scan.trans
  apply (delay_goLeft h.beginTrial _ _).trans
  apply (delay_goLeft h.first _ _).trans
  exact delay_rebuild h 0 a s t l r

theorem delay_orbit (h : delay_Rotor q c) (e j t : Nat) (l r : Bits) :
    Path delay_watch (ringPos q c 0 e 1 (t+j) l r)
      (ringPos q c (j % (e+1)) (e-j % (e+1)) (j+1) t l r) := by
  induction j generalizing t with
  | zero => simp; exact ZeroStart.Path.refl _ _
  | succ j ih =>
    rw [show t+(j+1) = t+1+j by omega]
    apply (ih (t+1)).trans
    have sm := Nat.mod_lt j (show 0 < e+1 by omega)
    rw [← Nat.mod_add_mod j (e+1) 1]
    by_cases a : j % (e+1) = e
    · rw [a,Nat.sub_self,Nat.mod_self,Nat.sub_zero]
      exact delay_rotateReset h _ _ _ _ _
    rw [Nat.mod_eq_of_lt (show j % (e+1)+1 < e+1 by omega),
        show e-j % (e+1)=e-(j % (e+1)+1)+1 by omega]
    exact delay_rotateStep h _ _ _ _ _ _

theorem delay_testRemainder (h : delay_Rotor q c) (e t : Nat) (l r : Bits) :
    Path delay_watch (trial q c e t l r)
      (ringPos q c (t % (e+1)) (e-t % (e+1)) (t+1) 0 l r) := by
  have path := delay_orbit h e t 0 l r
  rw [Nat.zero_add] at path
  exact (delay_launch h _ _ _ _).trans path

theorem delay_readResult (h : delay_Rotor q c) (a b s : Nat) (l r : Bits) :
    Path delay_watch (ringPos q c a b s 0 l r) (atK q c a b s l r) := by
  unfold ringPos
  apply (delay_goRight h.leave _ _).trans
  apply (delay_goAcross h.finishL s _ _).trans
  exact delay_goRight h.see _ _

theorem delay_reduceBound (h : delay_Rotor q c) (a b s : Nat) (l r : Bits) :
    Path delay_watch (atK q c a (b+1) s l r) (trial q c (a+b) s l r) := by
  unfold atK
  rw [pad_s]
  apply (delay_goRight h.enterNext _ _).trans
  apply (delay_goAcross h.clear b _ _).trans
  apply (delay_goRight h.last _ _).trans
  have v := delay_goAcross h.erase a ((!c.w)::pad (!c.w) b (c.w::c.z::ZeroStart.guard c s l)) ((!c.u)::r)
  rw [← pad_s, pad_merge,←Nat.add_assoc] at v
  exact v

theorem delay_maxFactor (h : delay_Rotor q c) (n e t : Nat) (l r : Bits) (size : n=e+t+2)
    (skip : ∀ d, e+1 < d → d < n → ¬ d ∣ n) :
    ∃ a s, Hit n (a+1) ∧ s+a+1=n ∧ Path delay_watch (trial q c e t l r) (atK q c a 0 s l r) := by
  induction e generalizing t with
  | zero =>
    have path := delay_testRemainder h 0 t l r
    rw [show t % (0+1)=0 from Nat.mod_one _] at path
    exact ⟨0,t+1,⟨by omega, by omega, Nat.one_dvd n,skip⟩,by omega,
      path.trans (delay_readResult h 0 0 (t+1) _ _)⟩
  | succ e ih =>
    have path := delay_testRemainder h (e+1) t l r
    by_cases yes : t % (e+1+1) = e+1
    · have dv := (remainder_iff _ _).mp yes
      rw [yes,Nat.sub_self] at path
      exact ⟨e+1,t+1,⟨by omega,by omega,size.symm ▸ dv,skip⟩, by omega,
        path.trans (delay_readResult h _ _ _ _ _)⟩
    have ne : ∀ d, e+1 < d → d < n → ¬ d ∣ n := by
      intro d lo hi
      by_cases hd : d = e+1+1
      · rw [hd,size,←remainder_iff]
        exact yes
      exact skip d (by omega) hi
    have less := Nat.mod_lt t (show 0 < e+1+1 by omega)
    have down := delay_reduceBound h (t % (e+1+1)) (e-t % (e+1+1)) (t+1) l r
    rw [show t % (e+1+1)+(e-t % (e+1+1))=e by omega] at down
    rw [show e+1-t % (e+1+1)=e-t % (e+1+1)+1 by omega] at path
    obtain ⟨a,s,hit,sz,go⟩ := ih (t+1) (by omega) ne
    exact ⟨a,s,hit,sz,path.trans ((delay_readResult h _ _ _ _ _).trans (down.trans go))⟩

theorem delay_fullTrial (h : delay_Rotor q c) (n e t : Nat) (l r : Bits) (size : n=e+t+2)
    (aboveHalf : n ≤ 2*(e+1)+1) :
    ∃ a s, Hit n (a+1) ∧ s+a+1=n ∧ Path delay_watch (trial q c e t l r) (atK q c a 0 s l r) := by
  apply delay_maxFactor h _ _ _ _ _ size
  intro d lo hi hd
  have below := Nat.le_of_dvd (show 0 < n-d by omega) (Nat.dvd_sub hd (Nat.dvd_refl d))
  omega

theorem delay_core : delay_Rotor marks code := by
  constructor <;> first | exact ⟨rfl,rfl⟩ | exact ⟨O,delay_wrapRight,⟨rfl,rfl⟩⟩
theorem delay_positive (s k : Nat) (l r : Bits) :
    Path delay_watch (flag s 0 (false::l) (block (k+1) r)) (other (s+1) (k+2) l r) := by
  change Path delay_watch ⟨K,false::block s (false::l),true::false::block (k+1) r⟩ _
  unfold block
  rw [pad_s true k]
  apply (delay_goRight (show InstrOK K true (false,true,D) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goRight (show InstrOK D false (false,true,O) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goRight (show InstrOK O true (true,true,B) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goAcross (show InstrOK B true (true,true,B) from ⟨rfl,rfl⟩) k _ _).trans
  unfold other trial
  change Path delay_watch _ ⟨B,pad true (k+1) (false::false::false::block s (false::l)),false::r⟩
  rw [pad_append]
  exact ZeroStart.Path.refl _ _

theorem delay_slide (s : Nat) (l r : Bits) :
    Path delay_watch (slider s l r) (slider 0 l (pad true s r)) := by
  induction s generalizing r with
  | zero => exact ZeroStart.Path.refl _ _
  | succ s ih =>
    unfold slider
    rw [pad_s true s l,←pad_append true s r]
    apply (delay_goLeft (show InstrOK Q false (false,false,E) from ⟨rfl,rfl⟩) _ _).trans
    apply (delay_goRight (show InstrOK E true (false,true,P) from ⟨rfl,rfl⟩) _ _).trans
    apply (delay_goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,rfl⟩) _ _).trans
    exact ih _

theorem delay_negative (s a : Nat) (l r : Bits) :
    Path delay_watch (flag s (a+1) l r)
      (slider 0 (false::l) (block (s+a+2) r)) := by
  change Path delay_watch ⟨K,false::block s l,true::block (a+1) r⟩ _
  unfold block
  rw [pad_s true a]
  apply (delay_goRight (show InstrOK K true (false,true,D) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goLeft (show InstrOK D true (true,false,P) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_slide s (false::l) (true::true::pad true a (false::r))).trans
  rw [←pad_s true a,←pad_s true (a+1),pad_merge,show s+(a+1+1)=s+a+2 by omega]
  exact ZeroStart.Path.refl _ _

theorem delay_collect (k : Nat) (l r : Bits) :
    Path delay_watch (slider 0 (false::false::l) (block (k+2) r)) (strip k l r) := by
  change Path delay_watch ⟨Q,false::false::l,false::block (k+2) r⟩ _
  unfold block
  rw [pad_s true (k+1)]
  apply (delay_goLeft (show InstrOK Q false (false,false,E) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goLeft (show InstrOK E false (false,false,J) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goRight (show InstrOK J false (false,true,J) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goRight (show InstrOK J false (false,true,J) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goRight (show InstrOK J false (false,true,J) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goRight (show InstrOK J true (false,true,P) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goAcross (show InstrOK P true (true,true,P) from ⟨rfl,rfl⟩) (k+1) _ _).trans
  rw [pad_s true k]
  apply (delay_goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,rfl⟩) _ _).trans
  exact ZeroStart.Path.refl _ _

theorem delay_load (k q : Nat) (l r : Bits) (pos : 1 ≤ q) :
    Path delay_watch (slider 0 (false::false::l) (block (k+2) (block q r))) (settle k q l r) := by
  apply (delay_collect k l (block q r)).trans
  obtain ⟨j,rfl⟩ : ∃ j,q=j+1 := ⟨q-1,by omega⟩
  unfold settle strip block
  rw [pad_s true (j+1),pad_s true j]
  exact delay_returnOK _ _

theorem delay_cross (k q : Nat) (l r : Bits) (pos : 1 ≤ q) :
    Path delay_watch (slider 0 (false::block (k+2) (false::l)) (block q r))
      (settle k q l r) := by
  change Path delay_watch ⟨Q,false::block (k+2) (false::l),false::block q r⟩ _
  have path := delay_slide (k+1) (false::false::l) (true::false::block q r)
  change Path delay_watch ⟨Q,block (k+1) (false::l),false::true::false::block q r⟩
    (slider 0 (false::false::l) (pad true (k+1) (true::false::block q r))) at path
  rw [pad_append] at path
  have move := path.trans (delay_load _ _ _ _ pos)
  unfold block at move ⊢
  rw [pad_s true (k+1)]
  apply (delay_goLeft (show InstrOK Q false (false,false,E) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goLeft (show InstrOK E false (false,false,J) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goRight (show InstrOK J true (false,true,P) from ⟨rfl,rfl⟩) _ _).trans
  exact (delay_goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,rfl⟩) _ _).trans move

theorem delay_next (k q : Nat) (l r : Bits) :
    Path delay_watch (settle (k+1) q l r) (point (k+2) (q+2) l r) :=
  ZeroStart.Path.refl _ _

theorem delay_leftBack (s a k q : Nat) (l r : Bits) (sz : s+a+2=k+3) (pos : 1 ≤ q) :
    Path delay_watch (flag s (a+1) (false::l) (block q r)) (point (k+2) (q+2) l r) := by
  apply (delay_negative s a _ _).trans
  rw [sz]
  exact (delay_load (k+1) q _ _ pos).trans (delay_next k q _ _)

theorem delay_rightBack (s a k q : Nat) (l r : Bits) (sz : s+a+2=q) :
    Path delay_watch (flag s (a+1) (block (k+2) (false::l)) r) (settle k q l r) := by
  apply (delay_negative s a _ _).trans
  rw [sz]
  exact delay_cross k q _ _ (by omega)

/-- The left trial starts at M, just after the usual B step. -/
theorem delay_leftTrial (p q : Nat) (l r : Bits) (hp : 2 ≤ p) :
    ∃ a s, Hit p (a+1) ∧ s+a+1=p ∧
      Path delay_watch (point p q l r) (flag s a (false::l) (block (q-1) r)) := by
  obtain ⟨a,s,h,g,k⟩ := delay_fullTrial delay_core p (p-2) 0
    (false::l) (block (q-1) r) (by omega) (by omega)
  refine ⟨a,s,h,g,?_⟩
  obtain ⟨t,v⟩ := k
  cases t with
  | zero =>
    have eq := congrArg Zipper.state (Option.some.inj v)
    exact absurd (show B=K from eq) (by decide)
  | succ t =>
    refine ⟨t,?_⟩
    rw [Nat.add_comm t 1,iter_add] at v
    unfold point
    rw [show p-1=p-2+1 by omega]
    exact v

def delay_Found (n p : Nat) (l r : Bits) (x : Zipper S) :=
  (¬ Window n p ∧ Path delay_watch x (settle 0 (n-3) l r)) ∨
  (∃ i j : Nat, 3 ≤ i ∧ i ≤ p ∧ i.Prime ∧ j.Prime ∧ i+j=n ∧
    Path delay_watch x (yes i j l r))

theorem delay_Found.pull {n p : Nat} {l r : Bits} {x y : Zipper S}
    (h : delay_Found n p l r y) (go : Path delay_watch x y) : delay_Found n p l r x := by
  rcases h with ⟨no,st⟩|⟨i,j,lo,hi,u,v,t,fin⟩
  · exact Or.inl ⟨no,go.trans st⟩
  · exact Or.inr ⟨i,j,lo,hi,u,v,t,go.trans fin⟩

theorem delay_Found.widen {n a p : Nat} {l r : Bits} {x : Zipper S}
    (h : delay_Found n a l r x) (le : a ≤ p) (ok : Window n p → Window n a) :
    delay_Found n p l r x := by
  rcases h with ⟨no,st⟩|⟨i,j,lo,hi,u,v,t,fin⟩
  · exact Or.inl ⟨mt ok no,st⟩
  · exact Or.inr ⟨i,j,lo,hi.trans le,u,v,t,fin⟩

theorem delay_sweep (n p q : Nat) (l r : Bits) (lo : 3 ≤ p) (hi : 2 ≤ q) (sz : p+q=n) :
    delay_Found n p l r (point p q l r) := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    obtain ⟨a,s,hit,left,start⟩ := delay_leftTrial p q l r (by omega)
    apply delay_Found.pull _ start
    cases a with
    | succ a =>
      have np : ¬p.Prime := mt hit.prime.mp (by omega)
      have enough : 4 ≤ p := by
        by_contra h
        exact np ((show p=3 by omega) ▸ (by decide : Nat.Prime 3))
      have back := delay_leftBack s a (p-3) (q-1) l r (by omega) (by omega)
      rw [show p-3+2=p-1 by omega,show q-1+2=q+1 by omega] at back
      apply delay_Found.pull _ back
      apply (ih (p-1) (by omega) (q+1) (by omega) (by omega) (by omega)).widen (by omega)
      rintro ⟨i,j,x,y,u,v,t⟩
      have neq : i ≠ p := by rintro rfl; exact np u
      exact ⟨i,j,x,by omega,u,v,t⟩
    | zero =>
      have lp := hit.prime.mpr rfl
      have test := delay_positive s (q-2) l r
      rw [show q-2+1=q-1 by omega,show s+1=p by omega,show q-2+2=q by omega] at test
      apply delay_Found.pull _ test
      obtain ⟨b,z,hb,right,run⟩ := delay_fullTrial delay_core q (q-2) 0
        (block (p-1) (false::l)) r (by omega) (by omega)
      change Path delay_watch (other p q l r) (flag z b (block (p-1) (false::l)) r) at run
      apply delay_Found.pull _ run
      cases b with
      | zero =>
        have rp := hb.prime.mpr rfl
        rw [show z=q-1 by omega]
        exact Or.inr ⟨p,q,lo,le_rfl,lp,rp,sz,ZeroStart.Path.refl _ _⟩
      | succ b =>
        have np : ¬q.Prime := mt hb.prime.mp (by omega)
        have back := delay_rightBack z b (p-3) q l r right
        rw [show p-3+2=p-1 by omega] at back
        apply delay_Found.pull _ back
        have miss (i j : ℕ) (pr : j.Prime) (eq : i+j=n) : i ≠ p := by
          intro h
          exact np ((show j=q by omega) ▸ pr)
        by_cases last : p = 3
        · rw [last,show q=n-3 by omega]
          refine Or.inl ⟨?_,ZeroStart.Path.refl _ _⟩
          rintro ⟨i,j,x,y,u,v,t⟩
          exact miss i j v t (by omega)
        have parity := odd_or_two' lp
        have h5 : 5 ≤ p := by omega
        rw [show p-3=(p-4)+1 by omega]
        apply delay_Found.pull _ (delay_next (p-4) q _ _)
        rw [show p-4+2=p-2 by omega]
        apply (ih (p-2) (by omega) (q+2) (by omega) (by omega) (by omega)).widen (by omega)
        rintro ⟨i,j,x,y,u,v,t⟩
        have diff := miss i j v t
        have par := odd_or_two' u
        exact ⟨i,j,x,by omega,u,v,t⟩

theorem delay_send (k j : Nat) (l r : Bits) :
    Path delay_watch (yes (k+3) (j+2) l (false::false::r))
      (settle k (j+1) l (block 2 r)) := by
  change Path delay_watch ⟨K,false::block (j+1) (block (k+2) (false::l)),
    true::false::false::false::r⟩ _
  unfold block
  rw [pad_s true j]
  apply (delay_goRight (show InstrOK K true (false,true,D) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goRight (show InstrOK D false (false,true,O) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goLeft (show InstrOK O false (true,false,P) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goLeft (show InstrOK Q false (false,false,E) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goLeft (show InstrOK E false (false,false,J) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goRight (show InstrOK J true (false,true,P) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_slide j (false::block (k+2) (false::l)) (true::false::block 2 r)).trans
  rw [pad_append]
  exact delay_cross k (j+1) l (block 2 r) (by omega)

/-- The two right-hand marks survive an odd delay_auxiliary delay_sweep.
With an empty suffix this same path instead produces the unary output. -/
theorem delay_gather (q : Nat) (l r : Bits) :
    Path delay_watch (settle 0 q l r) (strip (q+1) l r) := by
  change Path delay_watch ⟨M,false::false::false::l,false::false::block (q+1) r⟩ _
  apply (delay_goRight (show InstrOK M false (false,true,O) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goLeft (show InstrOK O false (true,false,P) from ⟨rfl,rfl⟩) _ _).trans
  apply (delay_goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,rfl⟩) _ _).trans
  have a := delay_collect (q+1) l r
  unfold block at *
  rw [pad_s true (q+1+1),pad_s true (q+1)] at a
  exact a

theorem delay_auxiliary (p q : Nat) (l r : Bits) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (odd : p%2=1) (even : Even (p+q)) :
    Path delay_watch (yes p q l (false::false::r))
      (settle 0 (p+q-4) l (block 2 r)) := by
  have prep := delay_send (p-3) (q-2) l r
  rw [show p-3+3=p by omega,show q-2+2=q by omega,show q-2+1=q-1 by omega] at prep
  apply prep.trans
  by_cases last : p=3
  · rw [show p-3=0 by omega,show p+q-4=q-1 by omega]
    exact ZeroStart.Path.refl _ _
  obtain ⟨m,hm⟩ := even
  have big : 5 ≤ p := by omega
  rw [show p-3=p-4+1 by omega]
  apply (delay_next (p-4) (q-1) l (block 2 r)).trans
  rw [show p-4+2=p-2 by omega,show q-1+2=q+1 by omega]
  have a := delay_sweep (p+q-1) (p-2) (q+1) l (block 2 r) (by omega) (by omega) (by omega)
  rcases a with ⟨_,back⟩|⟨i,j,u,v,x,y,e,_⟩
  · rwa [show p+q-1-3=p+q-4 by omega] at back
  · exact (noOdd (n:=p+q-1) (p:=p-2) (q:=q+1) (by omega)
      (by omega) (by omega) ⟨i,j,u,v,x,y,e⟩).elim

theorem delay_grow (p q : Nat) (l r : Bits) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (odd : p%2=1) (even : Even (p+q)) :
    Path delay_watch (yes p q l (false::false::r)) (point (p+q-2) 4 l r) := by
  apply (delay_auxiliary p q l r hp hq odd even).trans
  apply (delay_gather (p+q-4) l (block 2 r)).trans
  unfold point strip
  rw [show p+q-2-1=p+q-4+1 by omega]
  exact delay_returnOK _ _

def delay_signal (x : Frame) : Prop :=
  x.1=Q ∧ x.2 0=true ∧ x.2 2=false

theorem delay_signalView (x : Zipper S) : delay_signal (view x) ↔ delay_alarm x=true := by
  obtain ⟨s,l,r⟩ := x
  change (s=Q ∧ r.getD 0 false=true ∧ r.getD 2 false=false) ↔ _
  by_cases h : s=Q
  · subst s
    rcases r with _|⟨a,r⟩
    · simp [delay_alarm]
    cases a
    · simp [delay_alarm,List.getD]
    · simp [delay_alarm,List.getD]
  · cases s <;> first | contradiction | simp [delay_alarm]
open Classical in
noncomputable def delay_observe (x : Frame) : Option Frame :=
  if delay_signal x then none else step x

theorem delay_observed (x : Frame) : delay_observe x=none ↔ delay_signal x := by
  unfold delay_observe
  split
  · simp_all
  · simp_all [live]

theorem delay_stepObserve (x : Zipper S) :
    delay_observe (view x)=(delay_watch x).map view := by
  unfold delay_observe delay_watch
  by_cases a : delay_alarm x=true
  · simp [a,(delay_signalView x).mpr a]
  · simp [a,mt (delay_signalView x).mp a,stepView]

theorem delay_iterObserve (x : Zipper S) (t : ℕ) :
    iter delay_observe (view x) t = (iter delay_watch x t).map view := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (iter delay_observe _ t).bind delay_observe=((iter delay_watch _ t).bind delay_watch).map view
    rw [ih]
    cases iter delay_watch x t with
    | none => rfl
    | some y => exact delay_stepObserve y

theorem delay_liftPath {x y : Zipper S} (p : Path delay_watch x y) :
    Path delay_observe (view x) (view y) := by
  obtain ⟨t,e⟩ := p
  exact ⟨t,by rw [delay_iterObserve,e];rfl⟩

theorem delay_visit (n : ℕ) (big : 8 ≤ n) (even : Even n) :
    (¬ HasPair n ∧ Path delay_observe (row n) (terminal n)) ∨
    (HasPair n ∧ Path delay_observe (row n) (row (n+2))) := by
  have a := delay_sweep n (n-4) 4 [] [false,false] (by omega) (by omega) (by omega)
  unfold row
  rw [← show view (point (n-4) 4 [] [false,false]) = view (point (n-4) 4 [] []) from padRow n]
  rcases a with ⟨no,fail⟩ | ⟨p,q,lo,_,hp,hq,sum,path⟩
  · left
    exact ⟨mt (covers n big even).mp no,delay_liftPath (fail.trans (delay_gather _ _ _))⟩
  · right
    have b := thirds (by omega : 6 ≤ n) even hp hq sum
    refine ⟨⟨p,q,hp,hq,sum⟩,?_⟩
    have go := delay_grow p q [] [] lo b.2.1 b.2.2.1 (by rw [sum];exact even)
    rw [show n+2-4=p+q-2 by omega]
    exact delay_liftPath (path.trans go)

end TM16.Bridge
#print axioms TM16.Bridge.delay_visit
