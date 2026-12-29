import TmGoldbach17BlankSearch
/-! The R99 search, adapted to a genuine two-cell test on a 20-state
blank machine. See NOTICE and README for provenance and the scope. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
namespace TM20.Fast
open ZeroStart

inductive S where
  | D | A | B | E | F | G | H | I | J | K | L | M | N | O | P | Q | X | Y | Z | W
  deriving DecidableEq
open S
def code : Code := ⟨true,false,false,true,false,true⟩
def marks : Labels S := ⟨A,B,M,F,G,H,I,K,L,M,N⟩

def prog : Rules S
  | A, false => some (false,true,K)
  | A, true => some (true,true,A)
  | B, false => some (false,false,M)
  | B, true => some (true,true,B)
  | D, false => some (false,true,O)
  | D, true => some (true,false,P)
  | E, false => some (false,false,J)
  | E, true => some (false,true,P)
  | F, false => some (true,true,F)
  | F, true => some (true,false,M)
  | G, false => some (false,false,H)
  | G, true => some (false,false,G)
  | H, false => some (true,false,I)
  | H, true => some (true,false,H)
  | I, false => some (false,true,A)
  | I, true => some (false,true,L)
  | J, false => some (false,true,J)
  | J, true => some (false,true,P)
  | K, false => some (false,true,N)
  | K, true => some (false,true,D)
  | L, false => some (false,true,F)
  | L, true => some (true,true,L)
  | M, false => some (false,true,O)
  | M, true => some (true,false,G)
  | N, false => some (true,true,N)
  | N, true => some (true,true,B)
  | O, false => some (true,false,P)
  | O, true => some (true,true,B)
  | P, false => some (true,false,Q)
  | P, true => some (true,true,P)
  | Q, false => some (false,false,E)
  | Q, true => some (false,true,X)
  | X, false => some (true,false,B)
  | X, true => some (false,true,Y)
  | Y, false => none
  | Y, true => some (true,false,X)
  | Z, false => some (true,false,W)
  | Z, true => some (true,true,D)
  | W, false => some (true,true,W)
  | W, true => some (true,true,Z)

abbrev watch := tick prog
def InstrOK (s : S) (b : Bool) (j : Instr S) := prog s b = some j ∧ True
variable {i j : S} {a b : Bool}
theorem goRight (h : InstrOK i a (b,true,j)) (l r : Bits) :
    Path watch ⟨i,l,a::r⟩ ⟨j,b::l,r⟩ := by
  apply ZeroStart.Path.step
  change (prog i a).map _ = _
  rw [h.1]
  rfl

theorem goLeft (h : InstrOK i a (b,false,j)) (l r : Bits) :
    Path watch ⟨i,l,a::r⟩ (Lpos j l (b::r)) := by
  apply ZeroStart.Path.step
  change (prog i a).map _ = _
  rw [h.1]
  rfl

theorem wrapRight (l r : Bits) :
    Path watch ⟨M,l,false::true::r⟩ ⟨O,false::l,true::r⟩ :=
  ZeroStart.Path.step rfl

theorem returnOK (l r : Bits) :
    Path watch ⟨Q,l,true::true::true::r⟩ (Lpos M l (false::true::true::r)) :=
  ⟨5,rfl⟩

theorem goAcross (h : InstrOK i a (b,true,i)) (n : Nat) (l r : Bits) :
    Path watch ⟨i,l,pad a n r⟩ ⟨i,pad b n l,r⟩ := by
  induction n generalizing l with
  | zero => exact ZeroStart.Path.refl _ _
  | succ n ih =>
    rw [pad_s]
    have v := ih (b::l)
    rw [pad_append] at v
    exact (goRight h _ _).trans v

theorem goBack (h : InstrOK i a (b,false,i)) (n : Nat) (l r : Bits) :
    Path watch (Lpos i (pad a n l) r) (Lpos i l (pad b n r)) := by
  induction n generalizing r with
  | zero => exact ZeroStart.Path.refl _ _
  | succ n ih =>
    rw [pad_s]
    have v := ih (b::r)
    rw [pad_append] at v
    exact (goLeft h _ _).trans v
variable {q : Labels S} {c : Code}

structure Rotor (q : Labels S) (c : Code) : Prop where
  count : InstrOK q.i c.x (c.z,true,q.l)
  leave : InstrOK q.i (!c.x) (!c.x,true,q.a)
  initialRun : InstrOK q.l c.r (!c.z,true,q.l)
  middle : InstrOK q.l (!c.r) (c.w,true,q.f)
  advance : InstrOK q.f c.v (!c.w,true,q.f)
  turn : InstrOK q.f (!c.v) (c.u,false,q.m)
  wrap : ∃ y, (∀ l r, Path watch ⟨q.m,l,c.w::c.u::r⟩ ⟨y,c.w::l,c.u::r⟩) ∧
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

theorem rebuild (h : Rotor q c) (a b s t : Nat) (l r : Bits) :
    Path watch (swept q c a b s t l r) (ringPos q c a b (s+1) t l r) := by
  unfold swept ringPos
  rw [pad_s c.r]
  apply (goBack h.restoreR b _ _).trans
  apply (goLeft h.divide _ _).trans
  apply (goBack h.restoreL s _ _).trans
  exact goLeft h.again _ _

theorem launch (h : Rotor q c) (e t : Nat) (l r : Bits) :
    Path watch (trial q c e t l r) (ringPos q c 0 e 1 t l r) := by
  unfold trial
  rw [pad_s]
  apply (goLeft h.beginTrial _ _).trans
  apply (goLeft h.first _ _).trans
  exact rebuild h 0 e 0 t l r

theorem depart (h : Rotor q c) (a b s t : Nat) (l r : Bits) :
    Path watch (ringPos q c a b s (t+1) l r) (forward q c a b s t l r) := by
  unfold ringPos ZeroStart.guard
  rw [pad_s c.x]
  apply (goRight h.count _ _).trans
  apply (goAcross h.initialRun s _ _).trans
  exact goRight h.middle _ _

theorem rotateStep (h : Rotor q c) (a b s t : Nat) (l r : Bits) :
    Path watch (ringPos q c a (b+1) s (t+1) l r)
      (ringPos q c (a+1) b (s+1) t l r) := by
  apply (depart h _ _ _ _ _ _).trans
  unfold forward
  apply (goAcross h.advance (b+1) _ _).trans
  rw [pad_s (!c.w)]
  apply (goLeft h.turn _ _).trans
  apply (goLeft h.reenter _ _).trans
  have v := rebuild h (a+1) b s t l r
  unfold swept trail at v
  rw [pad_s c.u] at v
  exact v

theorem rotateReset (h : Rotor q c) (a s t : Nat) (l r : Bits) :
    Path watch (ringPos q c a 0 s (t+1) l r)
      (ringPos q c 0 a (s+1) t l r) := by
  apply (depart h _ _ _ _ _ _).trans
  unfold forward
  apply (goLeft h.turn _ _).trans
  obtain ⟨y,turn,finish⟩ := h.wrap
  apply (turn _ _).trans
  apply (goRight finish _ _).trans
  have scan := goAcross h.erase a ((!c.w)::c.w :: pad (!c.z) s (c.z :: ZeroStart.guard c t l)) ((!c.u)::r)
  rw [pad_append] at scan
  apply scan.trans
  apply (goLeft h.beginTrial _ _).trans
  apply (goLeft h.first _ _).trans
  exact rebuild h 0 a s t l r

theorem orbit (h : Rotor q c) (e j t : Nat) (l r : Bits) :
    Path watch (ringPos q c 0 e 1 (t+j) l r)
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
      exact rotateReset h _ _ _ _ _
    rw [Nat.mod_eq_of_lt (show j % (e+1)+1 < e+1 by omega),
        show e-j % (e+1)=e-(j % (e+1)+1)+1 by omega]
    exact rotateStep h _ _ _ _ _ _

theorem testRemainder (h : Rotor q c) (e t : Nat) (l r : Bits) :
    Path watch (trial q c e t l r)
      (ringPos q c (t % (e+1)) (e-t % (e+1)) (t+1) 0 l r) := by
  have path := orbit h e t 0 l r
  rw [Nat.zero_add] at path
  exact (launch h _ _ _ _).trans path

theorem readResult (h : Rotor q c) (a b s : Nat) (l r : Bits) :
    Path watch (ringPos q c a b s 0 l r) (atK q c a b s l r) := by
  unfold ringPos
  apply (goRight h.leave _ _).trans
  apply (goAcross h.finishL s _ _).trans
  exact goRight h.see _ _

theorem reduceBound (h : Rotor q c) (a b s : Nat) (l r : Bits) :
    Path watch (atK q c a (b+1) s l r) (trial q c (a+b) s l r) := by
  unfold atK
  rw [pad_s]
  apply (goRight h.enterNext _ _).trans
  apply (goAcross h.clear b _ _).trans
  apply (goRight h.last _ _).trans
  have v := goAcross h.erase a ((!c.w)::pad (!c.w) b (c.w::c.z::ZeroStart.guard c s l)) ((!c.u)::r)
  rw [← pad_s, pad_merge,←Nat.add_assoc] at v
  exact v

theorem maxFactor (h : Rotor q c) (n e t : Nat) (l r : Bits) (size : n=e+t+2)
    (skip : ∀ d, e+1 < d → d < n → ¬ d ∣ n) :
    ∃ a s, Hit n (a+1) ∧ s+a+1=n ∧ Path watch (trial q c e t l r) (atK q c a 0 s l r) := by
  induction e generalizing t with
  | zero =>
    have path := testRemainder h 0 t l r
    rw [show t % (0+1)=0 from Nat.mod_one _] at path
    exact ⟨0,t+1,⟨by omega, by omega, Nat.one_dvd n,skip⟩,by omega,
      path.trans (readResult h 0 0 (t+1) _ _)⟩
  | succ e ih =>
    have path := testRemainder h (e+1) t l r
    by_cases yes : t % (e+1+1) = e+1
    · have dv := (remainder_iff _ _).mp yes
      rw [yes,Nat.sub_self] at path
      exact ⟨e+1,t+1,⟨by omega,by omega,size.symm ▸ dv,skip⟩, by omega,
        path.trans (readResult h _ _ _ _ _)⟩
    have ne : ∀ d, e+1 < d → d < n → ¬ d ∣ n := by
      intro d lo hi
      by_cases hd : d = e+1+1
      · rw [hd,size,←remainder_iff]
        exact yes
      exact skip d (by omega) hi
    have less := Nat.mod_lt t (show 0 < e+1+1 by omega)
    have down := reduceBound h (t % (e+1+1)) (e-t % (e+1+1)) (t+1) l r
    rw [show t % (e+1+1)+(e-t % (e+1+1))=e by omega] at down
    rw [show e+1-t % (e+1+1)=e-t % (e+1+1)+1 by omega] at path
    obtain ⟨a,s,hit,sz,go⟩ := ih (t+1) (by omega) ne
    exact ⟨a,s,hit,sz,path.trans ((readResult h _ _ _ _ _).trans (down.trans go))⟩

theorem fullTrial (h : Rotor q c) (n e t : Nat) (l r : Bits) (size : n=e+t+2)
    (aboveHalf : n ≤ 2*(e+1)+1) :
    ∃ a s, Hit n (a+1) ∧ s+a+1=n ∧ Path watch (trial q c e t l r) (atK q c a 0 s l r) := by
  apply maxFactor h _ _ _ _ _ size
  intro d lo hi hd
  have below := Nat.le_of_dvd (show 0 < n-d by omega) (Nat.dvd_sub hd (Nat.dvd_refl d))
  omega

theorem core : Rotor marks code := by
  constructor <;> first | exact ⟨rfl,by trivial⟩ | exact ⟨O,wrapRight,⟨rfl,by trivial⟩⟩
def block (n : Nat) (tail : Bits) := pad true n (false::tail)
def point (p q : Nat) (l r : Bits) :=
  Lpos M (pad true (p-1) (false::false::false::false::l)) (false::block (q-1) r)
def other (p q : Nat) (l r : Bits) :=
  trial marks code (q-2) 0 (block (p-1) (false::l)) r
def flag (s a : Nat) (l r : Bits) := atK marks code a 0 s l r
def yes (p q : Nat) (l r : Bits) := flag (q-1) 0 (block (p-1) (false::l)) r

theorem positive (s k : Nat) (l r : Bits) :
    Path watch (flag s 0 (false::l) (block (k+1) r)) (other (s+1) (k+2) l r) := by
  change Path watch ⟨K,false::block s (false::l),true::false::block (k+1) r⟩ _
  unfold block
  rw [pad_s true k]
  apply (goRight (show InstrOK K true (false,true,D) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goRight (show InstrOK D false (false,true,O) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goRight (show InstrOK O true (true,true,B) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goAcross (show InstrOK B true (true,true,B) from ⟨rfl,by trivial⟩) k _ _).trans
  unfold other trial
  change Path watch _ ⟨B,pad true (k+1) (false::false::false::block s (false::l)),false::r⟩
  rw [pad_append]
  exact ZeroStart.Path.refl _ _

def slider (s : Nat) (l r : Bits) : Zipper S :=
  ⟨Q,pad true s l,false::r⟩

theorem slide (s : Nat) (l r : Bits) :
    Path watch (slider s l r) (slider 0 l (pad true s r)) := by
  induction s generalizing r with
  | zero => exact ZeroStart.Path.refl _ _
  | succ s ih =>
    unfold slider
    rw [pad_s true s l,←pad_append true s r]
    apply (goLeft (show InstrOK Q false (false,false,E) from ⟨rfl,by trivial⟩) _ _).trans
    apply (goRight (show InstrOK E true (false,true,P) from ⟨rfl,by trivial⟩) _ _).trans
    apply (goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,by trivial⟩) _ _).trans
    exact ih _

theorem negative (s a : Nat) (l r : Bits) :
    Path watch (flag s (a+1) l r)
      (slider 0 (false::l) (block (s+a+2) r)) := by
  change Path watch ⟨K,false::block s l,true::block (a+1) r⟩ _
  unfold block
  rw [pad_s true a]
  apply (goRight (show InstrOK K true (false,true,D) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goLeft (show InstrOK D true (true,false,P) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,by trivial⟩) _ _).trans
  apply (slide s (false::l) (true::true::pad true a (false::r))).trans
  rw [←pad_s true a,←pad_s true (a+1),pad_merge,show s+(a+1+1)=s+a+2 by omega]
  exact ZeroStart.Path.refl _ _

def settle (k q : Nat) (l r : Bits) : Zipper S :=
  Lpos M (pad true k (false::false::false::false::l)) (false::block (q+1) r)

def strip (k : ℕ) (l r : Bits) : Zipper S :=
  ⟨Q,pad true k (false::false::false::false::l),true::true::r⟩

theorem collect (k : Nat) (l r : Bits) :
    Path watch (slider 0 (false::false::l) (block (k+2) r)) (strip k l r) := by
  change Path watch ⟨Q,false::false::l,false::block (k+2) r⟩ _
  unfold block
  rw [pad_s true (k+1)]
  apply (goLeft (show InstrOK Q false (false,false,E) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goLeft (show InstrOK E false (false,false,J) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goRight (show InstrOK J false (false,true,J) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goRight (show InstrOK J false (false,true,J) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goRight (show InstrOK J false (false,true,J) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goRight (show InstrOK J true (false,true,P) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goAcross (show InstrOK P true (true,true,P) from ⟨rfl,by trivial⟩) (k+1) _ _).trans
  rw [pad_s true k]
  apply (goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,by trivial⟩) _ _).trans
  exact ZeroStart.Path.refl _ _

theorem load (k q : Nat) (l r : Bits) (pos : 1 ≤ q) :
    Path watch (slider 0 (false::false::l) (block (k+2) (block q r))) (settle k q l r) := by
  apply (collect k l (block q r)).trans
  obtain ⟨j,rfl⟩ : ∃ j,q=j+1 := ⟨q-1,by omega⟩
  unfold settle strip block
  rw [pad_s true (j+1),pad_s true j]
  exact returnOK _ _

theorem cross (k q : Nat) (l r : Bits) (pos : 1 ≤ q) :
    Path watch (slider 0 (false::block (k+2) (false::l)) (block q r))
      (settle k q l r) := by
  change Path watch ⟨Q,false::block (k+2) (false::l),false::block q r⟩ _
  have path := slide (k+1) (false::false::l) (true::false::block q r)
  change Path watch ⟨Q,block (k+1) (false::l),false::true::false::block q r⟩
    (slider 0 (false::false::l) (pad true (k+1) (true::false::block q r))) at path
  rw [pad_append] at path
  have move := path.trans (load _ _ _ _ pos)
  unfold block at move ⊢
  rw [pad_s true (k+1)]
  apply (goLeft (show InstrOK Q false (false,false,E) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goLeft (show InstrOK E false (false,false,J) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goRight (show InstrOK J true (false,true,P) from ⟨rfl,by trivial⟩) _ _).trans
  exact (goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,by trivial⟩) _ _).trans move

theorem next (k q : Nat) (l r : Bits) :
    Path watch (settle (k+1) q l r) (point (k+2) (q+2) l r) :=
  ZeroStart.Path.refl _ _

theorem leftBack (s a k q : Nat) (l r : Bits) (sz : s+a+2=k+3) (pos : 1 ≤ q) :
    Path watch (flag s (a+1) (false::l) (block q r)) (point (k+2) (q+2) l r) := by
  apply (negative s a _ _).trans
  rw [sz]
  exact (load (k+1) q _ _ pos).trans (next k q _ _)

theorem rightBack (s a k q : Nat) (l r : Bits) (sz : s+a+2=q) :
    Path watch (flag s (a+1) (block (k+2) (false::l)) r) (settle k q l r) := by
  apply (negative s a _ _).trans
  rw [sz]
  exact cross k q _ _ (by omega)

/-- The left trial starts at M, just after the usual B step. -/
theorem leftTrial (p q : Nat) (l r : Bits) (hp : 2 ≤ p) :
    ∃ a s, Hit p (a+1) ∧ s+a+1=p ∧
      Path watch (point p q l r) (flag s a (false::l) (block (q-1) r)) := by
  obtain ⟨a,s,h,g,k⟩ := fullTrial core p (p-2) 0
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

def Window (n p : Nat) : Prop :=
  ∃ i j : Nat, 3 ≤ i ∧ i ≤ p ∧ i.Prime ∧ j.Prime ∧ i+j=n

def Found (n p : Nat) (l r : Bits) (x : Zipper S) :=
  (¬ Window n p ∧ Path watch x (settle 0 (n-3) l r)) ∨
  (∃ i j : Nat, 3 ≤ i ∧ i ≤ p ∧ i.Prime ∧ j.Prime ∧ i+j=n ∧
    Path watch x (yes i j l r))

theorem Found.pull {n p : Nat} {l r : Bits} {x y : Zipper S}
    (h : Found n p l r y) (go : Path watch x y) : Found n p l r x := by
  rcases h with ⟨no,st⟩|⟨i,j,lo,hi,u,v,t,fin⟩
  · exact Or.inl ⟨no,go.trans st⟩
  · exact Or.inr ⟨i,j,lo,hi,u,v,t,go.trans fin⟩

theorem Found.widen {n a p : Nat} {l r : Bits} {x : Zipper S}
    (h : Found n a l r x) (le : a ≤ p) (ok : Window n p → Window n a) :
    Found n p l r x := by
  rcases h with ⟨no,st⟩|⟨i,j,lo,hi,u,v,t,fin⟩
  · exact Or.inl ⟨mt ok no,st⟩
  · exact Or.inr ⟨i,j,lo,hi.trans le,u,v,t,fin⟩

theorem sweep (n p q : Nat) (l r : Bits) (lo : 3 ≤ p) (hi : 2 ≤ q) (sz : p+q=n) :
    Found n p l r (point p q l r) := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    obtain ⟨a,s,hit,left,start⟩ := leftTrial p q l r (by omega)
    apply Found.pull _ start
    cases a with
    | succ a =>
      have np : ¬p.Prime := mt hit.prime.mp (by omega)
      have enough : 4 ≤ p := by
        by_contra h
        exact np ((show p=3 by omega) ▸ (by decide : Nat.Prime 3))
      have back := leftBack s a (p-3) (q-1) l r (by omega) (by omega)
      rw [show p-3+2=p-1 by omega,show q-1+2=q+1 by omega] at back
      apply Found.pull _ back
      apply (ih (p-1) (by omega) (q+1) (by omega) (by omega) (by omega)).widen (by omega)
      rintro ⟨i,j,x,y,u,v,t⟩
      have neq : i ≠ p := by rintro rfl; exact np u
      exact ⟨i,j,x,by omega,u,v,t⟩
    | zero =>
      have lp := hit.prime.mpr rfl
      have test := positive s (q-2) l r
      rw [show q-2+1=q-1 by omega,show s+1=p by omega,show q-2+2=q by omega] at test
      apply Found.pull _ test
      obtain ⟨b,z,hb,right,run⟩ := fullTrial core q (q-2) 0
        (block (p-1) (false::l)) r (by omega) (by omega)
      change Path watch (other p q l r) (flag z b (block (p-1) (false::l)) r) at run
      apply Found.pull _ run
      cases b with
      | zero =>
        have rp := hb.prime.mpr rfl
        rw [show z=q-1 by omega]
        exact Or.inr ⟨p,q,lo,le_rfl,lp,rp,sz,ZeroStart.Path.refl _ _⟩
      | succ b =>
        have np : ¬q.Prime := mt hb.prime.mp (by omega)
        have back := rightBack z b (p-3) q l r right
        rw [show p-3+2=p-1 by omega] at back
        apply Found.pull _ back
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
        apply Found.pull _ (next (p-4) q _ _)
        rw [show p-4+2=p-2 by omega]
        apply (ih (p-2) (by omega) (q+2) (by omega) (by omega) (by omega)).widen (by omega)
        rintro ⟨i,j,x,y,u,v,t⟩
        have diff := miss i j v t
        have par := odd_or_two' u
        exact ⟨i,j,x,by omega,u,v,t⟩

theorem send (k j : Nat) (l r : Bits) :
    Path watch (yes (k+3) (j+2) l (false::false::r))
      (settle k (j+1) l (block 2 r)) := by
  change Path watch ⟨K,false::block (j+1) (block (k+2) (false::l)),
    true::false::false::false::r⟩ _
  unfold block
  rw [pad_s true j]
  apply (goRight (show InstrOK K true (false,true,D) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goRight (show InstrOK D false (false,true,O) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goLeft (show InstrOK O false (true,false,P) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goLeft (show InstrOK Q false (false,false,E) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goLeft (show InstrOK E false (false,false,J) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goRight (show InstrOK J true (false,true,P) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,by trivial⟩) _ _).trans
  apply (slide j (false::block (k+2) (false::l)) (true::false::block 2 r)).trans
  rw [pad_append]
  exact cross k (j+1) l (block 2 r) (by omega)

/-- The two right-hand marks survive an odd auxiliary sweep.
With an empty suffix this same path instead produces the unary output. -/
theorem gather (q : Nat) (l r : Bits) :
    Path watch (settle 0 q l r) (strip (q+1) l r) := by
  change Path watch ⟨M,false::false::false::l,false::false::block (q+1) r⟩ _
  apply (goRight (show InstrOK M false (false,true,O) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goLeft (show InstrOK O false (true,false,P) from ⟨rfl,by trivial⟩) _ _).trans
  apply (goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,by trivial⟩) _ _).trans
  have a := collect (q+1) l r
  unfold block at *
  rw [pad_s true (q+1+1),pad_s true (q+1)] at a
  exact a

theorem noOdd {n p q : Nat} (odd : n%2=1) (sz : p+q=n) (lo : 4≤q) :
    ¬ Window n p := by
  rintro ⟨i,j,u,v,a,b,e⟩
  have hi := odd_or_two' a
  have hj := odd_or_two' b
  omega

theorem auxiliary (p q : Nat) (l r : Bits) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (odd : p%2=1) (even : Even (p+q)) :
    Path watch (yes p q l (false::false::r))
      (settle 0 (p+q-4) l (block 2 r)) := by
  have prep := send (p-3) (q-2) l r
  rw [show p-3+3=p by omega,show q-2+2=q by omega,show q-2+1=q-1 by omega] at prep
  apply prep.trans
  by_cases last : p=3
  · rw [show p-3=0 by omega,show p+q-4=q-1 by omega]
    exact ZeroStart.Path.refl _ _
  obtain ⟨m,hm⟩ := even
  have big : 5 ≤ p := by omega
  rw [show p-3=p-4+1 by omega]
  apply (next (p-4) (q-1) l (block 2 r)).trans
  rw [show p-4+2=p-2 by omega,show q-1+2=q+1 by omega]
  have a := sweep (p+q-1) (p-2) (q+1) l (block 2 r) (by omega) (by omega) (by omega)
  rcases a with ⟨_,back⟩|⟨i,j,u,v,x,y,e,_⟩
  · rwa [show p+q-1-3=p+q-4 by omega] at back
  · exact (noOdd (n:=p+q-1) (p:=p-2) (q:=q+1) (by omega)
      (by omega) (by omega) ⟨i,j,u,v,x,y,e⟩).elim

theorem grow (p q : Nat) (l r : Bits) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (odd : p%2=1) (even : Even (p+q)) :
    Path watch (yes p q l (false::false::r)) (point (p+q-2) 4 l r) := by
  apply (auxiliary p q l r hp hq odd even).trans
  apply (gather (p+q-4) l (block 2 r)).trans
  unfold point strip
  rw [show p+q-2-1=p+q-4+1 by omega]
  exact returnOK _ _
abbrev Frame := S × (ℤ → Bool)
def view (x : Zipper S) : Frame := (x.state,cells x.back x.fore)
def step (x : Frame) : Option Frame :=
  (prog x.1 (x.2 0)).map fun (w,d,q) =>
    let shift : Int := if d then 1 else -1
    (q, fun i =>
      let j := i + shift
      if j=0 then w else x.2 j)

theorem stepView (x : Zipper S) :
    step (view x) = (tick prog x).map view := by
  rcases x with ⟨s,l,r⟩
  have center : cells l r 0 = front r := List.headD_eq_getD.symm
  simp only [view, step, center, tick]
  cases prog s (front r) with
  | none => rfl
  | some a =>
    rcases a with ⟨w,d,q⟩
    cases d
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_l l r w i).symm)))
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_r l r w i).symm)))

theorem iterObserve (x : Zipper S) (t : ℕ) :
    iter step (view x) t = (iter watch x t).map view := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (iter step _ t).bind step=((iter watch _ t).bind watch).map view
    rw [ih]
    cases iter watch x t with
    | none => rfl
    | some y => exact stepView y

theorem liftPath {x y : Zipper S} (p : Path watch x y) :
    Path step (view x) (view y) := by
  obtain ⟨t,e⟩ := p
  exact ⟨t,by rw [iterObserve,e];rfl⟩

def blank : Frame := (Z, fun _ => false)
def row (n : ℕ) := view (point (n-4) 4 [] [])
def terminal (n : ℕ) := view (strip (n-3+1) [] [false,false])

def started : Zipper S := ⟨M,pad true 2 (pad false 4 []),[true,false,true,true,true]⟩

theorem boot : iter watch (seed Z) 125 = some started := rfl

theorem openRow : iter step blank 125 = some (row 8) := by
  have zero : view (seed Z) = blank := by
    refine Prod.ext rfl (funext fun i => ?_)
    cases i <;> rfl
  rw [←zero, iterObserve, boot]
  apply congrArg some
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | negSucc k => rfl
  | ofNat k => exact (SameBits.extend [true,false,true,true,true] 1 k).symm

theorem padRow (n : ℕ) :
    view (point (n-4) 4 [] [false,false])=row n := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | negSucc k => rfl
  | ofNat k =>
    let a := (point (n-4) 4 [] []).fore
    exact SameBits.extend a 2 k

theorem covers (n : ℕ) (big : 8 ≤ n) (even : Even n) :
    HasPair n ↔ Window n (n-4) := by
  constructor
  · rintro ⟨p,q,hp,hq,sum⟩
    have b := thirds (by omega : 6 ≤ n) even hp hq sum
    by_cases last : q=3
    · exact ⟨q,p,b.2.1,by omega,hq,hp,by omega⟩
    exact ⟨p,q,b.1,by omega,hp,hq,sum⟩
  · rintro ⟨p,q,_,_,hp,hq,sum⟩
    exact ⟨p,q,hp,hq,sum⟩

theorem visit (n : ℕ) (big : 8 ≤ n) (even : Even n) :
    (¬ HasPair n ∧ Path step (row n) (terminal n)) ∨
    (HasPair n ∧ Path step (row n) (row (n+2))) := by
  have a := sweep n (n-4) 4 [] [false,false] (by omega) (by omega) (by omega)
  unfold row
  rw [← show view (point (n-4) 4 [] [false,false]) = view (point (n-4) 4 [] []) from padRow n]
  rcases a with ⟨no,fail⟩ | ⟨p,q,lo,_,hp,hq,sum,path⟩
  · left
    exact ⟨mt (covers n big even).mp no,liftPath (fail.trans (gather _ _ _))⟩
  · right
    have b := thirds (by omega : 6 ≤ n) even hp hq sum
    refine ⟨⟨p,q,hp,hq,sum⟩,?_⟩
    have go := grow p q [] [] lo b.2.1 b.2.2.1 (by rw [sum];exact even)
    rw [show n+2-4=p+q-2 by omega]
    exact liftPath (path.trans go)

theorem distinct (n : ℕ) (big : 8 ≤ n) : row n ≠ row (n+2) := by
  intro e
  have eq := congrArg (fun y : Frame => y.2 (.negSucc (n-6))) e
  change (pad true (n-4-1) [false,false,false,false]).tail.getD (n-6) false =
    (pad true (n+2-4-1) [false,false,false,false]).tail.getD (n-6) false at eq
  rw [show n-4-1=n-6+1 by omega,show n+2-4-1=(n-6+2)+1 by omega,
    pad_s,pad_s true (n-6+2)] at eq
  simp only [List.tail_cons,pad] at eq
  simp [List.getD, List.getElem?_append] at eq
theorem trueStop (n : ℕ) : Stops step (terminal n) 2 := by
  let a : Zipper S := ⟨Y,false::false::pad true (n-3+1) [false,false,false,false],[false,false]⟩
  have h : iter watch (strip (n-3+1) [] [false,false]) 2=some a := rfl
  exact ⟨view a,by unfold terminal; rw [iterObserve,h]; rfl, rfl⟩

theorem small {n : ℕ} (a : BadEven n) : 8 ≤ n := by
  obtain ⟨lo,⟨k,eq⟩,b⟩ := a
  by_contra! bad
  rcases (by omega : n=4 ∨ n=6) with rfl|rfl
  · exact b 2 2 (by decide) (by decide) rfl
  · exact b 3 3 (by decide) (by decide) rfl

theorem allRows :
    ((∃ t, Stops step blank t) ↔ ∃ k, BadEven (4+2*k)) ∧
    (∀ t, Stops step blank t → ∃ k, BadEven (4+2*k) ∧ k≤t) := by
  apply by_rows step blank (fun k => row (4+2*k)) (fun k => BadEven (4+2*k))
    2 125 (fun _ b => by have := small b; omega) (by decide) openRow
  intro k hk
  have even : Even (4+2*k) := ⟨k+2,by omega⟩
  rcases visit (4+2*k) (by omega) even with ⟨no,t,p⟩|⟨good,go⟩
  · exact Or.inl ⟨(rowIndex k).mpr no,_,stop_join p (trueStop _)⟩
  · right
    refine ⟨fun b => (rowIndex k).mp b good,?_⟩
    rw [show 4+2*(k+1)=4+2*k+2 by omega]
    exact go.time_pos (distinct _ (by omega))

theorem goal :
    ((∃ t, Stops step blank t) ↔ ∃ n, BadEven n) ∧
    (∀ t, Stops step blank t → ∃ n, BadEven n ∧ n ≤ 2*t+4) := by
  refine ⟨?_,?_⟩
  · rw [allRows.1]
    constructor
    · rintro ⟨k,b⟩
      exact ⟨_,b⟩
    · rintro ⟨n,b⟩
      have h := small b
      obtain ⟨i,a⟩ := b.2.1
      exact ⟨i-2,by rwa [show 4+2*(i-2)=n by omega]⟩
  · intro t h
    obtain ⟨k,b,u⟩ := allRows.2 t h
    exact ⟨_,b,by omega⟩
end TM20.Fast
#print axioms TM20.Fast.returnOK
#print axioms TM20.Fast.boot
#print axioms TM20.Fast.goal
