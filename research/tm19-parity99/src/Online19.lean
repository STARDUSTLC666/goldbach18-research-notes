import TmGoldbach17BlankSearch
/-! Three extra states implement the parity test of R98.
Only M0 changes in the sixteen-state program. Y0 is undefined. -/
set_option autoImplicit false
namespace TM19.Online
open ZeroStart
inductive S where
  | D | A | B | E | F | G | H | I | J | K | L | M | N | O | P | Q | X | Y | Z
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
  | M, false => some (false,true,X)
  | M, true => some (true,false,G)
  | N, false => some (true,true,N)
  | N, true => some (true,true,B)
  | O, false => some (true,false,P)
  | O, true => some (true,true,B)
  | P, false => some (true,false,Q)
  | P, true => some (true,true,P)
  | Q, false => some (false,false,E)
  | Q, true => some (false,false,M)

  | X, false => some (true,true,Y)
  | X, true => some (true,true,B)
  | Y, false => none
  | Y, true => some (true,true,Z)
  | Z, false => some (false,false,M)
  | Z, true => some (true,true,Y)
abbrev watch := tick prog
def InstrOK (s : S) (b : Bool) (i : Instr S) := prog s b = some i ∧ true=true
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
    Path watch ⟨M,l,false::true::r⟩ ⟨X,false::l,true::r⟩ :=
  ZeroStart.Path.step rfl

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
end TM19.Online

/-! A two-step interface for the wrap at the end of a residue count.
Adapted from dukedomlyx with OpenAI Codex, TmGoldbach17BlankSearch,
commit 18907f35d5d7f9b31c3ae4941987166c03a012dc. See NOTICE.
The existing definitions of the tape, canonical configurations and Hit
are shared. Only the wrap in the counter changes. -/
set_option autoImplicit false
namespace TM19.Online
open ZeroStart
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

end TM19.Online
#print axioms TM19.Online.fullTrial

/-! Adapted from the 17-state proof by dukedomlyx with OpenAI Codex.
Changes include the dispatch, the residue counter wrap and the left entry. -/
set_option autoImplicit false
namespace TM19.Online
open ZeroStart
open S

theorem core : Rotor marks code := by
  constructor <;> first | exact ⟨rfl,rfl⟩ | exact ⟨X,wrapRight,⟨rfl,rfl⟩⟩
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
  apply (goRight (show InstrOK K true (false,true,D) from ⟨rfl,rfl⟩) _ _).trans
  apply (goRight (show InstrOK D false (false,true,O) from ⟨rfl,rfl⟩) _ _).trans
  apply (goRight (show InstrOK O true (true,true,B) from ⟨rfl,rfl⟩) _ _).trans
  apply (goAcross (show InstrOK B true (true,true,B) from ⟨rfl,rfl⟩) k _ _).trans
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
    apply (goLeft (show InstrOK Q false (false,false,E) from ⟨rfl,rfl⟩) _ _).trans
    apply (goRight (show InstrOK E true (false,true,P) from ⟨rfl,rfl⟩) _ _).trans
    apply (goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,rfl⟩) _ _).trans
    exact ih _

theorem negative (s a : Nat) (l r : Bits) :
    Path watch (flag s (a+1) l r)
      (slider 0 (false::l) (block (s+a+2) r)) := by
  change Path watch ⟨K,false::block s l,true::block (a+1) r⟩ _
  unfold block
  rw [pad_s true a]
  apply (goRight (show InstrOK K true (false,true,D) from ⟨rfl,rfl⟩) _ _).trans
  apply (goLeft (show InstrOK D true (true,false,P) from ⟨rfl,rfl⟩) _ _).trans
  apply (goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,rfl⟩) _ _).trans
  apply (slide s (false::l) (true::true::pad true a (false::r))).trans
  rw [←pad_s true a,←pad_s true (a+1),pad_merge,show s+(a+1+1)=s+a+2 by omega]
  exact ZeroStart.Path.refl _ _

def settle (k q : Nat) (l r : Bits) : Zipper S :=
  Lpos M (pad true k (false::false::false::false::l)) (false::block (q+1) r)

theorem load (k q : Nat) (l r : Bits) :
    Path watch (slider 0 (false::false::l) (block (k+2) (block q r))) (settle k q l r) := by
  change Path watch ⟨Q,false::false::l,false::block (k+2) (block q r)⟩ _
  unfold block
  rw [pad_s true (k+1)]
  apply (goLeft (show InstrOK Q false (false,false,E) from ⟨rfl,rfl⟩) _ _).trans
  apply (goLeft (show InstrOK E false (false,false,J) from ⟨rfl,rfl⟩) _ _).trans
  apply (goRight (show InstrOK J false (false,true,J) from ⟨rfl,rfl⟩) _ _).trans
  apply (goRight (show InstrOK J false (false,true,J) from ⟨rfl,rfl⟩) _ _).trans
  apply (goRight (show InstrOK J false (false,true,J) from ⟨rfl,rfl⟩) _ _).trans
  apply (goRight (show InstrOK J true (false,true,P) from ⟨rfl,rfl⟩) _ _).trans
  apply (goAcross (show InstrOK P true (true,true,P) from ⟨rfl,rfl⟩) (k+1) _ _).trans
  rw [pad_s true k]
  apply (goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,rfl⟩) _ _).trans
  unfold settle block
  rw [pad_s true q]
  exact goLeft (show InstrOK Q true (false,false,M) from ⟨rfl,rfl⟩) _ _

theorem cross (k q : Nat) (l r : Bits) :
    Path watch (slider 0 (false::block (k+2) (false::l)) (block q r))
      (settle k q l r) := by
  change Path watch ⟨Q,false::block (k+2) (false::l),false::block q r⟩ _
  have path := slide (k+1) (false::false::l) (true::false::block q r)
  change Path watch ⟨Q,block (k+1) (false::l),false::true::false::block q r⟩
    (slider 0 (false::false::l) (pad true (k+1) (true::false::block q r))) at path
  rw [pad_append] at path
  have move := path.trans (load _ _ _ _)
  unfold block at move ⊢
  rw [pad_s true (k+1)]
  apply (goLeft (show InstrOK Q false (false,false,E) from ⟨rfl,rfl⟩) _ _).trans
  apply (goLeft (show InstrOK E false (false,false,J) from ⟨rfl,rfl⟩) _ _).trans
  apply (goRight (show InstrOK J true (false,true,P) from ⟨rfl,rfl⟩) _ _).trans
  exact (goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,rfl⟩) _ _).trans move

theorem next (k q : Nat) (l r : Bits) :
    Path watch (settle (k+1) q l r) (point (k+2) (q+2) l r) :=
  ZeroStart.Path.refl _ _

theorem leftBack (s a k q : Nat) (l r : Bits) (sz : s+a+2=k+3) :
    Path watch (flag s (a+1) (false::l) (block q r)) (point (k+2) (q+2) l r) := by
  apply (negative s a _ _).trans
  rw [sz]
  exact (load (k+1) q _ _).trans (next k q _ _)

theorem rightBack (s a k q : Nat) (l r : Bits) (sz : s+a+2=q) :
    Path watch (flag s (a+1) (block (k+2) (false::l)) r) (settle k q l r) := by
  apply (negative s a _ _).trans
  rw [sz]
  exact cross k q _ _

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

end TM19.Online
#print axioms TM19.Online.leftTrial
#print axioms TM19.Online.rightBack

/-! Odd and even interval search, adapted from the accepted descent. -/
set_option autoImplicit false
namespace TM19.Online
open ZeroStart S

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
      have back := leftBack s a (p-3) (q-1) l r (by omega)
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

end TM19.Online
#print axioms TM19.Online.sweep

/-! The first five passages through M00 have odd run lengths. -/
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000
namespace TM19.Online
open ZeroStart S

def started : Zipper S := ⟨M,pad true 7 (pad false 4 []),[true,false,true,true]⟩

theorem boot : iter watch (seed D) 2286 = some started := by rfl

end TM19.Online
#print axioms TM19.Online.boot
