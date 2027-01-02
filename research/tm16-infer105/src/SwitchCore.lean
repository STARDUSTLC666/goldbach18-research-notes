import TmGoldbach17BlankSearch
/-! Adapted from the 17-state proof by dukedomlyx with OpenAI Codex.
A proof-level machine with two exit names. Each is mapped to B or to
the unique terminal state of the concrete table, independently. -/
set_option autoImplicit false
namespace TM104.Switch
open ZeroStart
inductive S where
  | A | B | D | E | F | G | H | I | J | K | L | M | N | O | P | Q | X
  deriving DecidableEq
open S

def code : Code := ⟨true,false,false,true,false,true⟩
def marks : Labels S := ⟨A,B,M,F,G,H,I,K,L,M,N⟩

def prog : Rules S
  | A, false => some (false,true,K)
  | A, true => some (true,true,A)
  | B, false => some (false,false,M)
  | B, true => some (true,true,B)
  | D, false => some (false,true,X)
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
  | M, false => some (false,true,B)
  | M, true => some (true,false,G)
  | N, false => some (true,true,N)
  | N, true => some (true,true,B)
  | O, false => none
  | O, true => some (true,true,B)
  | P, false => some (true,false,Q)
  | P, true => some (true,true,P)
  | Q, false => some (false,false,E)
  | Q, true => some (false,false,O)
  | X, false => none
  | X, true => some (true,true,B)

theorem core : Core prog marks code := by constructor <;> rfl

def block (n : Nat) (tail : Bits) := pad true n (false::tail)
def point (p q : Nat) (l r : Bits) :=
  trial marks code (p-2) 0 (false::l) (block (q-1) r)
def other (p q : Nat) (l r : Bits) :=
  trial marks code (q-2) 0 (block (p-1) (false::l)) r
def flag (s a : Nat) (l r : Bits) := atK marks code a 0 s l r
def yes (p q : Nat) (l r : Bits) := flag (q-1) 0 (block (p-1) (false::l)) r

theorem positive (s k : Nat) (l r : Bits) :
    ZeroStart.Path (tick prog) (flag s 0 (false::l) (block (k+1) r)) (other (s+1) (k+2) l r) := by
  change ZeroStart.Path (tick prog) ⟨K,false::block s (false::l),true::false::block (k+1) r⟩ _
  unfold block
  rw [pad_s true k]
  apply (right1 (show prog K true = some (false,true,D) from rfl) _ _).trans
  apply (right1 (show prog D false = some (false,true,X) from rfl) _ _).trans
  apply (right1 (show prog X true = some (true,true,B) from rfl) _ _).trans
  apply (across (show prog B true = some (true,true,B) from rfl) k _ _).trans
  unfold other trial
  change ZeroStart.Path (tick prog) _ ⟨B,pad true (k+1) (false::false::false::block s (false::l)),false::r⟩
  rw [pad_append]
  exact ZeroStart.Path.refl _ _

def slider (s : Nat) (l r : Bits) : Zipper S :=
  ⟨Q,pad true s l,false::r⟩

theorem slide (s : Nat) (l r : Bits) :
    ZeroStart.Path (tick prog) (slider s l r) (slider 0 l (pad true s r)) := by
  induction s generalizing r with
  | zero => exact ZeroStart.Path.refl _ _
  | succ s ih =>
    unfold slider
    rw [pad_s true s l,←pad_append true s r]
    apply (left1 (show prog Q false = some (false,false,E) from rfl) _ _).trans
    apply (right1 (show prog E true = some (false,true,P) from rfl) _ _).trans
    apply (left1 (show prog P false = some (true,false,Q) from rfl) _ _).trans
    exact ih _

theorem negative (s a : Nat) (l r : Bits) :
    ZeroStart.Path (tick prog) (flag s (a+1) l r)
      (slider 0 (false::l) (block (s+a+2) r)) := by
  change ZeroStart.Path (tick prog) ⟨K,false::block s l,true::block (a+1) r⟩ _
  unfold block
  rw [pad_s true a]
  apply (right1 (show prog K true = some (false,true,D) from rfl) _ _).trans
  apply (left1 (show prog D true = some (true,false,P) from rfl) _ _).trans
  apply (left1 (show prog P false = some (true,false,Q) from rfl) _ _).trans
  apply (slide s (false::l) (true::true::pad true a (false::r))).trans
  rw [←pad_s true a,←pad_s true (a+1),pad_merge,show s+(a+1+1)=s+a+2 by omega]
  exact ZeroStart.Path.refl _ _

def settle (k q : Nat) (l r : Bits) : Zipper S :=
  Lpos O (pad true k (false::false::false::false::l)) (false::block (q+1) r)

theorem load (k q : Nat) (l r : Bits) :
    ZeroStart.Path (tick prog) (slider 0 (false::false::l) (block (k+2) (block q r))) (settle k q l r) := by
  change ZeroStart.Path (tick prog) ⟨Q,false::false::l,false::block (k+2) (block q r)⟩ _
  unfold block
  rw [pad_s true (k+1)]
  apply (left1 (show prog Q false = some (false,false,E) from rfl) _ _).trans
  apply (left1 (show prog E false = some (false,false,J) from rfl) _ _).trans
  apply (right1 (show prog J false = some (false,true,J) from rfl) _ _).trans
  apply (right1 (show prog J false = some (false,true,J) from rfl) _ _).trans
  apply (right1 (show prog J false = some (false,true,J) from rfl) _ _).trans
  apply (right1 (show prog J true = some (false,true,P) from rfl) _ _).trans
  apply (across (show prog P true = some (true,true,P) from rfl) (k+1) _ _).trans
  rw [pad_s true k]
  apply (left1 (show prog P false = some (true,false,Q) from rfl) _ _).trans
  unfold settle block
  rw [pad_s true q]
  exact left1 (show prog Q true = some (false,false,O) from rfl) _ _

theorem cross (k q : Nat) (l r : Bits) :
    ZeroStart.Path (tick prog) (slider 0 (false::block (k+2) (false::l)) (block q r))
      (settle k q l r) := by
  change ZeroStart.Path (tick prog) ⟨Q,false::block (k+2) (false::l),false::block q r⟩ _
  have path := slide (k+1) (false::false::l) (true::false::block q r)
  change ZeroStart.Path (tick prog) ⟨Q,block (k+1) (false::l),false::true::false::block q r⟩
    (slider 0 (false::false::l) (pad true (k+1) (true::false::block q r))) at path
  rw [pad_append] at path
  have move := path.trans (load _ _ _ _)
  unfold block at move ⊢
  rw [pad_s true (k+1)]
  apply (left1 (show prog Q false = some (false,false,E) from rfl) _ _).trans
  apply (left1 (show prog E false = some (false,false,J) from rfl) _ _).trans
  apply (right1 (show prog J true = some (false,true,P) from rfl) _ _).trans
  exact (left1 (show prog P false = some (true,false,Q) from rfl) _ _).trans move

theorem next (k q : Nat) (l r : Bits) :
    ZeroStart.Path (tick prog) (settle (k+1) q l r) (point (k+2) (q+2) l r) := by
  unfold settle point trial
  change ZeroStart.Path (tick prog) _ ⟨B,pad true (k+1) (false::false::false::false::l),false::block (q+1) r⟩
  rw [pad_s true k]
  exact right1 (show prog O true = some (true,true,B) from rfl) _ _

theorem stop (q : Nat) (l r : Bits) : ∃ t, Stops (tick prog) (settle 0 q l r) t := by
  exact ⟨0,settle 0 q l r,rfl,rfl⟩

theorem leftBack (s a k q : Nat) (l r : Bits) (sz : s+a+2=k+3) :
    ZeroStart.Path (tick prog) (flag s (a+1) (false::l) (block q r)) (point (k+2) (q+2) l r) := by
  apply (negative s a _ _).trans
  rw [sz]
  exact (load (k+1) q _ _).trans (next k q _ _)

theorem rightBack (s a k q : Nat) (l r : Bits) (sz : s+a+2=q) :
    ZeroStart.Path (tick prog) (flag s (a+1) (block (k+2) (false::l)) r) (settle k q l r) := by
  apply (negative s a _ _).trans
  rw [sz]
  exact cross k q _ _

def printPair (p q : ℕ) (l r : Bits) : Zipper S :=
  ⟨X,false::false::false::block (q-1) (block (p-1) (false::l)),r⟩

theorem emit (p q : ℕ) (l r : Bits) :
    ZeroStart.Path (tick prog) (yes p q l r) (printPair p q l r) := by
  exact ⟨2,rfl⟩
end TM104.Switch
#print axioms TM104.Switch.leftBack
#print axioms TM104.Switch.rightBack
#print axioms TM104.Switch.positive
