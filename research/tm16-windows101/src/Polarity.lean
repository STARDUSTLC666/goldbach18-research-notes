import TmGoldbach17BlankSearch
/-! The R99 construction with the trial polarity v reversed, a two-phase
sweep in P and R, and a true halt at X reading zero. Initial state H. -/
set_option autoImplicit false
namespace TM100.Flip
open ZeroStart
inductive S where
  | D | A | B | E | F | G | H | I | J | K | L | M | N | O | P | Q | R | X
  deriving DecidableEq
open S
def code : Code := ⟨true,false,false,true,true,true⟩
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
  | F, false => some (true,false,M)
  | F, true => some (true,true,F)
  | G, false => some (false,false,H)
  | G, true => some (true,false,G)
  | H, false => some (true,false,I)
  | H, true => some (true,false,H)
  | I, false => some (false,true,A)
  | I, true => some (false,true,L)
  | J, false => some (false,true,J)
  | J, true => some (false,true,P)
  | K, false => some (false,true,D)
  | K, true => some (false,true,N)
  | L, false => some (false,true,F)
  | L, true => some (true,true,L)
  | M, false => some (false,true,O)
  | M, true => some (false,false,G)
  | N, false => some (true,true,B)
  | N, true => some (true,true,N)
  | O, false => some (true,false,P)
  | O, true => some (true,true,B)
  | P, false => some (true,false,Q)
  | P, true => some (true,true,R)
  | Q, false => some (false,false,E)
  | Q, true => some (false,false,M)
  | R, false => some (false,true,X)
  | R, true => some (true,true,P)
  | X, false => none
  | X, true => some (true,false,P)

abbrev go := tick prog
def Action (s : S) (b : Bool) (i : Instr S) := prog s b = some i

variable {i j : S} {a b : Bool}

theorem goRight (h : Action i a (b,true,j)) (l r : Bits) :
    Path go ⟨i,l,a::r⟩ ⟨j,b::l,r⟩ := right1 h l r

theorem goLeft (h : Action i a (b,false,j)) (l r : Bits) :
    Path go ⟨i,l,a::r⟩ (Lpos j l (b::r)) := left1 h l r

theorem wrapRight (l r : Bits) :
    Path go ⟨M,l,false::true::r⟩ ⟨O,false::l,true::r⟩ :=
  ZeroStart.Path.step rfl

theorem returnOK (l r : Bits) :
    Path go ⟨Q,l,true::true::true::r⟩ (Lpos M l (false::true::true::r)) :=
  ZeroStart.Path.step rfl

theorem goAcross (h : Action i a (b,true,i)) (n : Nat) (l r : Bits) :
    Path go ⟨i,l,pad a n r⟩ ⟨i,pad b n l,r⟩ := by
  induction n generalizing l with
  | zero => exact ZeroStart.Path.refl _ _
  | succ n ih =>
    rw [pad_s]
    have v := ih (b::l)
    rw [pad_append] at v
    exact (goRight h _ _).trans v

theorem goBack (h : Action i a (b,false,i)) (n : Nat) (l r : Bits) :
    Path go (Lpos i (pad a n l) r) (Lpos i l (pad b n r)) := by
  induction n generalizing r with
  | zero => exact ZeroStart.Path.refl _ _
  | succ n ih =>
    rw [pad_s]
    have v := ih (b::r)
    rw [pad_append] at v
    exact (goLeft h _ _).trans v
end TM100.Flip
