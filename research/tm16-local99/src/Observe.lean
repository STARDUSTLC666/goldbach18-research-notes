import TmGoldbach17BlankSearch
/-! The 16-state table is total. An external observation of three cells
at state Q can stop the observer, never the underlying machine. -/
set_option autoImplicit false
namespace TM16.Bridge
open ZeroStart
inductive S where
  | D | A | B | E | F | G | H | I | J | K | L | M | N | O | P | Q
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
  | Q, true => some (false,false,M)

def alarm : Zipper S → Bool
  | ⟨Q,l,true::r⟩ => !(r.getD 1 false) && l.getD 3 false
  | _ => false

def watch (x : Zipper S) : Option (Zipper S) :=
  if alarm x then none else tick prog x

theorem total (s : S) (b : Bool) : (prog s b).isSome = true := by
  cases s <;> cases b <;> rfl

theorem alive (x : Zipper S) : (tick prog x).isSome = true := by
  rw [tick,Option.isSome_map]; exact total _ _

theorem original (x : Zipper S) : watch x = none ↔ alarm x = true := by
  unfold watch
  split
  · simp_all
  · have ok := alive x
    simp_all [Option.isSome_iff_ne_none]

def safe (s : S) (b : Bool) := match s,b with
  | Q,true => false
  | _,_ => true

def InstrOK (s : S) (b : Bool) (i : Instr S) :=
  prog s b = some i ∧ safe s b = true

variable {i j : S} {a b : Bool}
theorem free (h : safe i a=true) (l r : Bits) : alarm ⟨i,l,a::r⟩=false := by
  cases i <;> cases a <;> first | rfl | contradiction

theorem goRight (h : InstrOK i a (b,true,j)) (l r : Bits) :
    Path watch ⟨i,l,a::r⟩ ⟨j,b::l,r⟩ := by
  apply ZeroStart.Path.step
  rw [watch,free h.2]
  change (prog i a).map _ = _
  rw [h.1]
  rfl

theorem goLeft (h : InstrOK i a (b,false,j)) (l r : Bits) :
    Path watch ⟨i,l,a::r⟩ (Lpos j l (b::r)) := by
  apply ZeroStart.Path.step
  rw [watch,free h.2]
  change (prog i a).map _ = _
  rw [h.1]
  rfl

theorem wrapRight (l r : Bits) :
    Path watch ⟨M,l,false::true::r⟩ ⟨O,false::l,true::r⟩ :=
  ZeroStart.Path.step rfl

theorem returnOK (l r : Bits) :
    Path watch ⟨Q,l,true::true::true::r⟩ (Lpos M l (false::true::true::r)) :=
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
end TM16.Bridge
