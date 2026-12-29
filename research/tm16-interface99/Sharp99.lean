import Limit99
import Mathlib.Data.Fintype.Option

/-! Witnesses for the local lower bounds.  The first table is the R98
machine (See tm16-odd98/src/Observe.lean). The second shows sharpness of
the bound for a missing instruction, with no global arithmetic claim. -/

namespace R99.Example

inductive S where
  | D | A | B | E | F | G | H | I | J | K | L | M | N | O | P | Q
  deriving DecidableEq
open S
instance : Fintype S where
  elems := {D,A,B,E,F,G,H,I,J,K,L,M,N,O,P,Q}
  complete := by intro x; cases x <;> decide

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
  | M, false => some (false,true,N)
  | M, true => some (true,false,G)
  | N, false => some (true,true,N)
  | N, true => some (true,true,B)
  | O, false => some (true,false,P)
  | O, true => some (true,true,B)
  | P, false => some (true,false,Q)
  | P, true => some (true,true,P)
  | Q, false => some (false,false,E)
  | Q, true => some (false,false,M)

theorem n16 : Fintype.card S = 16 := by decide

theorem total (s : S) (b : Bool) : (prog s b).isSome = true := by
  cases s <;> cases b <;> rfl

def plus : Rules (Option S)
  | none, _ => none
  | some M, false => some (false,true,none)
  | some s, b => (prog s b).map fun i => (i.1,i.2.1,some i.2.2)

theorem n17 : Fintype.card (Option S) = 17 := by
  rw [Fintype.card_option,n16]

theorem missing : plus none false = none := rfl

theorem full16 : Interface prog A B F G H I K L M N Q := by
  refine ⟨rfl,⟨A,rfl⟩,⟨M,rfl⟩,⟨B,rfl⟩,⟨F,rfl⟩,rfl,⟨H,rfl⟩,rfl,⟨I,rfl⟩,rfl,
    ⟨A,rfl⟩,rfl,⟨N,rfl⟩,rfl,⟨L,rfl⟩,rfl,⟨N,rfl⟩,⟨B,rfl⟩,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Or.inr ⟨false,true,D,rfl,Or.inr ⟨false,true,O,rfl,Or.inr ⟨true,true,B,rfl,rfl⟩⟩⟩
  · exact Or.inr ⟨false,true,D,rfl,Or.inr ⟨true,false,P,rfl,Or.inr ⟨true,false,Q,rfl,rfl⟩⟩⟩
  · exact Or.inr ⟨false,true,D,rfl,Or.inr ⟨false,true,O,rfl,Or.inr ⟨true,false,P,rfl,Or.inr ⟨true,false,Q,rfl,rfl⟩⟩⟩⟩
  · exact Or.inr ⟨false,false,E,rfl,Or.inr ⟨false,false,J,rfl,Or.inr ⟨false,true,P,rfl,Or.inr ⟨true,false,Q,rfl,rfl⟩⟩⟩⟩
  · exact Or.inr ⟨false,false,E,rfl,Or.inr ⟨false,true,P,rfl,Or.inr ⟨true,false,Q,rfl,rfl⟩⟩⟩
  · exact ⟨P,Or.inr ⟨true,false,Q,rfl,rfl⟩,
      Or.inr ⟨true,true,P,rfl,Or.inr ⟨true,false,Q,rfl,rfl⟩⟩⟩
  · exact ⟨3,false,false,E,rfl,Or.inr ⟨false,false,J,rfl,
       Or.inr ⟨false,true,J,rfl,Or.inl rfl⟩⟩⟩

/-- The distinguished hole is possible on the local tests alone. -/
def cut : Rules S
  | M, false => none
  | s, b => prog s b

theorem cut_missing : cut M false = none := rfl

theorem cut16 : Interface cut A B F G H I K L M N Q := by
  refine ⟨rfl,⟨A,rfl⟩,⟨M,rfl⟩,⟨B,rfl⟩,⟨F,rfl⟩,rfl,⟨H,rfl⟩,rfl,⟨I,rfl⟩,rfl,
    ⟨A,rfl⟩,rfl,⟨N,rfl⟩,rfl,⟨L,rfl⟩,rfl,⟨N,rfl⟩,⟨B,rfl⟩,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Or.inr ⟨false,true,D,rfl,Or.inr ⟨false,true,O,rfl,Or.inr ⟨true,true,B,rfl,rfl⟩⟩⟩
  · exact Or.inr ⟨false,true,D,rfl,Or.inr ⟨true,false,P,rfl,Or.inr ⟨true,false,Q,rfl,rfl⟩⟩⟩
  · exact Or.inr ⟨false,true,D,rfl,Or.inr ⟨false,true,O,rfl,Or.inr ⟨true,false,P,rfl,Or.inr ⟨true,false,Q,rfl,rfl⟩⟩⟩⟩
  · exact Or.inr ⟨false,false,E,rfl,Or.inr ⟨false,false,J,rfl,Or.inr ⟨false,true,P,rfl,Or.inr ⟨true,false,Q,rfl,rfl⟩⟩⟩⟩
  · exact Or.inr ⟨false,false,E,rfl,Or.inr ⟨false,true,P,rfl,Or.inr ⟨true,false,Q,rfl,rfl⟩⟩⟩
  · exact ⟨P,Or.inr ⟨true,false,Q,rfl,rfl⟩,
      Or.inr ⟨true,true,P,rfl,Or.inr ⟨true,false,Q,rfl,rfl⟩⟩⟩
  · exact ⟨3,false,false,E,rfl,Or.inr ⟨false,false,J,rfl,
       Or.inr ⟨false,true,J,rfl,Or.inl rfl⟩⟩⟩

theorem wrap17 : plus (some M) false ≠ none := by decide

theorem partial17 : Interface plus (some A) (some B) (some F) (some G) (some H) (some I) (some K) (some L) (some M) (some N) (some Q) := by
  refine ⟨rfl,⟨(some A),rfl⟩,⟨(some M),rfl⟩,⟨(some B),rfl⟩,⟨(some F),rfl⟩,rfl,⟨(some H),rfl⟩,rfl,⟨(some I),rfl⟩,rfl,
    ⟨(some A),rfl⟩,rfl,⟨(some N),rfl⟩,rfl,⟨(some L),rfl⟩,rfl,⟨(some N),rfl⟩,⟨(some B),rfl⟩,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Or.inr ⟨false,true,(some D),rfl,Or.inr ⟨false,true,(some O),rfl,Or.inr ⟨true,true,(some B),rfl,rfl⟩⟩⟩
  · exact Or.inr ⟨false,true,(some D),rfl,Or.inr ⟨true,false,(some P),rfl,Or.inr ⟨true,false,(some Q),rfl,rfl⟩⟩⟩
  · exact Or.inr ⟨false,true,(some D),rfl,Or.inr ⟨false,true,(some O),rfl,Or.inr ⟨true,false,(some P),rfl,Or.inr ⟨true,false,(some Q),rfl,rfl⟩⟩⟩⟩
  · exact Or.inr ⟨false,false,(some E),rfl,Or.inr ⟨false,false,(some J),rfl,Or.inr ⟨false,true,(some P),rfl,Or.inr ⟨true,false,(some Q),rfl,rfl⟩⟩⟩⟩
  · exact Or.inr ⟨false,false,(some E),rfl,Or.inr ⟨false,true,(some P),rfl,Or.inr ⟨true,false,(some Q),rfl,rfl⟩⟩⟩
  · exact ⟨(some P),Or.inr ⟨true,false,(some Q),rfl,rfl⟩,
      Or.inr ⟨true,true,(some P),rfl,Or.inr ⟨true,false,(some Q),rfl,rfl⟩⟩⟩
  · exact ⟨3,false,false,(some E),rfl,Or.inr ⟨false,false,(some J),rfl,
       Or.inr ⟨false,true,(some J),rfl,Or.inl rfl⟩⟩⟩

/-- A direct check of the two short runs. With 16 blank cells
on each side no unrepresented cell can be read in 14 steps. -/
def run {T : Type} (μ : Rules T) (x : Loc T) : Nat → Option (Loc T)
  | 0 => some x
  | n+1 => (μ x.s (x.r.headD false)).bind fun i => run μ (move x i.1 i.2.1 i.2.2) n

def zeroes (n : Nat) := List.replicate n false

def start {T : Type} (s : T) : Loc T := ⟨s,zeroes 16,zeroes 16⟩

theorem cut_hits : run cut (start D) 12 =
    some ⟨M,zeroes 16,false::false::true::zeroes 13⟩ := rfl

theorem cut_stops : run cut (start D) 13 = none := rfl

theorem plus_hits : run plus (start (some D)) 13 =
    some ⟨none,zeroes 17,false::true::zeroes 13⟩ := rfl

theorem plus_stops : run plus (start (some D)) 14 = none := rfl

end R99.Example
#print axioms R99.occupied
#print axioms R99.bound
#print axioms R99.only_hole
#print axioms R99.partial_bound
#print axioms R99.Example.cut16
#print axioms R99.Example.full16
#print axioms R99.Example.partial17
