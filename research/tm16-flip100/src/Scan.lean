import Wheel
/-! Adapted from the 17-state proof by dukedomlyx with OpenAI Codex.
Changes include the dispatch, the residue counter wrap and the left entry. -/
set_option autoImplicit false
namespace TM100.Flip
open ZeroStart
open S

theorem core : Rotor marks code := by
  constructor <;> first | exact rfl | exact ⟨O,wrapRight,rfl⟩
def block (n : Nat) (tail : Bits) := pad true n (false::tail)
def point (p q : Nat) (l r : Bits) :=
  Lpos M (pad true (p-1) (false::false::false::false::l)) (false::block (q-1) r)
def other (p q : Nat) (l r : Bits) :=
  trial marks code (q-2) 0 (block (p-1) (false::l)) r
def flag (s a : Nat) (l r : Bits) := atK marks code a 0 s l r
def yes (p q : Nat) (l r : Bits) := flag (q-1) 0 (block (p-1) (false::l)) r

theorem positive (s k : Nat) (l r : Bits) :
    Path go (flag s 0 (false::l) (block (k+1) r)) (other (s+1) (k+2) l r) := by
  change Path go ⟨K,false::block s (false::l),false::false::block (k+1) r⟩ _
  unfold block
  rw [pad_s true k]
  apply (goRight (show Action K false (false,true,D) from rfl) _ _).trans
  apply (goRight (show Action D false (false,true,O) from rfl) _ _).trans
  apply (goRight (show Action O true (true,true,B) from rfl) _ _).trans
  apply (goAcross (show Action B true (true,true,B) from rfl) k _ _).trans
  unfold other trial
  change Path go _ ⟨B,pad true (k+1) (false::false::false::block s (false::l)),false::r⟩
  rw [pad_append]
  exact ZeroStart.Path.refl _ _

def slider (s : Nat) (l r : Bits) : Zipper S :=
  ⟨Q,pad true s l,false::r⟩

theorem slide (s : Nat) (l r : Bits) :
    Path go (slider s l r) (slider 0 l (pad true s r)) := by
  induction s generalizing r with
  | zero => exact ZeroStart.Path.refl _ _
  | succ s ih =>
    unfold slider
    rw [pad_s true s l,←pad_append true s r]
    apply (goLeft (show Action Q false (false,false,E) from rfl) _ _).trans
    apply (goRight (show Action E true (false,true,P) from rfl) _ _).trans
    apply (goLeft (show Action P false (true,false,Q) from rfl) _ _).trans
    exact ih _

theorem negative (s a : Nat) (l r : Bits) :
    Path go (flag s (a+1) l r)
      (slider 0 (false::l) (block (s+a+2) r)) := by
  change Path go ⟨K,false::block s l,false::block (a+1) r⟩ _
  unfold block
  rw [pad_s true a]
  apply (goRight (show Action K false (false,true,D) from rfl) _ _).trans
  apply (goLeft (show Action D true (true,false,P) from rfl) _ _).trans
  apply (goLeft (show Action P false (true,false,Q) from rfl) _ _).trans
  apply (slide s (false::l) (true::true::pad true a (false::r))).trans
  rw [←pad_s true a,←pad_s true (a+1),pad_merge,show s+(a+1+1)=s+a+2 by omega]
  exact ZeroStart.Path.refl _ _

def settle (k q : Nat) (l r : Bits) : Zipper S :=
  Lpos M (pad true k (false::false::false::false::l)) (false::block (q+1) r)

def strip (k : ℕ) (l r : Bits) : Zipper S :=
  ⟨Q,pad true k (false::false::false::false::l),true::true::r⟩


def parity (n : ℕ) : S := if n%2=0 then P else R

theorem scan (n : ℕ) (l r : Bits) :
    Path go ⟨P,l,pad true n r⟩ ⟨parity n,pad true n l,r⟩ := by
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    match n with
    | 0 => exact ZeroStart.Path.refl _ _
    | 1 => exact ZeroStart.Path.step rfl
    | j+2 =>
      have a := ih j (by omega) (true::true::l)
      rw [pad_append, pad_append] at a
      rw [show parity (j+2)=parity j by unfold parity;rw [Nat.add_mod_right],
          pad_s true (j+1) r,pad_s true j r]
      exact ZeroStart.Path.trans (show Path go _ ⟨P,true::true::l,pad true j r⟩ from ⟨2,rfl⟩) a

def edge (k : ℕ) (l r : Bits) : Zipper S :=
  ⟨parity (k+1),pad true (k+1) (false::false::false::false::l),false::r⟩

theorem safeStrip (k : ℕ) (l r : Bits) :
    Path go (edge k l (true::r)) (strip k l (true::r)) := by
  unfold edge strip parity
  rw [pad_s true k]
  split
  · exact ⟨1,rfl⟩
  · exact ⟨3,rfl⟩

theorem toEdge (k : Nat) (l r : Bits) :
    Path go (slider 0 (false::false::l) (block (k+2) r)) (edge k l r) := by
  change Path go ⟨Q,false::false::l,false::block (k+2) r⟩ _
  unfold block
  rw [pad_s true (k+1)]
  apply (goLeft (show Action Q false (false,false,E) from rfl) _ _).trans
  apply (goLeft (show Action E false (false,false,J) from rfl) _ _).trans
  apply (goRight (show Action J false (false,true,J) from rfl) _ _).trans
  apply (goRight (show Action J false (false,true,J) from rfl) _ _).trans
  apply (goRight (show Action J false (false,true,J) from rfl) _ _).trans
  apply (goRight (show Action J true (false,true,P) from rfl) _ _).trans
  exact scan (k+1) _ _

theorem collect (k : Nat) (l r : Bits) :
    Path go (slider 0 (false::false::l) (block (k+2) (true::r))) (strip k l (true::r)) :=
  (toEdge _ _ _).trans (safeStrip _ _ _)

theorem load (k q : Nat) (l r : Bits) (pos : 1 ≤ q) :
    Path go (slider 0 (false::false::l) (block (k+2) (block q r))) (settle k q l r) := by
  obtain ⟨j,rfl⟩ : ∃ j,q=j+1 := ⟨q-1,by omega⟩
  unfold block
  rw [pad_s true j]
  apply (collect k l _).trans
  unfold settle strip block
  rw [pad_s true (j+1),pad_s true j]
  exact returnOK _ _

theorem cross (k q : Nat) (l r : Bits) (pos : 1 ≤ q) :
    Path go (slider 0 (false::block (k+2) (false::l)) (block q r))
      (settle k q l r) := by
  change Path go ⟨Q,false::block (k+2) (false::l),false::block q r⟩ _
  have path := slide (k+1) (false::false::l) (true::false::block q r)
  change Path go ⟨Q,block (k+1) (false::l),false::true::false::block q r⟩
    (slider 0 (false::false::l) (pad true (k+1) (true::false::block q r))) at path
  rw [pad_append] at path
  have move := path.trans (load _ _ _ _ pos)
  unfold block at move ⊢
  rw [pad_s true (k+1)]
  apply (goLeft (show Action Q false (false,false,E) from rfl) _ _).trans
  apply (goLeft (show Action E false (false,false,J) from rfl) _ _).trans
  apply (goRight (show Action J true (false,true,P) from rfl) _ _).trans
  exact (goLeft (show Action P false (true,false,Q) from rfl) _ _).trans move

theorem next (k q : Nat) (l r : Bits) :
    Path go (settle (k+1) q l r) (point (k+2) (q+2) l r) :=
  ZeroStart.Path.refl _ _

theorem leftBack (s a k q : Nat) (l r : Bits) (sz : s+a+2=k+3) (pos : 1 ≤ q) :
    Path go (flag s (a+1) (false::l) (block q r)) (point (k+2) (q+2) l r) := by
  apply (negative s a _ _).trans
  rw [sz]
  exact (load (k+1) q _ _ pos).trans (next k q _ _)

theorem rightBack (s a k q : Nat) (l r : Bits) (sz : s+a+2=q) :
    Path go (flag s (a+1) (block (k+2) (false::l)) r) (settle k q l r) := by
  apply (negative s a _ _).trans
  rw [sz]
  exact cross k q _ _ (by omega)

/-- The left trial starts at M, just after the usual B step. -/
theorem leftTrial (p q : Nat) (l r : Bits) (hp : 2 ≤ p) :
    ∃ a s, Hit p (a+1) ∧ s+a+1=p ∧
      Path go (point p q l r) (flag s a (false::l) (block (q-1) r)) := by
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

end TM100.Flip
#print axioms TM100.Flip.leftTrial
#print axioms TM100.Flip.rightBack
