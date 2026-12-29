import Rotor
/-! Adapted from the 17-state proof by dukedomlyx with OpenAI Codex.
Changes include the dispatch, the residue counter wrap and the left entry. -/
set_option autoImplicit false
namespace TM16.Bridge
open ZeroStart
open S

theorem core : Rotor marks code := by
  constructor <;> first | exact ⟨rfl,rfl⟩ | exact ⟨O,wrapRight,⟨rfl,rfl⟩⟩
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

def strip (k : ℕ) (l r : Bits) : Zipper S :=
  ⟨Q,pad true k (false::false::false::false::l),true::true::r⟩

theorem collect (k : Nat) (l r : Bits) :
    Path watch (slider 0 (false::false::l) (block (k+2) r)) (strip k l r) := by
  change Path watch ⟨Q,false::false::l,false::block (k+2) r⟩ _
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
  apply (goLeft (show InstrOK Q false (false,false,E) from ⟨rfl,rfl⟩) _ _).trans
  apply (goLeft (show InstrOK E false (false,false,J) from ⟨rfl,rfl⟩) _ _).trans
  apply (goRight (show InstrOK J true (false,true,P) from ⟨rfl,rfl⟩) _ _).trans
  exact (goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,rfl⟩) _ _).trans move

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

end TM16.Bridge
#print axioms TM16.Bridge.leftTrial
#print axioms TM16.Bridge.rightBack
