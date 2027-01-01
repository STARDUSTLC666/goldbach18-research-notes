import TmGoldbach17BlankSearch
/-! EJ identifies E and J in the accepted machine and keeps the J row.
Only three zeros separate the operand from an arbitrary left history.
Adapted from ZeroStart.Glory by dukedomlyx with OpenAI Codex. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM102.EJ
open ZeroStart
inductive S where
  | A | B | C | D | E | F | G | H | I | K | L | M | N | O | P | Q
  deriving DecidableEq
open S

def code : Code := ⟨true,false,false,true,false,true⟩
def marks : Labels S := ⟨A,B,C,F,G,H,I,K,L,M,N⟩

def prog : Rules S
  | A, false => some (false,true,K)
  | A, true => some (true,true,A)
  | B, false => some (false,false,C)
  | B, true => some (true,true,B)
  | C, false => some (true,false,F)
  | C, true => some (true,false,G)
  | D, false => some (false,true,B)
  | D, true => some (true,false,P)
  | E, false => some (false,true,E)
  | E, true => some (false,true,P)
  | F, false => some (true,true,F)
  | F, true => some (true,false,M)
  | G, false => some (false,false,H)
  | G, true => some (false,false,G)
  | H, false => some (true,false,I)
  | H, true => some (true,false,H)
  | I, false => some (false,true,A)
  | I, true => some (false,true,L)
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

theorem core : Core prog marks code := by constructor <;> rfl

def block (n : Nat) (tail : Bits) := pad true n (false::tail)
def point (p q : Nat) (l r : Bits) :=
  trial marks code (p-2) 0 l (block (q-1) r)
def other (p q : Nat) (l r : Bits) :=
  trial marks code (q-2) 0 (block (p-1) l) r
def flag (s a : Nat) (l r : Bits) := atK marks code a 0 s l r
def yes (p q : Nat) (l r : Bits) := flag (q-1) 0 (block (p-1) l) r

theorem positive (s k : Nat) (l r : Bits) :
    ZeroStart.Path (tick prog) (flag s 0 l (block (k+1) r)) (other (s+1) (k+2) l r) := by
  change ZeroStart.Path (tick prog) ⟨K,false::block s l,true::false::block (k+1) r⟩ _
  unfold block
  rw [pad_s true k]
  apply (right1 (show prog K true = some (false,true,D) from rfl) _ _).trans
  apply (right1 (show prog D false = some (false,true,B) from rfl) _ _).trans
  apply (right1 (show prog B true = some (true,true,B) from rfl) _ _).trans
  apply (across (show prog B true = some (true,true,B) from rfl) k _ _).trans
  unfold other trial
  change ZeroStart.Path (tick prog) _ ⟨B,pad true (k+1) (false::false::false::block s l),false::r⟩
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
  Lpos O (pad true k (false::false::false::l)) (false::block (q+1) r)

theorem load (k q : Nat) (l r : Bits) :
    ZeroStart.Path (tick prog) (slider 0 (false::l) (block (k+2) (block q r))) (settle k q l r) := by
  change ZeroStart.Path (tick prog) ⟨Q,false::l,false::block (k+2) (block q r)⟩ _
  unfold block
  rw [pad_s true (k+1)]
  apply (left1 (show prog Q false = some (false,false,E) from rfl) _ _).trans
  apply (right1 (show prog E false = some (false,true,E) from rfl) _ _).trans
  apply (right1 (show prog E false = some (false,true,E) from rfl) _ _).trans
  apply (right1 (show prog E true = some (false,true,P) from rfl) _ _).trans
  apply (across (show prog P true = some (true,true,P) from rfl) (k+1) _ _).trans
  rw [pad_s true k]
  apply (left1 (show prog P false = some (true,false,Q) from rfl) _ _).trans
  unfold settle block
  rw [pad_s true q]
  exact left1 (show prog Q true = some (false,false,O) from rfl) _ _

theorem next (k q : Nat) (l r : Bits) :
    ZeroStart.Path (tick prog) (settle (k+1) q l r) (point (k+2) (q+2) l r) := by
  unfold settle point trial
  change ZeroStart.Path (tick prog) _ ⟨B,pad true (k+1) (false::false::false::l),false::block (q+1) r⟩
  rw [pad_s true k]
  exact right1 (show prog O true = some (true,true,B) from rfl) _ _

theorem stop (q : Nat) (l r : Bits) : ∃ t, Stops (tick prog) (settle 0 q l r) t := by
  exact ⟨0,settle 0 q l r,rfl,rfl⟩

theorem leftBack (s a k q : Nat) (l r : Bits) (sz : s+a+2=k+3) :
    ZeroStart.Path (tick prog) (flag s (a+1) l (block q r)) (point (k+2) (q+2) l r) := by
  apply (negative s a _ _).trans
  rw [sz]
  exact (load (k+1) q _ _).trans (next k q _ _)

/-- A right-hand failure discards the active left operand into history,
then jumps to the row q+1. No predicate on old history l is needed. -/
theorem reset (s a p q : Nat) (l r : Bits) (sz : s+a+2=q) (lo : 4 ≤ q) :
    ZeroStart.Path (tick prog) (flag s (a+1) (block (p-1) l) (false::r))
      (point (q-1) 2 (block (p-1) l) r) := by
  apply (negative s a _ _).trans
  rw [sz]
  have h := load (q-2) 0 (block (p-1) l) r
  rw [show q-2+2=q by omega] at h
  apply h.trans
  rw [show q-2=q-3+1 by omega]
  have g := next (q-3) 0 (block (p-1) l) r
  rw [show q-3+2=q-1 by omega] at g
  exact g

def buffer (t j : Nat) (l r : Bits) :=
  Preload.start marks code 1 t j l (false::r)

theorem join (t j : Nat) (l r : Bits) :
    ZeroStart.Path (tick prog) (yes (t+2) (j+1) l (false::false::r)) (buffer t (j+1) l r) := by
  change ZeroStart.Path (tick prog) ⟨K,false::block j (block (t+1) l),
    true::false::false::false::r⟩ _
  unfold block
  rw [pad_s true t]
  apply (right1 (show prog K true = some (false,true,D) from rfl) _ _).trans
  apply (right1 (show prog D false = some (false,true,B) from rfl) _ _).trans
  apply (left1 (show prog B false = some (false,false,C) from rfl) _ _).trans
  apply (left1 (show prog C false = some (true,false,F) from rfl) _ _).trans
  apply (right1 (show prog F false = some (true,true,F) from rfl) _ _).trans
  apply (left1 (show prog F true = some (true,false,M) from rfl) _ _).trans
  apply (left1 (show prog M true = some (true,false,G) from rfl) _ _).trans
  apply (left1 (show prog G false = some (false,false,H) from rfl) _ _).trans
  apply (back (show prog H true = some (true,false,H) from rfl) j _ _).trans
  apply (left1 (show prog H false = some (true,false,I) from rfl) _ _).trans
  apply (right1 (show prog I true = some (false,true,L) from rfl) _ _).trans
  apply (right1 (show prog L true = some (true,true,L) from rfl) _ _).trans
  apply (across (show prog L true = some (true,true,L) from rfl) j _ _).trans
  rw [pad_append]
  apply (right1 (show prog L false = some (false,true,F) from rfl) _ _).trans
  apply (left1 (show prog F true = some (true,false,M) from rfl) _ _).trans
  apply (right1 (show prog M false = some (false,true,B) from rfl) _ _).trans
  apply (right1 (show prog B true = some (true,true,B) from rfl) _ _).trans
  exact right1 (show prog B true = some (true,true,B) from rfl) _ _

theorem route (t j : Nat) (l r : Bits) (odd : t % 2=1) :
    ZeroStart.Path (tick prog) (buffer t j l r) (point (t+2+j) 2 l r) := by
  have path := Preload.first core 1 t j l (false::r)
  rw [odd,show 1-1=0 by omega] at path
  have b := leftBack (j+1+t) 0 (t+j) 0 l r (by omega)
  rw [show t+j+2=t+2+j by omega] at b
  exact path.trans b

theorem rise (p q : Nat) (l r : Bits) (lp : p.Prime) (big : 3 ≤ p) (right : 1 ≤ q) :
    ZeroStart.Path (tick prog) (yes p q l (false::false::r)) (point (p+q) 2 l r) := by
  have a := odd_or_two' lp
  obtain ⟨t,rfl⟩ : ∃ t,p=t+2 := ⟨p-2,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j,q=j+1 := ⟨q-1,by omega⟩
  exact (join t j l r).trans (route t (j+1) l r (by omega))

def started : Zipper S := ⟨B,pad true 5 (pad false 3 []),[false,true]⟩

set_option maxRecDepth 8192 in
theorem boot : iter (tick prog) (seed C) 173 = some started := by
  rfl

end TM102.EJ
#print axioms TM102.EJ.reset
#print axioms TM102.EJ.boot
