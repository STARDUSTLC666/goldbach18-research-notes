import ReturnGraph16
/-! Exact positive paths for arbitrary remainders and a 16-state example. -/
namespace TM16.Pivot
open ZeroStart

variable {σ : Type} {P : Rules σ} {q : Labels σ} {c : Code} {d x : σ}

/-- A direct hand-off opens the right trial for every operand size. -/
theorem pivot (h : Direct P q c d x)
    (write : P q.k (!c.v) = some (c.z,true,d)) (guardEq : c.z = !c.x)
    (s k : Nat) (l r : Bits) :
    Path (tick P) (atK q c 0 0 s l (pad c.u (k+1) ((!c.u)::r)))
      (trial q c k 0 (guard c s l) r) := by
  change Path (tick P) ⟨q.k,c.z :: guard c s l, (!c.v)::(!c.u)::pad c.u (k+1) ((!c.u)::r)⟩ _
  rw [pad_s c.u k]
  apply (right1 write _ _).trans
  apply (right1 h.start _ _).trans
  apply (right1 h.digit _ _).trans
  apply (across h.core.erase k _ _).trans
  change Path (tick P) ⟨q.b,pad (!c.w) k ((!c.w)::c.w::c.z::c.z::guard c s l),(!c.u)::r⟩
    ⟨q.b,pad (!c.w) (k+1) (c.w::c.z::(!c.x)::guard c s l),(!c.u)::r⟩
  rw [pad_append,guardEq]
  exact ZeroStart.Path.refl _ _

theorem primeExit (h : Core P q c) (k : Nat) (hp : Nat.Prime (k+2)) (l r : Bits) :
    Path (tick P) (trial q c k 0 l r) (atK q c 0 0 (k+1) l r) := by
  obtain ⟨a,s,hit,eq,way⟩ := fullTrial h (k+2) k 0 l r (by omega) (by omega)
  have := hit.prime.mp hp
  rw [show a=0 by omega,show s=k+1 by omega] at way
  exact way

/-- After both primes the head sees blank to the right, with marker w
immediately on the left as in turns. -/
theorem double (h : Direct P q c d x)
    (write : P q.k (!c.v) = some (c.z,true,d)) (guardEq : c.z = !c.x)
    (p k : Nat) (lp : Nat.Prime (p+2)) (rp : Nat.Prime (k+2)) (l r : Bits) :
    Path (tick P) (trial q c p 0 l (pad c.u (k+1) ((!c.u)::r)))
      ⟨x,c.w::c.z::c.z::guard c (k+1) (guard c (p+1) l),r⟩ := by
  apply (primeExit h.core p lp _ _).trans
  apply (pivot h write guardEq _ _ _ _).trans
  apply (primeExit h.core k rp _ _).trans
  change Path (tick P) ⟨q.k,c.z :: guard c (k+1) (guard c (p+1) l),(!c.v)::(!c.u)::r⟩ _
  apply (right1 write _ _).trans
  exact right1 h.start _ _

namespace Short
/- The order is A B D E F G H I K L M N O P Q X.
Both left-slide commands at E and J use the same row E. -/
abbrev S := Fin 16

def program : Rules S := fun s b =>
  match s.val with
  | 0 => if b then some (true,true,0) else some (false,true,8)
  | 1 => if b then some (true,true,1) else some (false,false,10)
  | 2 => if b then some (true,false,13) else some (false,true,15)
  | 3 => if b then some (false,true,13) else some (false,true,3)
  | 4 => if b then some (true,false,10) else some (true,true,4)
  | 5 => if b then some (false,false,5) else some (false,false,6)
  | 6 => if b then some (true,false,6) else some (true,false,7)
  | 7 => if b then some (false,true,9) else some (false,true,0)
  | 8 => if b then some (false,true,2) else some (false,true,11)
  | 9 => if b then some (true,true,9) else some (false,true,4)
  | 10 => if b then some (true,false,5) else some (false,true,1)
  | 11 => if b then some (true,true,1) else some (true,true,11)
  | 12 => if b then some (true,true,1) else none
  | 13 => if b then some (true,true,13) else some (true,false,14)
  | 14 => if b then some (false,false,12) else some (false,false,3)
  | _ => if b then some (true,true,1) else some (false,false,14)

def marks : Labels S := ⟨0,1,10,4,5,6,7,8,9,10,11⟩
def code : Code := Glory.code

theorem core : Core program marks code := by constructor <;> rfl
theorem direct : Direct program marks code 2 15 := ⟨core,rfl,⟨false,rfl⟩,rfl,rfl⟩
theorem restart : turns program code.w 15 :=
  ⟨2,[],false,false,14,rfl,false,false,3,rfl,by change (-2 : Int) < -1; decide⟩

def block (n : Nat) (tail : Bits) := pad true n (false::tail)
def point (p q : Nat) (l r : Bits) :=
  trial marks code (p-2) 0 (false::l) (block (q-1) r)
def flag (s a : Nat) (l r : Bits) := atK marks code a 0 s l r

theorem both (p k : Nat) (lp : Nat.Prime (p+2)) (rp : Nat.Prime (k+2)) (l r : Bits) :
    Path (tick program) (point (p+2) (k+2) l r)
      ⟨15,false::false::false::block (k+1) (block (p+1) (false::l)),r⟩ :=
  double direct rfl rfl p k lp rp _ _

def slider (s : Nat) (l r : Bits) : Zipper S :=
  ⟨14,pad true s l,false::r⟩
theorem slide (s : Nat) (l r : Bits) :
    Path (tick program) (slider s l r) (slider 0 l (pad true s r)) := by
  induction s generalizing r with
  | zero => exact ZeroStart.Path.refl _ _
  | succ s ih =>
    unfold slider
    rw [pad_s true s l,←pad_append true s r]
    apply (left1 (show program 14 false = some (false,false,3) from rfl) _ _).trans
    apply (right1 (show program 3 true = some (false,true,13) from rfl) _ _).trans
    apply (left1 (show program 13 false = some (true,false,14) from rfl) _ _).trans
    exact ih _

theorem negative (s a : Nat) (l r : Bits) :
    Path (tick program) (flag s (a+1) l r)
      (slider 0 (false::l) (block (s+a+2) r)) := by
  change Path (tick program) ⟨8,false::block s l,true::block (a+1) r⟩ _
  unfold block
  rw [pad_s true a]
  apply (right1 (show program 8 true = some (false,true,2) from rfl) _ _).trans
  apply (left1 (show program 2 true = some (true,false,13) from rfl) _ _).trans
  apply (left1 (show program 13 false = some (true,false,14) from rfl) _ _).trans
  apply (slide s (false::l) (true::true::pad true a (false::r))).trans
  rw [←pad_s true a,←pad_s true (a+1),pad_merge,show s+(a+1+1)=s+a+2 by omega]
  exact ZeroStart.Path.refl _ _

def settle (k q : Nat) (l r : Bits) : Zipper S :=
  Lpos 12 (pad true k (false::false::false::false::l)) (false::block (q+1) r)

theorem load (k q : Nat) (l r : Bits) :
    Path (tick program) (slider 0 (false::false::l) (block (k+2) (block q r))) (settle k q l r) := by
  change Path (tick program) ⟨14,false::false::l,false::block (k+2) (block q r)⟩ _
  unfold block
  rw [pad_s true (k+1)]
  apply (left1 (show program 14 false = some (false,false,3) from rfl) _ _).trans
  apply (right1 (show program 3 false = some (false,true,3) from rfl) _ _).trans
  apply (right1 (show program 3 false = some (false,true,3) from rfl) _ _).trans
  apply (right1 (show program 3 true = some (false,true,13) from rfl) _ _).trans
  apply (across (show program 13 true = some (true,true,13) from rfl) (k+1) _ _).trans
  rw [pad_s true k]
  apply (left1 (show program 13 false = some (true,false,14) from rfl) _ _).trans
  unfold settle block
  rw [pad_s true q]
  exact left1 (show program 14 true = some (false,false,12) from rfl) _ _

theorem next (k q : Nat) (l r : Bits) :
    Path (tick program) (settle (k+1) q l r) (point (k+2) (q+2) l r) := by
  unfold settle point trial
  change Path (tick program) _ ⟨1,pad true (k+1) (false::false::false::false::l),false::block (q+1) r⟩
  rw [pad_s true k]
  exact right1 (show program 12 true = some (true,true,1) from rfl) _ _

theorem stop (q : Nat) (l r : Bits) : ∃ t, Stops (tick program) (settle 0 q l r) t := by
  exact ⟨0,settle 0 q l r,rfl,rfl⟩

theorem leftBack (s a k q : Nat) (l r : Bits) (sz : s+a+2=k+3) :
    Path (tick program) (flag s (a+1) (false::l) (block q r)) (point (k+2) (q+2) l r) := by
  apply (negative s a _ _).trans
  rw [sz]
  exact (load (k+1) q _ _).trans (next k q _ _)


theorem leftComposite (p k : Nat) (big : 4 ≤ p) (right : 2 ≤ k)
    (np : ¬p.Prime) (l r : Bits) :
    Path (tick program) (point p k l r) (point (p-1) (k+1) l r) := by
  obtain ⟨a,s,hit,eq,run⟩ := fullTrial core p (p-2) 0
    (false::l) (block (k-1) r) (by omega) (by omega)
  apply run.trans
  cases a with
  | zero => exact False.elim (np (hit.prime.mpr rfl))
  | succ a =>
    have b := leftBack s a (p-3) (k-1) l r (by omega)
    rw [show p-3+2=p-1 by omega,show k-1+2=k+1 by omega] at b
    exact b


/-- The merged E=J row never looks behind the slide's leftmost zero. -/
theorem goBack (k q : Nat) (l r : Bits) :
    Path (tick program) (slider 0 (false::l) (block (k+3) (block q r)))
      (trial marks code k 0 l (block (q+1) r)) := by
  change Path (tick program) ⟨14,false::l,false::block (k+3) (block q r)⟩ _
  unfold block
  rw [pad_s true (k+2)]
  apply (left1 (show program 14 false = some (false,false,3) from rfl) _ _).trans
  apply (right1 (show program 3 false = some (false,true,3) from rfl) _ _).trans
  apply (right1 (show program 3 false = some (false,true,3) from rfl) _ _).trans
  apply (right1 (show program 3 true = some (false,true,13) from rfl) _ _).trans
  apply (across (show program 13 true = some (true,true,13) from rfl) (k+2) _ _).trans
  rw [pad_s true (k+1),pad_s true k]
  apply (left1 (show program 13 false = some (true,false,14) from rfl) _ _).trans
  apply (left1 (show program 14 true = some (false,false,12) from rfl) _ _).trans
  rw [pad_s true q]
  exact right1 (show program 12 true = some (true,true,1) from rfl) _ _

theorem singleDrop (k q : Nat) (np : ¬ Nat.Prime (k+3)) (l r : Bits) :
    Path (tick program) (trial marks code (k+1) 0 l (block q r))
      (trial marks code k 0 l (block (q+1) r)) := by
  obtain ⟨a,s,hit,eq,run⟩ := fullTrial core (k+3) (k+1) 0 l (block q r) (by omega) (by omega)
  apply run.trans
  cases a with
  | zero => exact False.elim (np (hit.prime.mpr rfl))
  | succ a =>
    apply (negative s a l (block q r)).trans
    rw [show s+a+2=k+3 by omega]
    exact goBack k q l r

/-- The error on a composite right operand is an unintended change of row.
For p prime and q,q−1 composite, the right failure goes to (q−2,3).
The original left field now lies outside the active operands. -/
theorem wrongRow (p q : Nat) (lp : Nat.Prime (p+2))
    (bad : ¬Nat.Prime (q+4)) (prev : ¬Nat.Prime (q+3)) (l r : Bits) :
    Path (tick program) (point (p+2) (q+4) l (false::r))
      (trial marks code q 0 (block (p+1) (false::l)) (block 2 r)) := by
  apply (primeExit core p lp _ _).trans
  apply (pivot direct rfl rfl (p+1) (q+2) (false::l) (false::r)).trans
  apply (singleDrop (q+1) 0 bad (block (p+1) (false::l)) r).trans
  exact singleDrop q 1 prev _ r

theorem example98 (l r : Bits) :
    Path (tick program) (point 89 9 l (false::r)) (trial marks code 5 0 (block 88 (false::l)) (block 2 r)) :=
  wrongRow 87 5 (by decide) (by decide) (by decide) l r

end Short
end TM16.Pivot
#print axioms TM16.Pivot.double
#print axioms TM16.Pivot.Short.restart
#print axioms TM16.Pivot.Short.both
#print axioms TM16.Pivot.Short.leftComposite

#print axioms TM16.Pivot.Short.wrongRow
#print axioms TM16.Pivot.Short.example98
