import NineSignal
/-!
# Reading the largest proper divisor using states alone

The middle K of the first A,K,G is the reference time. Subsequent
returns to K are separated by 2s+6, 2s+8, ... where s=n-d.
-/
set_option autoImplicit false
namespace TM16.Nine.Signal
open ZeroStart

/-- Every state strictly before the endpoint is different from K. -/
def quiet : Nat → Zipper S → Zipper S → Prop
  | 0, a, b => a=b
  | n+1, a, b => a.state ≠ 6 ∧ ∃ z, run9 a = some z ∧ quiet n z b

theorem join {u v : Nat} {a b c : Zipper S} (z : quiet u a b) (w : quiet v b c) :
    quiet (u+v) a c := by
  induction u generalizing a with
  | zero =>
    change a=b at z
    rw [Nat.zero_add,z]
    exact w
  | succ n ih =>
    obtain ⟨ne,x,hx,tail⟩ := z
    rw [Nat.succ_add]
    exact ⟨ne,x,hx,ih tail⟩

theorem reaches {n : Nat} {a b : Zipper S} (h : quiet n a b) :
    iter run9 a n = some b := by
  induction n generalizing a with
  | zero => exact congrArg some h
  | succ n ih =>
    obtain ⟨_,z,e,t⟩ := h
    rw [Nat.add_comm n 1,iter_add]
    change (run9 a).bind _ = _
    rw [e]
    exact ih t

theorem silence {n : Nat} {a b : Zipper S} (h : quiet n a b)
    (k : Nat) (lt : k<n) (z : Zipper S) (e : iter run9 a k = some z) : z.state ≠ 6 := by
  induction n generalizing a k with
  | zero => omega
  | succ n ih =>
    obtain ⟨ne,x,hx,tail⟩ := h
    cases k with
    | zero =>
      have := Option.some.inj e
      subst z
      exact ne
    | succ k =>
      rw [Nat.add_comm k 1,iter_add] at e
      change (run9 a).bind _ = _ at e
      rw [hx] at e
      exact ih tail k (by omega) e

theorem sweepH (s : Nat) (r : Bits) :
    quiet (s+1) (Lpos (4 : S) (pad true s [false]) r)
      ⟨5,[],false::pad true (s+1) r⟩ := by
  induction s generalizing r with
  | zero => exact ⟨by change (4:S) ≠ 6; decide,_,rfl,rfl⟩
  | succ s ih =>
    rw [pad_s true s]
    have h := ih (true::r)
    rw [pad_append] at h
    exact ⟨by change (4:S) ≠ 6; decide,_,rfl,h⟩

theorem sweepA (s : Nat) (l r : Bits) :
    quiet (s+1) ⟨0,l,pad true s (false::r)⟩ ⟨6,false::pad true s l,r⟩ := by
  induction s generalizing l with
  | zero => exact ⟨by change (0:S) ≠ 6; decide,_,rfl,rfl⟩
  | succ s ih =>
    rw [pad_s true s (false::r)]
    have h := ih (true::l)
    rw [pad_append] at h
    exact ⟨by change (0:S) ≠ 6; decide,_,rfl,h⟩

def afterK (s a : Nat) : Zipper S :=
  ⟨3,pad true s [false],false::true::pad true a [false]⟩

theorem stepK (s a : Nat) : run9 (output s a) = some (afterK s a) := rfl

theorem cycle (s a : Nat) : quiet (2*s+5) (afterK s a) (output (s+1) a) := by
  let r := true::pad true a [false]
  have g : quiet 1 (afterK s a) (Lpos (4 : S) (pad true s [false]) (false::r)) :=
    ⟨by change (3:S) ≠ 6; decide,_,rfl,rfl⟩
  have i : quiet 1 ⟨5,[],false::pad true (s+1) (false::r)⟩
      ⟨0,[false],pad true (s+1) (false::r)⟩ := ⟨by change (5:S) ≠ 6; decide,_,rfl,rfl⟩
  rw [show 2*s+5=1+(s+1)+1+(s+1+1) by omega]
  exact join (join (join g (sweepH s (false::r))) i) (sweepA (s+1) [false] r)

def atPort (start : Zipper S) (n : Nat) :=
  ∃ z, iter run9 start n = some z ∧ z.state = 6

def gap (start : Zipper S) (t g : Nat) :=
  0 < g ∧ atPort start (t+1+g) ∧ ∀ k, 0<k → k<g → ¬atPort start (t+1+k)

theorem advance {start : Zipper S} {t s a : Nat}
    (e : iter run9 start (t+1) = some (output s a)) :
    gap start t (2*s+6) ∧ iter run9 start (t+1+(2*s+6)) = some (output (s+1) a) := by
  have firstStep : iter run9 start (t+1+1) = some (afterK s a) :=
    followed e (show iter run9 (output s a) 1 = _ from stepK s a)
  have last : iter run9 start (t+1+(2*s+6)) = some (output (s+1) a) := by
    rw [show t+1+(2*s+6)=t+1+1+(2*s+5) by omega]
    exact followed firstStep (reaches (cycle s a))
  refine ⟨⟨by omega,⟨_,last,rfl⟩,?_⟩,last⟩
  rintro k lo hi ⟨z,hz,b⟩
  rw [show t+1+k=t+1+1+(k-1) by omega,iter_add,firstStep] at hz
  exact silence (cycle s a) (k-1) (by omega) z hz b

theorem read (n : Nat) (hn : 2 ≤ n) :
    ∃ t g d, first (input n) t ∧ gap (input n) t g ∧ Hit n d ∧
      g+2*d=2*n+6 ∧ (n.Prime ↔ g=2*n+4) := by
  obtain ⟨t,s,a,hit,step,proper,eq,prime⟩ := factor n hn
  exact ⟨t,2*s+6,a+1,hit,(advance step).1,proper,by omega,by rw [prime];omega⟩

theorem unique {z : Zipper S} {t u g b : Nat} (f : first z t) (f' : first z u)
    (a : gap z t g) (a' : gap z u b) : t=u ∧ g=b := by
  have eq : t=u := by
    rcases lt_trichotomy t u with lt|e|gt
    · exact False.elim (f'.2 _ lt f.1)
    · exact e
    · exact False.elim (f.2 _ gt f'.1)
  subst u
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy g b with lt|e|gt
  · exact False.elim (a'.2.2 _ a.1 lt a.2.1)
  · exact e
  · exact False.elim (a.2.2 _ a'.1 gt a'.2.1)

theorem primeCriterion (n : Nat) (hn : 2 ≤ n) :
    n.Prime ↔ ∃ t, first (input n) t ∧ gap (input n) t (2*n+4) := by
  obtain ⟨t,g,d,f,h,_,_,eq⟩ := read n hn
  constructor
  · intro hp
    exact ⟨t,f,eq.mp hp ▸ h⟩
  · rintro ⟨u,f',h'⟩
    exact eq.mpr (unique f f' h h').2

theorem later {start : Zipper S} {t s a : Nat}
    (e : iter run9 start (t+1) = some (output s a)) (k : Nat) :
    let u := t + k*(2*s+5+k)
    iter run9 start (u+1) = some (output (s+k) a) ∧ gap start u (2*(s+k)+6) := by
  dsimp
  have h : iter run9 start (t+k*(2*s+5+k)+1) = some (output (s+k) a) := by
    induction k with
    | zero => simpa using e
    | succ k ih =>
      rw [show t+k.succ*(2*s+5+k.succ)+1=t+k*(2*s+5+k)+1+(2*(s+k)+6) by rw [Nat.succ_eq_add_one];ring,
        ← Nat.add_assoc]
      exact (advance ih).2
  exact ⟨h,(advance h).1⟩

end TM16.Nine.Signal
#print axioms TM16.Nine.Signal.read
#print axioms TM16.Nine.Signal.primeCriterion
#print axioms TM16.Nine.Signal.later
