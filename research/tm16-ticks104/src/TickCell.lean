import CountTail
import Mathlib.Tactic.Ring
/-! A unary counter after a search row. A first pass changes 00101
to 00001, returning left. On later visits the same five cells have
become a gap encoding 3, which the prime tester traverses. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace TM17.Three.Count.Cells
variable {p q n : ℕ}

def fresh (r : Bits) : Bits := false::false::true::false::true::r
def filled (r : Bits) := gap 3 r
def supply : ℕ → Bits → Bits
  | 0,r => r
  | k+1,r => fresh (supply k r)
def used : ℕ → Bits → Bits
  | 0,r => r
  | k+1,r => filled (used k r)

theorem markOne (l r : Bits) :
    Go table 16 (start l (fresh r)) (L 9 l (true::filled r)) := by
  cases l <;> rfl

theorem passOne (l r : Bits) :
    Go table 37 (start l (filled r)) (start (filled l) r) :=
  nextPrime (by decide : Nat.Prime 3) l r

theorem backOne (l r : Bits) :
    Go table 7 (L 9 (filled l) (true::r)) (L 9 l (true::filled r)) :=
  cross 3 l r

theorem markNext (u : ℕ) (l r : Bits) :
    Go table (16+44*u) (start l (used u (fresh r)))
      (L 9 l (true::used (u+1) r)) := by
  induction u generalizing l with
  | zero => exact markOne l r
  | succ u ih =>
    have a := ((passOne l _).plus (ih (filled l))).plus (backOne l _)
    exact a.time (by omega)

theorem usedSucc (u : ℕ) (r : Bits) : used u (filled r)=used (u+1) r := by
  induction u with
  | zero => rfl
  | succ u ih => exact congrArg filled ih

theorem skipAll (u : ℕ) (l r : Bits) :
    Go table (37*u) (start l (used u r)) (start (used u l) r) := by
  induction u generalizing l with
  | zero => exact Go.refl _ _
  | succ u ih =>
    have a := (passOne l _).plus (ih (filled l))
    rw [usedSucc] at a
    exact a.time (by omega)

theorem advanceCount (hp : p.Prime) (hq : q.Prime) (u : ℕ) (l r : Bits) :
    Go table (successCost p q + (16+44*u)) (point p q l (used u (fresh r)))
      (point (p-1) (q+1) l (used (u+1) r)) := by
  have path := ((accept hp hq l _).plus (markNext u _ r)).plus
    (reenter hp.two_le q l (used (u+1) r))
  exact path.time (by unfold successCost issued;omega)

theorem miss (hp : 2≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) (l r : Bits) :
    Go table (localTime p q) (point p q l r) (point (p-1) (q+1) l r) := by
  by_cases a : p.Prime
  · have b : ¬q.Prime := fun x => bad ⟨a,x⟩
    simpa [localTime,a,b] using rightComposite a hq b l r
  simpa [localTime,a] using leftComposite hp a q l r

end TM17.Three.Count.Cells
#print axioms TM17.Three.Count.Cells.markNext
#print axioms TM17.Three.Count.Cells.skipAll
#print axioms TM17.Three.Count.Cells.advanceCount
