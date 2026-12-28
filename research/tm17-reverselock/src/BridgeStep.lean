import BridgeCore
/-! Ten moves reuse the previous left and right gaps. The trial divisor
is q−1 so the next even number always has a visible factor if q≥3. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.Bridge
open Split (testTime trialCost)
variable (o : Slots) {p q : ℕ}

def accepted (p q : ℕ) (l r : Bits) :=
  gate q 0 (zero (p+1) (true::l)) (true::r)

def shortened (p q : ℕ) (l r : Bits) :=
  trial (q-2) p l (zero 3 (true::true::r))

def bothTime (p q : ℕ) := testTime p + (q+4) + testTime q

theorem pairSuccess (a : p.Prime) (b : q.Prime) (l r : Bits) :
    Go (table o) (bothTime p q) (pair p q l r) (accepted p q l r) := by
  have g := right o a b.two_le l r
  rw [(test o b.two_le [] []).1.zero.mpr b] at g
  exact g

theorem ten (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Go (table o) 10 (accepted p q l (false::false::r)) (shortened p q l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,q=k+2 := ⟨q-2,by omega⟩
  cases o <;> rfl

theorem transfer (a : p.Prime) (b : q.Prime) (l r : Bits) :
    Go (table o) (bothTime p q+10) (pair p q l (false::false::r)) (shortened p q l r) :=
  (pairSuccess o a b _ _).plus (ten o _ b.two_le _ _)

/-- The right-hand test uses its full divisor range. Only the even left
argument in the new row has its trial range shortened. -/
theorem nextComposite (a : p.Prime) (b : q.Prime) (hq : 3≤q) (he : 2 ∣ p+q) (l r : Bits) :
    ∃ x, 0<x ∧ x≤q-2 ∧ x+1 ∣ p+q ∧
      (∀ d, x+1<d → d≤q-1 → ¬d ∣ p+q) ∧
      Go (table o) (bothTime p q+10+trialCost (q-2) p)
        (pair p q l (false::false::r))
        (gate (p+q) x l (zero 3 (true::true::r))) := by
  obtain ⟨x,⟨dv,bd,maximal⟩,g⟩ :=
    bounded o (q-2) p (p+q) (by omega) l (zero 3 (true::true::r))
  have pos : 0<x := by
    by_contra! h
    exact maximal 2 (by omega) (by omega) he
  exact ⟨x,pos,bd,dv,fun d h k => maximal d h (by omega),(transfer o a b _ _).plus g⟩

theorem readComposite {x : ℕ} (pos : 0<x) (p : ℕ) (l r : Bits) :
    (gate p x l r).s=3 ∧ (gate p x l r).here=false := by
  cases x with
  | zero => omega
  | succ x => exact ⟨rfl,rfl⟩

def degenerate (p : ℕ) (l r : Bits) := shortened p 2 l r

theorem ignoresAll (p : ℕ) (l r : Bits) :
    Go (table o) (trialCost 0 p) (degenerate p l r)
      (gate (p+2) 0 l (zero 3 (true::true::r))) := by
  obtain ⟨x,⟨_,h,_⟩,g⟩ := bounded o 0 p (p+2) (by omega) l (zero 3 (true::true::r))
  rw [show x=0 by omega] at g
  exact g

def degenerateTime (p : ℕ) := trialCost 0 p + 6 + testTime 2 + 10

theorem plusTwo (p : ℕ) (l r : Bits) :
    Go (table o) (degenerateTime p) (degenerate p l (false::false::r))
      (degenerate (p+2) l r) := by
  have h := ignoresAll o p l (false::false::r)
  have move := rightEntry o (p+2) (by decide : 2≤2) l (false::false::r)
  obtain ⟨mark,_⟩ := test o (by decide : 2≤2)
    (zero (p+2+1) (true::l)) [true,false,false]
  have rightOK := (test o (by decide : 2≤2)
    (zero (p+2+1) (true::l)) (true::false::false::r)).2
  rw [mark.zero.mpr (by decide)] at rightOK
  exact ((h.plus move).plus rightOK).plus (ten o (p+2) (by decide : 2≤2) l r)

end TM17.Bridge
#print axioms TM17.Bridge.ten
#print axioms TM17.Bridge.transfer
#print axioms TM17.Bridge.nextComposite
#print axioms TM17.Bridge.plusTwo
