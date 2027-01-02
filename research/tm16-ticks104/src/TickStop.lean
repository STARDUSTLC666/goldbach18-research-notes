import TickCell
/-! The hardware counter has room for k pairs. If at most k are
found, the row is exhausted and the final tape carries the answer. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace TM17.Three.Count.Cells
variable {p q n m u k : ℕ}

def fee (u h : ℕ) := 16*h+44*u*h+22*h*(h-1)

theorem feeSucc (u h : ℕ) : fee u (h+1) = 16+44*u+fee (u+1) h := by
  cases h with
  | zero => simp [fee]
  | succ h => unfold fee;rw [Nat.add_sub_cancel,Nat.add_sub_cancel];ring

def charge (m q u : ℕ) := baseTime m q + fee u (good m q).length

theorem exhaustedAt (m : ℕ) (hq : 2≤q) (le : (good m q).length ≤ k)
    (u : ℕ) (l r : Bits) :
    Go table (charge m q u) (point (m+1) q l (used u (supply k r)))
      (point 1 (m+1+q-1) l
        (used (u+(good m q).length) (supply (k-(good m q).length) r))) := by
  induction m generalizing q k u with
  | zero =>
    rw [show 0+1+q-1=q by omega]
    exact Go.refl _ _
  | succ m ih =>
    unfold charge
    rw [good,baseTime,show m+1+1+q-1=m+1+(q+1)-1 by omega]
    rw [good] at le
    by_cases both : (m+2).Prime ∧ q.Prime
    · rw [ite_eq_left both,List.length_cons] at le ⊢
      obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩
      have a := ih (q:=q+1) (k:=j) (by omega) (by omega) (u+1)
      have path := (advanceCount both.1 both.2 u l (supply j r)).plus a
      rw [show u+((good m (q+1)).length+1)=u+1+(good m (q+1)).length by omega,
        show j+1-((good m (q+1)).length+1)=j-(good m (q+1)).length by omega]
      apply path.time
      rw [feeSucc]
      unfold charge
      simp only [localTime,both.1,both.2,↓reduceIte]
      omega
    · rw [ite_eq_right both] at le ⊢
      have a := ih (q:=q+1) (by omega) le u
      exact ((miss (by omega : 2≤m+2) hq both l _).plus a).time (by unfold charge;omega)

def word (n k : ℕ) (r : Bits) := frame n (supply k r)
def result (n k : ℕ) (r : Bits) := used (count n) (supply (k-count n) r)
def durationOf (n : ℕ) := overhead n + fee 0 (count n)

theorem exhaustRow (hn : 4≤n) (le : count n ≤ k) (l r : Bits) :
    Go table (durationOf n) (start l (word n k r)) (terminal n l (result n k r)) := by
  have a := exhaustedAt (n-3) (by decide : 2≤2) le 0 l r
  rw [show n-3+1+2-1=n-1 by omega,show n-3+1=n-2 by omega,Nat.zero_add] at a
  have path := ((load hn l _).plus a).plus (stop (by omega : 1≤n) l (result n k r))
  exact path.time (by unfold durationOf overhead count pairs charge;omega)

end TM17.Three.Count.Cells
#print axioms TM17.Three.Count.Cells.feeSucc
#print axioms TM17.Three.Count.Cells.exhaustRow
