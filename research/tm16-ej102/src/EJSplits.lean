import EJOdd
import EJBarrier
/-! Complete classification for any split p≥3, q≥2 and finite left history. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM102.EJ
open ZeroStart

def initial (p q : ℕ) (l : Bits) := view (point p q l [])

theorem first (p q : ℕ) (l : Bits) (ph : 3 ≤ p) (qh : 2 ≤ q) :
    ZeroStart.Path step (initial p q l)
      (row (rowFrom (p+q) (p+2)) (historyFrom (p+q) (p+2) l)) := by
  have a := liftPath (scanBelow (p+q) (p+2) p q l [] (by omega)
    (by have := (capChoice (p+2) (by omega)).2.2;omega) (by omega) qh rfl)
  have e : view (point p q l (pad false 2 [])) = initial p q l := by
    unfold initial
    rw [←extra (point p q l []) 2]
    unfold point trial block pad
    simp only [List.append_nil,List.nil_append,List.cons_append,List.append_assoc]
  rw [e] at a
  unfold spareFrom at a
  split at a
  · exact a
  · have f : view (point (rowFrom (p+q) (p+2)-2) 2
        (historyFrom (p+q) (p+2) l) [false]) =
        row (rowFrom (p+q) (p+2)) (historyFrom (p+q) (p+2) l) :=
      extra (point _ 2 _ []) 1
    rw [f] at a
    exact a

theorem classification (p q : ℕ) (l : Bits) (ph : 3 ≤ p) (qh : 2 ≤ q) :
    ∃ r, ZeroStart.Path step (initial p q l) (row (if (p+q)%2=0 then 10 else 5) r) := by
  have a := first p q l ph qh
  have b := fromBound (p+q) (p+2) (by omega) (by omega)
  by_cases ev : (p+q)%2=0
  · rw [ite_eq_left ev]
    obtain ⟨r,ok⟩ := absorbed (n:=rowFrom (p+q) (p+2))
      ⟨by omega,by omega⟩ (historyFrom (p+q) (p+2) l)
    exact ⟨r,a.trans ok⟩
  · rw [ite_eq_right ev]
    obtain ⟨r,ok⟩ := oddAbsorbed _ (historyFrom (p+q) (p+2) l) b.1 (by omega)
    exact ⟨r,a.trans ok⟩

theorem everySplit (p q : ℕ) (l : Bits) (ph : 3 ≤ p) (qh : 2 ≤ q) :
    Escapes (initial p q l) := by
  obtain ⟨r,go⟩ := classification p q l ph qh
  let t := (point p q l []).back
  have bound : LeftBound (initial p q l) t.length := by
    intro j hj
    change t.getD j false = false
    simp [List.getD,List.getElem?_eq_none hj]
  split at go
  · exact escape (c:=10) (w:=88) (by omega) (by omega) oneLap bound go
  · exact escape (c:=5) (w:=6) (by omega) (by omega) oddLap bound go

/-- The two diagnostics agree on the next row, but the old data differ. -/
theorem tests (l : Bits) :
    ZeroStart.Path step (initial 89 9 l) (row 10 (block 88 l)) ∧
    ZeroStart.Path step (initial 3 9 l) (row 10 (block 2 l)) := by
  constructor
  · have a := first 89 9 l (by omega) (by omega)
    have e : rowFrom (89+9) (89+2)=10 ∧ pick (89+2)=89 ∧ ¬((89+9)-89).Prime :=
      by decide +kernel
    rw [e.1,historyFrom,e.2.1,ite_eq_right e.2.2] at a
    exact a
  · have a := first 3 9 l (by omega) (by omega)
    have e : rowFrom (3+9) (3+2)=10 ∧ pick (3+2)=3 ∧ ¬((3+9)-3).Prime :=
      by decide +kernel
    rw [e.1,historyFrom,e.2.1,ite_eq_right e.2.2] at a
    exact a

theorem highResets (a d : ℕ) (lo : 3 ≤ d) (odd : d%2=1) (np : ¬d.Prime) :
    ∃ n, a < n ∧ Valid n ∧ rest n=d ∧
      ∀ l, ZeroStart.Path step (row n l) (row (d+1) (block (pick n-1) l)) := by
  obtain ⟨n,lower,h,r,e⟩ := prescribed a d lo odd np
  refine ⟨n,lower,h,r,?_⟩
  intro l
  have t := travel n l (by have := h.1;omega)
  rw [e,history,r,ite_eq_right np] at t
  exact t

end TM102.EJ
#print axioms TM102.EJ.classification
#print axioms TM102.EJ.everySplit
#print axioms TM102.EJ.tests
#print axioms TM102.EJ.highResets
