import StreamResult
/-! Independently of Goldbach, the 16-state total machine never repeats a
    complete head-relative configuration on its blank-tape run. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace QuickStream
open ZeroStart

theorem unseen (t : Nat) (i : Int) (far : i < -(t:Int)) : (trace t).2 i=false := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have a : trace (t+1)=go (trace t) := runAdd start t 1
    rw [a]
    let d := (table (trace t).1 ((trace t).2 0)).2.1
    let j := i + (if d then 1 else -1)
    have h : j < -(t:Int) := by
      unfold j
      split <;> omega
    change (if j=0 then _ else (trace t).2 j)=false
    rw [ite_eq_right (by omega),ih _ h]

theorem farMark (b : Nat) :
    ∃ t, (trace t).2 (Int.negSucc b)=true := by
  obtain ⟨T,R,c⟩ := clock
  refine ⟨T b,?_⟩
  rw [c.cut]
  exact ones (rowN b-5) b _ (by unfold rowN;omega)

theorem reduceTime {a b : Nat} (lt : a < b) (eq : trace a=trace b) (t : Nat) :
    ∃ i, i < b ∧ trace i=trace t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < b
    · exact ⟨t,h,rfl⟩
    obtain ⟨i,l,e⟩ := ih (a+(t-b)) (by omega)
    refine ⟨i,l,e.trans ?_⟩
    have z : trace (a+(t-b))=trace (b+(t-b)) := by
      unfold trace at *
      rw [runAdd,runAdd start b,eq]
    rwa [Nat.add_sub_of_le (by omega : b ≤ t)] at z

theorem noRepeat {a b : Nat} (lt : a < b) : trace a≠trace b := by
  intro eq
  obtain ⟨t,h⟩ := farMark b
  obtain ⟨i,l,e⟩ := reduceTime lt eq t
  rw [←e,unseen i _ (by omega)] at h
  contradiction

theorem injective : Function.Injective trace := by
  intro a b e
  exact le_antisymm (le_of_not_gt (fun h => noRepeat h e.symm))
    (le_of_not_gt (fun h => noRepeat h e))

end QuickStream
#print axioms QuickStream.farMark
#print axioms QuickStream.noRepeat
#print axioms QuickStream.injective
