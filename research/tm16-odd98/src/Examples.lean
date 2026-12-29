import Numbered
/-! Two consecutive observations with seven B states. One occurs during
initialisation and one after the check of 10. Neither is a signal. -/
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 28000000
namespace TM16.Bridge
open ZeroStart S

theorem ten : iter observe blank 1566 = some (row 10) := by
  let v : Zipper S := ⟨M,pad true 5 (pad false 4 []),[true,false,true,true]⟩
  have jump : iter watch (seed D) 1566=some v := rfl
  have zero : view (seed D) = blank := by
    refine Prod.ext rfl (funext fun i => ?_)
    cases i <;> rfl
  rw [←zero,iterObserve,jump]
  apply congrArg some
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | negSucc k => rfl
  | ofNat k => exact (SameBits.extend [true,false,true,true] 1 k).symm

theorem seven (t : ℕ) (h : t=986 ∨ t=2276) :
    ∃ y, trace t = some y ∧ word 6 y ∧ ¬signal y := by
  have check : ∃ x,iter watch (seed D) t=some x ∧ x.state=M ∧
      ∃ r, x.fore=false::false::true::r ∧ ones r=6 := by
    rcases h with rfl|rfl <;> exact ⟨_,rfl,rfl,_,rfl,rfl⟩
  obtain ⟨x,e,a,f⟩ := check
  have zero : view (seed D) = blank := by
    refine Prod.ext rfl (funext fun i => ?_)
    cases i <;> rfl
  have same : iter observe blank t=some (view x) := by
    rw [←zero,iterObserve,e];rfl
  refine ⟨_,((agrees _ _).mp same).1,(wordView _ _).mpr ⟨a,f⟩,?_⟩
  rintro ⟨k,odd,g⟩
  obtain ⟨_,r,p,v⟩ := (wordView _ _).mp g
  obtain ⟨b,u,w⟩ := f
  have eq : r=b := by simpa using p.symm.trans u
  rw [eq,w] at v
  omega
end TM16.Bridge
#print axioms TM16.Bridge.ten
#print axioms TM16.Bridge.seven
