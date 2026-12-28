import CascadeBarrier
/-! The first failed attempt after 46 standard row transitions. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000
namespace TM17.Cascade

theorem firstRows : ∀ i, i<46 → Good (6+2*i) := by
  have h : ∀ i:Fin 46, Good (6+2*i.val) := by decide +kernel
  exact fun i b => h ⟨i,b⟩

theorem failed : pick (98-3)=89 ∧ ¬Good 98 ∧ 98=79+19 ∧
    Nat.Prime 79 ∧ Nat.Prime 19 := by decide +kernel

theorem row98 (l : Bits) : ∃ t, 46≤t ∧
    run board (view (input 6 l [])) t=some (view (pair 89 9 l [])) := by
  obtain ⟨t,bt,g⟩ := rows (n:=6) (k:=46) (by decide) (by decide) firstRows l
  obtain ⟨j,h⟩ := arrives (by decide : 6≤98) l []
  unfold attempt at h
  rw [failed.1] at h
  refine ⟨t+j,by omega,?_⟩
  rw [run_add,g,Option.bind_some]
  exact iterate_sound h

def tail98 := zero 4 (true::zero 8 (true::zero 90 [true]))

theorem exit98 : Go board (Split.testTime 89+(9+4)+Split.testTime 9+525)
    (pair 89 9 [] []) (R 4 tail98 []) := by
  have g := right (by decide : Nat.Prime 89) (by decide : 2≤9) [] []
  rw [show Split.mark 9=2 by decide +kernel] at g
  exact g.plus (by unfold Go;decide +kernel)

end TM17.Cascade
#print axioms TM17.Cascade.firstRows
#print axioms TM17.Cascade.failed
#print axioms TM17.Cascade.row98
#print axioms TM17.Cascade.exit98
