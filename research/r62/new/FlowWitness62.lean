import FlowPrefix62
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
namespace New18.Room.Flow62
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58 Flow59 Flow60
variable {i j k t u a b n m s p q : ℕ} {c d : ℤ}


def route (j : ℕ) : ℤ × ℕ :=
  if j≤8 then (0,0)
  else if j≤10 then (4,130)
  else if j≤14 then (3,57)
  else if j≤54 then (3,3)
  else if j≤56 then (5,15)
  else if j≤58 then (1,77)
  else (7,333)

theorem late : ∀ j ∈ List.range 61, 7≤j →
    let y := route j
    agrees y.1 y.2 0 ∧ agrees y.1 y.2 61 ∧ agrees y.1 y.2 j ∧
    ¬agrees y.1 y.2 5 ∧ ∀ i ∈ List.range 5, agrees y.1 y.2 i := by decide +kernel

theorem mismatch :
    ¬agrees 0 60 0 ∧ ¬agrees (-1) 21 61 ∧ ¬agrees 12 136 1 ∧ ¬agrees 1 9 5 := by
  decide +kernel

end New18.Room.Flow62
#print axioms New18.Room.Flow62.late
#print axioms New18.Room.Flow62.mismatch
