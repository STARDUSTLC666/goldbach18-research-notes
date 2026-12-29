import HistoryBlank
import OrbitRank
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 32000
namespace TM17.Next.Orbit
open Touch
def edge26 : Tape 17 := R 0 (one 5 [false,false]) (zero 8 (one 14 [false,true,false,false]))
theorem reach26 : Go machine 3617 (point 26 0 [] []) edge26 := by
  unfold Go
  decide +kernel

def root : Fin 3 → Tape 17
  | 0 => window 0
  | 1 => window 1
  | _ => edge26

theorem visible (i : Fin 3) : Visits initial (root i) := by
  match i with
  | 0 => exact windows ⟨_,boot⟩ 0
  | 1 => exact windows ⟨_,boot⟩ 1
  | 2 =>
    have a : Visits initial (singleTape 27 []) :=
      ⟨0,congrArg some (singleCoords (r:=27) (by decide)).symm⟩
    have c : Visits initial (point 26 0 [] []) :=
      a.thenGo (singleFirst (r:=27) (by decide) (by decide) [])
    exact c.thenGo reach26
end TM17.Next.Orbit
#print axioms TM17.Next.Orbit.reach26
#print axioms TM17.Next.Orbit.visible
