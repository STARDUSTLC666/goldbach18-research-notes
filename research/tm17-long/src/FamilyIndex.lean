import FamilyMap
import Family0
import Family1
import Family2
import Family3
import Family4
import Family5
/-! Six verified representatives. A controller is specified by 12 entries
of the 34-entry table. The trial states remain fixed in each source. -/
set_option autoImplicit false
namespace TM17.Long.Family

inductive Kind where | k0 | k1 | k2 | k3 | k4 | k5

def source : Kind → Controller
  | .k0 => machine0
  | .k1 => machine1
  | .k2 => machine2
  | .k3 => machine3
  | .k4 => machine4
  | .k5 => machine5

def time : Kind → ℕ
  | .k0 => 18628517
  | .k1 => 18628805
  | .k2 => 18635251
  | .k3 => 18635465
  | .k4 => 18641697
  | .k5 => 18641911

theorem byKind (i : Kind) : Reject (fill (source i)) (time i) := by
  cases i
  · exact result0
  · exact result1
  · exact result2
  · exact result3
  · exact result4
  · exact result5

/-- All state relabelings preserving the start and both instructions
of each state. A map that identifies states is also permitted. -/
theorem allImages (i : Kind) {N : Machine 17} {f : Fin 17 → Fin 17}
    (z : f 0=0) (e : Simulates (fill (source i)) N f) : Reject N (time i) :=
  transfer e z (byKind i) (by cases i <;> decide)

end TM17.Long.Family
#print axioms TM17.Long.Family.byKind
#print axioms TM17.Long.Family.allImages
