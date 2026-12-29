import Scans98
set_option autoImplicit false
namespace TM17.Gate98
theorem checked (d : Fin 32) (a : Fin 64) : check d a = true := by
  rcases d with ⟨d,h⟩
  interval_cases d
  · exact check0 a
  · exact check1 a
  · exact check2 a
  · exact check3 a
  · exact check4 a
  · exact check5 a
  · exact check6 a
  · exact check7 a
  · exact check8 a
  · exact check9 a
  · exact check10 a
  · exact check11 a
  · exact check12 a
  · exact check13 a
  · exact check14 a
  · exact check15 a
  · exact check16 a
  · exact check17 a
  · exact check18 a
  · exact check19 a
  · exact check20 a
  · exact check21 a
  · exact check22 a
  · exact check23 a
  · exact check24 a
  · exact check25 a
  · exact check26 a
  · exact check27 a
  · exact check28 a
  · exact check29 a
  · exact check30 a
  · exact check31 a
end TM17.Gate98
#print axioms TM17.Gate98.checked
