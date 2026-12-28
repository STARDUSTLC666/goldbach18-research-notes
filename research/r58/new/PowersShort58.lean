import PowersWindow58
/-! Explicit certificates checked by the Lean kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 32000
namespace Goldbach18.Powers58

theorem fail11 : ¬window 11 35 := by
  apply refute (by decide) [(11, 35), (5, 35), (7, 21), (9, 19), (5, 25), (7, 25), (5, 26), (13, 15), (5, 16), (5, 33), (7, 22)]
  · decide +kernel
  · decide +kernel

theorem fail13 : ¬window 13 65 := by
  apply refute (by decide) [(13, 49), (19, 49), (11, 35), (7, 49), (5, 65), (5, 27), (5, 33), (5, 40), (7, 27), (10, 17), (4, 17), (5, 45)]
  · decide +kernel
  · decide +kernel

theorem fail14 : ¬window 14 91 := by
  apply refute (by decide) [(13, 49), (19, 49), (7, 91), (11, 35), (5, 65), (5, 27), (5, 75), (9, 29), (4, 17), (5, 45), (9, 23), (4, 37), (5, 50), (6, 17), (10, 17)]
  · decide +kernel
  · decide +kernel

end Goldbach18.Powers58
#print axioms Goldbach18.Powers58.fail11
#print axioms Goldbach18.Powers58.fail13
#print axioms Goldbach18.Powers58.fail14
