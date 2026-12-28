import PowersWindow58
/-! Explicit certificates checked by the Lean kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 32000
namespace Goldbach18.Powers58

theorem fail15 : ¬window 15 109 := by
  apply refute (by decide) [(17, 77), (11, 35), (7, 91), (13, 49), (5, 45), (5, 49), (5, 75), (7, 33), (4, 37), (5, 50), (7, 18), (9, 23), (11, 18), (4, 109), (6, 41), (7, 63), (8, 29)]
  · decide +kernel
  · decide +kernel

theorem fail16 : ¬window 16 145 := by
  apply refute (by decide) [(17, 77), (11, 35), (7, 91), (13, 49), (11, 77), (5, 125), (7, 33), (5, 95), (5, 145), (11, 25), (4, 109), (5, 49), (7, 42), (7, 63), (10, 31), (4, 43), (4, 59), (4, 67), (5, 21), (9, 37), (11, 51), (12, 19), (18, 19)]
  · decide +kernel
  · decide +kernel

theorem fail18 : ¬window 18 215 := by
  apply refute (by decide) [(17, 77), (7, 175), (13, 49), (11, 143), (11, 51), (13, 55), (5, 215), (7, 85), (5, 185), (23, 35), (5, 21), (5, 115), (5, 125), (5, 145), (7, 133), (11, 35), (11, 39), (5, 22), (5, 57), (5, 77), (7, 52), (7, 77), (11, 46), (13, 21), (5, 70), (5, 82), (7, 112), (10, 23), (16, 23)]
  · decide +kernel
  · decide +kernel

end Goldbach18.Powers58
#print axioms Goldbach18.Powers58.fail15
#print axioms Goldbach18.Powers58.fail16
#print axioms Goldbach18.Powers58.fail18
