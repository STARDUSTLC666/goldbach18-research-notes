import OrbitEnd
/-! Arithmetic times evaluated in the kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 9500
namespace TM17.Orbit

theorem to98 : 153 + time 6 46 = 9791121 := by decide +kernel
theorem to89 : 9791121 + scan 98 = 11110309 := by decide +kernel
theorem to0 : 9791121 + loss 98 = 11517940 := by decide +kernel
theorem to1 : 9791121 + second 98 = 11684744 := by decide +kernel
theorem toF : 9791121 + escapeTime 98 = 12209236 := by decide +kernel

end TM17.Orbit
#print axioms TM17.Orbit.to98
#print axioms TM17.Orbit.toF
