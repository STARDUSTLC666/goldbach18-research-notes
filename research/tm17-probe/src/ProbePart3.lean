import BoundedProbe
/-! Kernel reduction is split at the second free slot to bound memory use. -/
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 20000
namespace TM17.Probe
theorem close_3_0 :
    closed 3 (put (put core 10 3) 0 0) = true := by decide +kernel

theorem close_3_1 :
    closed 3 (put (put core 10 3) 0 1) = true := by decide +kernel

theorem close_3_2 :
    closed 3 (put (put core 10 3) 0 2) = true := by decide +kernel

theorem close_3_3 :
    closed 3 (put (put core 10 3) 0 3) = true := by decide +kernel

theorem close_3_21 :
    closed 3 (put (put core 10 3) 0 21) = true := by decide +kernel

theorem close_3_32 :
    closed 3 (put (put core 10 3) 0 32) = true := by decide +kernel

theorem close_3_33 :
    closed 3 (put (put core 10 3) 0 33) = true := by decide +kernel

theorem close_3_34 :
    closed 3 (put (put core 10 3) 0 34) = true := by decide +kernel

theorem close_3_35 :
    closed 3 (put (put core 10 3) 0 35) = true := by decide +kernel

end TM17.Probe
