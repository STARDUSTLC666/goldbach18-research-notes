import BoundedProbe
/-! Kernel reduction is split at the second free slot to bound memory use. -/
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 20000
namespace TM17.Probe
theorem close_35_0 :
    closed 3 (put (put core 10 35) 16 0) = true := by decide +kernel

theorem close_35_1 :
    closed 3 (put (put core 10 35) 16 1) = true := by decide +kernel

theorem close_35_2 :
    closed 3 (put (put core 10 35) 16 2) = true := by decide +kernel

theorem close_35_3 :
    closed 3 (put (put core 10 35) 16 3) = true := by decide +kernel

theorem close_35_21 :
    closed 3 (put (put core 10 35) 16 21) = true := by decide +kernel

theorem close_35_32 :
    closed 3 (put (put core 10 35) 16 32) = true := by decide +kernel

theorem close_35_33 :
    closed 3 (put (put core 10 35) 16 33) = true := by decide +kernel

theorem close_35_34 :
    closed 3 (put (put core 10 35) 16 34) = true := by decide +kernel

theorem close_35_35 :
    closed 3 (put (put core 10 35) 16 35) = true := by decide +kernel

end TM17.Probe
