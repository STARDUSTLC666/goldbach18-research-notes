import SoloEdit
/-! Kernel evaluations split by starting state. -/
set_option maxHeartbeats 75000000
set_option maxRecDepth 8500
namespace TM17.Solo.Edit
theorem cert0 : check 0=true := by decide +kernel
theorem cert1 : check 1=true := by decide +kernel
theorem cert2 : check 2=true := by decide +kernel
theorem cert3 : check 3=true := by decide +kernel
theorem cert4 : check 4=true := by decide +kernel
theorem cert5 : check 5=true := by decide +kernel
theorem cert6 : check 6=true := by decide +kernel
theorem cert7 : check 7=true := by decide +kernel
theorem cert8 : check 8=true := by decide +kernel
theorem cert9 : check 9=true := by decide +kernel
end TM17.Solo.Edit
