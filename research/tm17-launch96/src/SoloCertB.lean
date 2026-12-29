import SoloEdit
/-! Kernel evaluations split by starting state. -/
set_option maxHeartbeats 75000000
set_option maxRecDepth 8500
namespace TM17.Solo.Edit
theorem cert10 : check 10=true := by decide +kernel
theorem cert11 : check 11=true := by decide +kernel
theorem cert12 : check 12=true := by decide +kernel
theorem cert13 : check 13=true := by decide +kernel
theorem cert14 : check 14=true := by decide +kernel
theorem cert15 : check 15=true := by decide +kernel
theorem cert16 : check 16=true := by decide +kernel
end TM17.Solo.Edit
