import Defs
namespace TM17.Bits
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ok12 : area 6297600 2048 262144 ds ps = true := by decide +kernel
theorem ok13 : area 6821888 2048 262144 ds ps = true := by decide +kernel
theorem ok14 : area 7346176 2048 262144 ds ps = true := by decide +kernel
theorem ok15 : area 7870464 2048 262144 ds ps = true := by decide +kernel
end TM17.Bits
