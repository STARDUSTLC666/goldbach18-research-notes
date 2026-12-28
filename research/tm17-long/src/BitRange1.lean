import Defs
namespace TM17.Bits
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ok4 : area 2103296 2048 262144 ds ps = true := by decide +kernel
theorem ok5 : area 2627584 2048 262144 ds ps = true := by decide +kernel
theorem ok6 : area 3151872 2048 262144 ds ps = true := by decide +kernel
theorem ok7 : area 3676160 2048 262144 ds ps = true := by decide +kernel
end TM17.Bits
