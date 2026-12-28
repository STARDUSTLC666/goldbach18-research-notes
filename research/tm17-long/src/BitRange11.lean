import Defs
namespace TM17.Bits
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ok44 : area 23074816 2048 262144 ds ps = true := by decide +kernel
theorem ok45 : area 23599104 2048 262144 ds ps = true := by decide +kernel
theorem ok46 : area 24123392 2048 262144 ds ps = true := by decide +kernel
theorem ok47 : area 24647680 2048 262144 ds ps = true := by decide +kernel
end TM17.Bits
