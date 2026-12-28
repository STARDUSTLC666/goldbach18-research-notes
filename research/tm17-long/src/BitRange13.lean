import Defs
namespace TM17.Bits
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ok52 : area 27269120 2048 262144 ds ps = true := by decide +kernel
theorem ok53 : area 27793408 2048 262144 ds ps = true := by decide +kernel
theorem ok54 : area 28317696 2048 262144 ds ps = true := by decide +kernel
theorem ok55 : area 28841984 2048 262144 ds ps = true := by decide +kernel
end TM17.Bits
