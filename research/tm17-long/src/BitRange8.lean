import Defs
namespace TM17.Bits
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ok32 : area 16783360 2048 262144 ds ps = true := by decide +kernel
theorem ok33 : area 17307648 2048 262144 ds ps = true := by decide +kernel
theorem ok34 : area 17831936 2048 262144 ds ps = true := by decide +kernel
theorem ok35 : area 18356224 2048 262144 ds ps = true := by decide +kernel
end TM17.Bits
