import Defs
namespace TM17.Bits
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ok36 : area 18880512 2048 262144 ds ps = true := by decide +kernel
theorem ok37 : area 19404800 2048 262144 ds ps = true := by decide +kernel
theorem ok38 : area 19929088 2048 262144 ds ps = true := by decide +kernel
theorem ok39 : area 20453376 2048 262144 ds ps = true := by decide +kernel
end TM17.Bits
