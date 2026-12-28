import Defs
namespace TM17.Bits
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ok48 : area 25171968 2048 262144 ds ps = true := by decide +kernel
theorem ok49 : area 25696256 2048 262144 ds ps = true := by decide +kernel
theorem ok50 : area 26220544 2048 262144 ds ps = true := by decide +kernel
theorem ok51 : area 26744832 2048 262144 ds ps = true := by decide +kernel
end TM17.Bits
