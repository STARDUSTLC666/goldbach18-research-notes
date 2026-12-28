import Defs
namespace TM17.Bits
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ok60 : area 31463424 2048 262144 ds ps = true := by decide +kernel
theorem ok61 : area 31987712 2048 262144 ds ps = true := by decide +kernel
theorem ok62 : area 32512000 2048 262144 ds ps = true := by decide +kernel
theorem ok63 : area 33036288 2048 262144 ds ps = true := by decide +kernel
end TM17.Bits
