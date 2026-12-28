import Defs
namespace TM17.Bits
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ok0 : area 6144 2048 262144 ds ps = true := by decide +kernel
theorem ok1 : area 530432 2048 262144 ds ps = true := by decide +kernel
theorem ok2 : area 1054720 2048 262144 ds ps = true := by decide +kernel
theorem ok3 : area 1579008 2048 262144 ds ps = true := by decide +kernel
end TM17.Bits
