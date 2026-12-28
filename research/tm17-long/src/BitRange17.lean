import Defs
namespace TM17.Bits
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ok68 : area 35657728 2048 262144 ds ps = true := by decide +kernel
theorem ok69 : area 36182016 2048 262144 ds ps = true := by decide +kernel
theorem ok70 : area 36706304 2048 262144 ds ps = true := by decide +kernel
theorem ok71 : area 37230592 2048 262144 ds ps = true := by decide +kernel
end TM17.Bits
