import Defs
namespace TM17.Bits
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ok40 : area 20977664 2048 262144 ds ps = true := by decide +kernel
theorem ok41 : area 21501952 2048 262144 ds ps = true := by decide +kernel
theorem ok42 : area 22026240 2048 262144 ds ps = true := by decide +kernel
theorem ok43 : area 22550528 2048 262144 ds ps = true := by decide +kernel
end TM17.Bits
