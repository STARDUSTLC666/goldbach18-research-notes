import Defs
namespace TM17.Bits
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ok20 : area 10491904 2048 262144 ds ps = true := by decide +kernel
theorem ok21 : area 11016192 2048 262144 ds ps = true := by decide +kernel
theorem ok22 : area 11540480 2048 262144 ds ps = true := by decide +kernel
theorem ok23 : area 12064768 2048 262144 ds ps = true := by decide +kernel
end TM17.Bits
