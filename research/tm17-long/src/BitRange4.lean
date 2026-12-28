import Defs
namespace TM17.Bits
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ok16 : area 8394752 2048 262144 ds ps = true := by decide +kernel
theorem ok17 : area 8919040 2048 262144 ds ps = true := by decide +kernel
theorem ok18 : area 9443328 2048 262144 ds ps = true := by decide +kernel
theorem ok19 : area 9967616 2048 262144 ds ps = true := by decide +kernel
end TM17.Bits
