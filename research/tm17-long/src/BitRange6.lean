import Defs
namespace TM17.Bits
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ok24 : area 12589056 2048 262144 ds ps = true := by decide +kernel
theorem ok25 : area 13113344 2048 262144 ds ps = true := by decide +kernel
theorem ok26 : area 13637632 2048 262144 ds ps = true := by decide +kernel
theorem ok27 : area 14161920 2048 262144 ds ps = true := by decide +kernel
end TM17.Bits
