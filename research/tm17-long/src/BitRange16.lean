import Defs
namespace TM17.Bits
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ok64 : area 33560576 2048 262144 ds ps = true := by decide +kernel
theorem ok65 : area 34084864 2048 262144 ds ps = true := by decide +kernel
theorem ok66 : area 34609152 2048 262144 ds ps = true := by decide +kernel
theorem ok67 : area 35133440 2048 262144 ds ps = true := by decide +kernel
end TM17.Bits
