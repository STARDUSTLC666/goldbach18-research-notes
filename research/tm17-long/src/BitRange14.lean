import Defs
namespace TM17.Bits
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ok56 : area 29366272 2048 262144 ds ps = true := by decide +kernel
theorem ok57 : area 29890560 2048 262144 ds ps = true := by decide +kernel
theorem ok58 : area 30414848 2048 262144 ds ps = true := by decide +kernel
theorem ok59 : area 30939136 2048 262144 ds ps = true := by decide +kernel
end TM17.Bits
