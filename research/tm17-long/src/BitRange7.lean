import Defs
namespace TM17.Bits
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ok28 : area 14686208 2048 262144 ds ps = true := by decide +kernel
theorem ok29 : area 15210496 2048 262144 ds ps = true := by decide +kernel
theorem ok30 : area 15734784 2048 262144 ds ps = true := by decide +kernel
theorem ok31 : area 16259072 2048 262144 ds ps = true := by decide +kernel
end TM17.Bits
