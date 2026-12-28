import Defs
namespace TM17.Bits
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ok8 : area 4200448 2048 262144 ds ps = true := by decide +kernel
theorem ok9 : area 4724736 2048 262144 ds ps = true := by decide +kernel
theorem ok10 : area 5249024 2048 262144 ds ps = true := by decide +kernel
theorem ok11 : area 5773312 2048 262144 ds ps = true := by decide +kernel
end TM17.Bits
