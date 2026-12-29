import Tape68
/-! First 204 moves of dukedomlyx's accepted 17-state machine, plus
the input bit at time 204. Adapted from the R93 trace approach.
The lower two bits of each digit are the output bit and direction. -/
set_option autoImplicit false
namespace TM17.Bound16

def word : ℕ := 7162619619202021520679533204244895278136214661118207271680861163463873320949134667957047853837241131513704354798330569757705050112962806755166783216997295725162881853144726193949936473
def digit (i : ℕ) := (word >>> (3*(i-16)))%8
def readBit (i : ℕ) := decide (digit i ≥ 4)
def writeBit (i : ℕ) := digit i % 2 == 1
def direction (i : ℕ) := digit i / 2 % 2 == 1
def anchors (i : ℕ) := (3874076758380156505041225112159247 >>> (8*i))%256

end TM17.Bound16
