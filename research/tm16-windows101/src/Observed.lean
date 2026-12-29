import Mathlib.Tactic.IntervalCases
/-! The first 381 steps of the new machine. Each octal digit encodes
the read bit followed by the direction and the written bit.
The proof calculus below is adapted from R97. -/
set_option autoImplicit false
namespace FlipBound
abbrev Machine (n : ℕ) := Fin n → Bool → Option (Bool × Bool × Fin n)
abbrev act {n : ℕ} (m : Machine n) := m

def word : ℕ := 7915695972667010537829651547553604568863692024603366955428797091327488406938130539661236419198581408605838394023406126462877285042870574854951528098740708397170942326488121285230786530491870407451359375349709546332361572975658741252704089741237361853449418740095801610754084185472787799462276046418200337209135266335351819586777720855061669329
def digit (i : ℕ) := (word >>> (3*(i-17)))%8
def readBit (i : ℕ) := decide (digit i ≥ 4)
def writeBit (i : ℕ) := digit i % 2 == 1
def direction (i : ℕ) := digit i / 2 % 2 == 1
def anchors (i : ℕ) := (24757264438101683651130517954101530636 >>> (9*i))%512
end FlipBound
