import GoldbachShiftBound
import Joint76

/-!
# Supply the power saving from the port of openai/math, family 182

Joint76 is generated from the pinned Lean proof sources by verify_shift_openai.py.
-/

namespace ShiftOpenAI

theorem input : ShiftIndependent.Power :=
  OAI.SquareDifference.nat_power_saving

theorem combined : ShiftFinal.Combined :=
  ShiftFinal.conclusion input

theorem repeated : ShiftBound.Result :=
  ShiftBound.conclusion input

end ShiftOpenAI
