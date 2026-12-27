import LitReflect42
/-! Both long legs run without C0, u0 and w0. The only dependence on the
family choice is the four- or six-step connector. -/
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 2600000
namespace Goldbach18.Mirror41.Shift.Lit
theorem first : journey (program none none) 542 initial = some middle := by
  decide +kernel

theorem last : journey (program none none) 416 after = some finish := by
  decide +kernel

theorem short_V : journey (program (some (false,false,16)) (some (true,false,17)))
    4 middle = some after := by decide +kernel

theorem long_V : journey (program (some (false,false,16)) (some (false,false,16)))
    6 middle = some after := by decide +kernel

theorem short_WV : journey (program (some (false,false,17)) (some (true,false,16)))
    4 middle = some after := by decide +kernel

theorem short_WW : journey (program (some (false,false,17)) (some (true,false,17)))
    4 middle = some after := by decide +kernel
end Goldbach18.Mirror41.Shift.Lit
#print axioms Goldbach18.Mirror41.Shift.Lit.first
#print axioms Goldbach18.Mirror41.Shift.Lit.last
