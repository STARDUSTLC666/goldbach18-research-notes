import KitRule56
/-! Explicit suites, including the shorter two- and three-sample suites
that use the forced value at 2. -/
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
namespace Goldbach18.Port56.Kit

theorem two : catches {17,437} := direct (by decide +kernel)
theorem three : catches {11,35,46} := direct (by decide +kernel)
theorem four : catches {5,6,13,25} := direct (by decide +kernel)
theorem five : catches {3,5,9,10,13} := direct (by decide +kernel)
theorem six : catches {3,5,7,9,10,11} := direct (by decide +kernel)

theorem pair121 : catches {61,121} := assisted (by decide +kernel)
theorem triple35 : catches {9,29,35} := assisted (by decide +kernel)
theorem triple35' : catches {11,16,35} := assisted (by decide +kernel)

end Goldbach18.Port56.Kit
#print axioms Goldbach18.Port56.Kit.two
#print axioms Goldbach18.Port56.Kit.three
#print axioms Goldbach18.Port56.Kit.four
#print axioms Goldbach18.Port56.Kit.five
#print axioms Goldbach18.Port56.Kit.six
#print axioms Goldbach18.Port56.Kit.pair121
#print axioms Goldbach18.Port56.Kit.triple35
