import ReplayTape
set_option autoImplicit false
set_option maxRecDepth 110000
set_option maxHeartbeats 85000000
namespace Windows

theorem sharp0 : Exact sample0 117 :=
  sharp lower0 (by decide +kernel) (by decide +kernel)
#print axioms sharp0

theorem sharp1 : Exact sample1 392 :=
  sharp lower1 (by decide +kernel) (by decide +kernel)
#print axioms sharp1

theorem sharp2 : Exact sample2 907 :=
  sharp lower2 (by decide +kernel) (by decide +kernel)
#print axioms sharp2

theorem sharp3 : Exact sample3 1983 :=
  sharp lower3 (by decide +kernel) (by decide +kernel)
#print axioms sharp3

theorem sharp4 : Exact sample4 4115 :=
  sharp lower4 (by decide +kernel) (by decide +kernel)
#print axioms sharp4

theorem sharp5 : Exact sample5 7737 :=
  sharp lower5 (by decide +kernel) (by decide +kernel)
#print axioms sharp5
end Windows
