import Short
set_option autoImplicit false
namespace Splice100
theorem noSplice (m : Table) (h : Covers m (part false)) : ¬joint m := by
  intro j
  have e := sound h j 6
  rw [gate] at e
  contradiction
end Splice100
#print axioms Splice100.noSplice
