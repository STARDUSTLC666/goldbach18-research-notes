import MidTree65
import MidRows65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 Rows65

theorem midSlice0OK : table midTree midSlice0=true := by decide +kernel

theorem midSlice1OK : table midTree midSlice1=true := by decide +kernel

theorem midSlice2OK : table midTree midSlice2=true := by decide +kernel

theorem midSlice3OK : table midTree midSlice3=true := by decide +kernel

theorem midSlice4OK : table midTree midSlice4=true := by decide +kernel

theorem midSlice5OK : table midTree midSlice5=true := by decide +kernel

theorem midSlice6OK : table midTree midSlice6=true := by decide +kernel

theorem midSlice7OK : table midTree midSlice7=true := by decide +kernel

theorem midSlice8OK : table midTree midSlice8=true := by decide +kernel

theorem midSlice9OK : table midTree midSlice9=true := by decide +kernel

theorem midSlice10OK : table midTree midSlice10=true := by decide +kernel

theorem midGuard : Guards .mid midRows :=
  (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (cover midTreeOK midSlice0OK) (cover midTreeOK midSlice1OK)) (cover midTreeOK midSlice2OK)) (cover midTreeOK midSlice3OK)) (cover midTreeOK midSlice4OK)) (cover midTreeOK midSlice5OK)) (cover midTreeOK midSlice6OK)) (cover midTreeOK midSlice7OK)) (cover midTreeOK midSlice8OK)) (cover midTreeOK midSlice9OK)) (cover midTreeOK midSlice10OK))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.midSlice0OK
#print axioms Goldbach18.Tree65.midSlice1OK
#print axioms Goldbach18.Tree65.midSlice2OK
#print axioms Goldbach18.Tree65.midSlice3OK
#print axioms Goldbach18.Tree65.midSlice4OK
#print axioms Goldbach18.Tree65.midSlice5OK
#print axioms Goldbach18.Tree65.midSlice6OK
#print axioms Goldbach18.Tree65.midSlice7OK
#print axioms Goldbach18.Tree65.midSlice8OK
#print axioms Goldbach18.Tree65.midSlice9OK
#print axioms Goldbach18.Tree65.midSlice10OK
#print axioms Goldbach18.Tree65.midGuard
