import FastTree65
import FastRows65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 Rows65

theorem fastSlice0OK : table fastTree fastSlice0=true := by decide +kernel

theorem fastSlice1OK : table fastTree fastSlice1=true := by decide +kernel

theorem fastSlice2OK : table fastTree fastSlice2=true := by decide +kernel

theorem fastSlice3OK : table fastTree fastSlice3=true := by decide +kernel

theorem fastSlice4OK : table fastTree fastSlice4=true := by decide +kernel

theorem fastSlice5OK : table fastTree fastSlice5=true := by decide +kernel

theorem fastSlice6OK : table fastTree fastSlice6=true := by decide +kernel

theorem fastSlice7OK : table fastTree fastSlice7=true := by decide +kernel

theorem fastSlice8OK : table fastTree fastSlice8=true := by decide +kernel

theorem fastSlice9OK : table fastTree fastSlice9=true := by decide +kernel

theorem fastGuard : Guards .fast fastRows :=
  (chain (chain (chain (chain (chain (chain (chain (chain (chain (cover fastTreeOK fastSlice0OK) (cover fastTreeOK fastSlice1OK)) (cover fastTreeOK fastSlice2OK)) (cover fastTreeOK fastSlice3OK)) (cover fastTreeOK fastSlice4OK)) (cover fastTreeOK fastSlice5OK)) (cover fastTreeOK fastSlice6OK)) (cover fastTreeOK fastSlice7OK)) (cover fastTreeOK fastSlice8OK)) (cover fastTreeOK fastSlice9OK))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.fastSlice0OK
#print axioms Goldbach18.Tree65.fastSlice1OK
#print axioms Goldbach18.Tree65.fastSlice2OK
#print axioms Goldbach18.Tree65.fastSlice3OK
#print axioms Goldbach18.Tree65.fastSlice4OK
#print axioms Goldbach18.Tree65.fastSlice5OK
#print axioms Goldbach18.Tree65.fastSlice6OK
#print axioms Goldbach18.Tree65.fastSlice7OK
#print axioms Goldbach18.Tree65.fastSlice8OK
#print axioms Goldbach18.Tree65.fastSlice9OK
#print axioms Goldbach18.Tree65.fastGuard
