import C41Cases
namespace Goldbach18F12.Clean34.Low41
open Ctrl38 Room39 Cell Blank40
set_option maxHeartbeats 2300000
theorem checkLA0 : block (hit true false .X) skip omitLA [skip] = true := by decide +kernel
theorem checkLA1 : block (hit true false .X) skip omitLA [(hit false false .P)] = true := by decide +kernel
theorem checkLA2 : block (hit true false .X) skip omitLA [(hit false true .P)] = true := by decide +kernel
theorem checkLA3 : block (hit true false .X) skip omitLA [(hit true true .P)] = true := by decide +kernel
theorem checkLA4 : block (hit true false .X) skip omitLA [(hit false false .X)] = true := by decide +kernel
theorem checkLA5 : block (hit true false .X) skip omitLA [(hit false true .X)] = true := by decide +kernel
theorem checkLA6 : block (hit true false .X) skip omitLA [(hit true false .X)] = true := by decide +kernel
theorem checkLA7 : block (hit true false .X) skip omitLA [(hit true true .X)] = true := by decide +kernel
theorem checkLA8 : block (hit true false .X) skip omitLA [(hit false false .Y)] = true := by decide +kernel
theorem checkLA9 : block (hit true false .X) skip omitLA [(hit true false .Y)] = true := by decide +kernel
theorem checkLA10 : block (hit true false .X) skip omitLA [(hit false false .Z)] = true := by decide +kernel
theorem checkLA11 : block (hit true false .X) skip omitLA [(hit true false .Z)] = true := by decide +kernel
theorem checkLA : block (hit true false .X) skip omitLA pList = true :=
  assemble (o:=(hit true false .X)) (x:=skip) (f:=omitLA)
    checkLA0 checkLA1 checkLA2 checkLA3 checkLA4 checkLA5 checkLA6 checkLA7 checkLA8 checkLA9 checkLA10 checkLA11
theorem checkLK0 : block (hit true true .X) skip omitLK [skip] = true := by decide +kernel
theorem checkLK1 : block (hit true true .X) skip omitLK [(hit false false .P)] = true := by decide +kernel
theorem checkLK2 : block (hit true true .X) skip omitLK [(hit false true .P)] = true := by decide +kernel
theorem checkLK3 : block (hit true true .X) skip omitLK [(hit true true .P)] = true := by decide +kernel
theorem checkLK4 : block (hit true true .X) skip omitLK [(hit false false .X)] = true := by decide +kernel
theorem checkLK5 : block (hit true true .X) skip omitLK [(hit false true .X)] = true := by decide +kernel
theorem checkLK6 : block (hit true true .X) skip omitLK [(hit true false .X)] = true := by decide +kernel
theorem checkLK7 : block (hit true true .X) skip omitLK [(hit true true .X)] = true := by decide +kernel
theorem checkLK8 : block (hit true true .X) skip omitLK [(hit false false .Y)] = true := by decide +kernel
theorem checkLK9 : block (hit true true .X) skip omitLK [(hit true false .Y)] = true := by decide +kernel
theorem checkLK10 : block (hit true true .X) skip omitLK [(hit false false .Z)] = true := by decide +kernel
theorem checkLK11 : block (hit true true .X) skip omitLK [(hit true false .Z)] = true := by decide +kernel
theorem checkLK : block (hit true true .X) skip omitLK pList = true :=
  assemble (o:=(hit true true .X)) (x:=skip) (f:=omitLK)
    checkLK0 checkLK1 checkLK2 checkLK3 checkLK4 checkLK5 checkLK6 checkLK7 checkLK8 checkLK9 checkLK10 checkLK11

end Goldbach18F12.Clean34.Low41
#print axioms Goldbach18F12.Clean34.Low41.checkLA
#print axioms Goldbach18F12.Clean34.Low41.checkLK
