import C41Cases
namespace Goldbach18F12.Clean34.Low41
open Ctrl38 Room39 Cell Blank40
set_option maxHeartbeats 2300000
theorem checkRX0 : block (hit true false .X) (hit true true .X) omitRX [skip] = true := by decide +kernel
theorem checkRX1 : block (hit true false .X) (hit true true .X) omitRX [(hit false false .P)] = true := by decide +kernel
theorem checkRX2 : block (hit true false .X) (hit true true .X) omitRX [(hit false true .P)] = true := by decide +kernel
theorem checkRX3 : block (hit true false .X) (hit true true .X) omitRX [(hit true true .P)] = true := by decide +kernel
theorem checkRX4 : block (hit true false .X) (hit true true .X) omitRX [(hit false false .X)] = true := by decide +kernel
theorem checkRX5 : block (hit true false .X) (hit true true .X) omitRX [(hit false true .X)] = true := by decide +kernel
theorem checkRX6 : block (hit true false .X) (hit true true .X) omitRX [(hit true false .X)] = true := by decide +kernel
theorem checkRX7 : block (hit true false .X) (hit true true .X) omitRX [(hit true true .X)] = true := by decide +kernel
theorem checkRX8 : block (hit true false .X) (hit true true .X) omitRX [(hit false false .Y)] = true := by decide +kernel
theorem checkRX9 : block (hit true false .X) (hit true true .X) omitRX [(hit true false .Y)] = true := by decide +kernel
theorem checkRX10 : block (hit true false .X) (hit true true .X) omitRX [(hit false false .Z)] = true := by decide +kernel
theorem checkRX11 : block (hit true false .X) (hit true true .X) omitRX [(hit true false .Z)] = true := by decide +kernel
theorem checkRX : block (hit true false .X) (hit true true .X) omitRX pList = true :=
  assemble (o:=(hit true false .X)) (x:=(hit true true .X)) (f:=omitRX)
    checkRX0 checkRX1 checkRX2 checkRX3 checkRX4 checkRX5 checkRX6 checkRX7 checkRX8 checkRX9 checkRX10 checkRX11
theorem checkLX0 : block (hit true true .X) (hit true false .X) omitLX [skip] = true := by decide +kernel
theorem checkLX1 : block (hit true true .X) (hit true false .X) omitLX [(hit false false .P)] = true := by decide +kernel
theorem checkLX2 : block (hit true true .X) (hit true false .X) omitLX [(hit false true .P)] = true := by decide +kernel
theorem checkLX3 : block (hit true true .X) (hit true false .X) omitLX [(hit true true .P)] = true := by decide +kernel
theorem checkLX4 : block (hit true true .X) (hit true false .X) omitLX [(hit false false .X)] = true := by decide +kernel
theorem checkLX5 : block (hit true true .X) (hit true false .X) omitLX [(hit false true .X)] = true := by decide +kernel
theorem checkLX6 : block (hit true true .X) (hit true false .X) omitLX [(hit true false .X)] = true := by decide +kernel
theorem checkLX7 : block (hit true true .X) (hit true false .X) omitLX [(hit true true .X)] = true := by decide +kernel
theorem checkLX8 : block (hit true true .X) (hit true false .X) omitLX [(hit false false .Y)] = true := by decide +kernel
theorem checkLX9 : block (hit true true .X) (hit true false .X) omitLX [(hit true false .Y)] = true := by decide +kernel
theorem checkLX10 : block (hit true true .X) (hit true false .X) omitLX [(hit false false .Z)] = true := by decide +kernel
theorem checkLX11 : block (hit true true .X) (hit true false .X) omitLX [(hit true false .Z)] = true := by decide +kernel
theorem checkLX : block (hit true true .X) (hit true false .X) omitLX pList = true :=
  assemble (o:=(hit true true .X)) (x:=(hit true false .X)) (f:=omitLX)
    checkLX0 checkLX1 checkLX2 checkLX3 checkLX4 checkLX5 checkLX6 checkLX7 checkLX8 checkLX9 checkLX10 checkLX11
theorem checkRP0 : block (hit true false .X) (hit true true .P) omitRP [skip] = true := by decide +kernel
theorem checkRP1 : block (hit true false .X) (hit true true .P) omitRP [(hit false false .P)] = true := by decide +kernel
theorem checkRP2 : block (hit true false .X) (hit true true .P) omitRP [(hit false true .P)] = true := by decide +kernel
theorem checkRP3 : block (hit true false .X) (hit true true .P) omitRP [(hit true true .P)] = true := by decide +kernel
theorem checkRP4 : block (hit true false .X) (hit true true .P) omitRP [(hit false false .X)] = true := by decide +kernel
theorem checkRP5 : block (hit true false .X) (hit true true .P) omitRP [(hit false true .X)] = true := by decide +kernel
theorem checkRP6 : block (hit true false .X) (hit true true .P) omitRP [(hit true false .X)] = true := by decide +kernel
theorem checkRP7 : block (hit true false .X) (hit true true .P) omitRP [(hit true true .X)] = true := by decide +kernel
theorem checkRP8 : block (hit true false .X) (hit true true .P) omitRP [(hit false false .Y)] = true := by decide +kernel
theorem checkRP9 : block (hit true false .X) (hit true true .P) omitRP [(hit true false .Y)] = true := by decide +kernel
theorem checkRP10 : block (hit true false .X) (hit true true .P) omitRP [(hit false false .Z)] = true := by decide +kernel
theorem checkRP11 : block (hit true false .X) (hit true true .P) omitRP [(hit true false .Z)] = true := by decide +kernel
theorem checkRP : block (hit true false .X) (hit true true .P) omitRP pList = true :=
  assemble (o:=(hit true false .X)) (x:=(hit true true .P)) (f:=omitRP)
    checkRP0 checkRP1 checkRP2 checkRP3 checkRP4 checkRP5 checkRP6 checkRP7 checkRP8 checkRP9 checkRP10 checkRP11
theorem checkLP0 : block (hit true true .X) (hit true false .P) omitLP [skip] = true := by decide +kernel
theorem checkLP1 : block (hit true true .X) (hit true false .P) omitLP [(hit false false .P)] = true := by decide +kernel
theorem checkLP2 : block (hit true true .X) (hit true false .P) omitLP [(hit false true .P)] = true := by decide +kernel
theorem checkLP3 : block (hit true true .X) (hit true false .P) omitLP [(hit true true .P)] = true := by decide +kernel
theorem checkLP4 : block (hit true true .X) (hit true false .P) omitLP [(hit false false .X)] = true := by decide +kernel
theorem checkLP5 : block (hit true true .X) (hit true false .P) omitLP [(hit false true .X)] = true := by decide +kernel
theorem checkLP6 : block (hit true true .X) (hit true false .P) omitLP [(hit true false .X)] = true := by decide +kernel
theorem checkLP7 : block (hit true true .X) (hit true false .P) omitLP [(hit true true .X)] = true := by decide +kernel
theorem checkLP8 : block (hit true true .X) (hit true false .P) omitLP [(hit false false .Y)] = true := by decide +kernel
theorem checkLP9 : block (hit true true .X) (hit true false .P) omitLP [(hit true false .Y)] = true := by decide +kernel
theorem checkLP10 : block (hit true true .X) (hit true false .P) omitLP [(hit false false .Z)] = true := by decide +kernel
theorem checkLP11 : block (hit true true .X) (hit true false .P) omitLP [(hit true false .Z)] = true := by decide +kernel
theorem checkLP : block (hit true true .X) (hit true false .P) omitLP pList = true :=
  assemble (o:=(hit true true .X)) (x:=(hit true false .P)) (f:=omitLP)
    checkLP0 checkLP1 checkLP2 checkLP3 checkLP4 checkLP5 checkLP6 checkLP7 checkLP8 checkLP9 checkLP10 checkLP11

end Goldbach18F12.Clean34.Low41
#print axioms Goldbach18F12.Clean34.Low41.checkRX
#print axioms Goldbach18F12.Clean34.Low41.checkLX
#print axioms Goldbach18F12.Clean34.Low41.checkRP
#print axioms Goldbach18F12.Clean34.Low41.checkLP
