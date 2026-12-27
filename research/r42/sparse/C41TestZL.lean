import C41Cases
namespace Goldbach18F12.Clean34.Low41
open Ctrl38 Room39 Cell Blank40
set_option maxHeartbeats 2300000

theorem stitchZL {o x p : Cell} {f : Chart → Bool}
    (a : row o x f p skip = true)
    (b : (moves .O).all (row o x f p) = true)
    (d : (moves .P).all (row o x f p) = true)
    (e : (moves .X).all (row o x f p) = true)
    (g : (moves .Y).all (row o x f p) = true)
    (h : (moves .Z).all (row o x f p) = true) :
    block o x f [p] = true := by
  simp [block,cells,a,b,d,e,g,h]

theorem checkLZ0 : block (hit true true .X) (hit true false .Z) omitLZ [skip] = true := by decide +kernel
theorem checkLZ1 : block (hit true true .X) (hit true false .Z) omitLZ [(hit false false .P)] = true := by decide +kernel
theorem checkLZ2 : block (hit true true .X) (hit true false .Z) omitLZ [(hit false true .P)] = true := by decide +kernel
theorem checkLZ3 : block (hit true true .X) (hit true false .Z) omitLZ [(hit true true .P)] = true := by decide +kernel
theorem checkLZ4 : block (hit true true .X) (hit true false .Z) omitLZ [(hit false false .X)] = true := by decide +kernel
theorem checkLZ5 : block (hit true true .X) (hit true false .Z) omitLZ [(hit false true .X)] = true := by decide +kernel
theorem checkLZ6 : block (hit true true .X) (hit true false .Z) omitLZ [(hit true false .X)] = true := by decide +kernel
theorem checkLZ7 : block (hit true true .X) (hit true false .Z) omitLZ [(hit true true .X)] = true := by decide +kernel
theorem checkLZ8A : row (hit true true .X) (hit true false .Z) omitLZ (hit false false .Y) skip = true := by decide +kernel
theorem checkLZ8O : (moves .O).all (row (hit true true .X) (hit true false .Z) omitLZ (hit false false .Y)) = true := by decide +kernel
theorem checkLZ8P : (moves .P).all (row (hit true true .X) (hit true false .Z) omitLZ (hit false false .Y)) = true := by decide +kernel
theorem checkLZ8X : (moves .X).all (row (hit true true .X) (hit true false .Z) omitLZ (hit false false .Y)) = true := by decide +kernel
theorem checkLZ8Y : (moves .Y).all (row (hit true true .X) (hit true false .Z) omitLZ (hit false false .Y)) = true := by decide +kernel
theorem checkLZ8Z : (moves .Z).all (row (hit true true .X) (hit true false .Z) omitLZ (hit false false .Y)) = true := by decide +kernel
theorem checkLZ8 : block (hit true true .X) (hit true false .Z) omitLZ [(hit false false .Y)] = true :=
  stitchZL (o:=(hit true true .X)) (x:=(hit true false .Z)) (p:=(hit false false .Y)) (f:=omitLZ)
    checkLZ8A checkLZ8O checkLZ8P checkLZ8X checkLZ8Y checkLZ8Z
theorem checkLZ9A : row (hit true true .X) (hit true false .Z) omitLZ (hit true false .Y) skip = true := by decide +kernel
theorem checkLZ9O : (moves .O).all (row (hit true true .X) (hit true false .Z) omitLZ (hit true false .Y)) = true := by decide +kernel
theorem checkLZ9P : (moves .P).all (row (hit true true .X) (hit true false .Z) omitLZ (hit true false .Y)) = true := by decide +kernel
theorem checkLZ9X : (moves .X).all (row (hit true true .X) (hit true false .Z) omitLZ (hit true false .Y)) = true := by decide +kernel
theorem checkLZ9Y : (moves .Y).all (row (hit true true .X) (hit true false .Z) omitLZ (hit true false .Y)) = true := by decide +kernel
theorem checkLZ9Z : (moves .Z).all (row (hit true true .X) (hit true false .Z) omitLZ (hit true false .Y)) = true := by decide +kernel
theorem checkLZ9 : block (hit true true .X) (hit true false .Z) omitLZ [(hit true false .Y)] = true :=
  stitchZL (o:=(hit true true .X)) (x:=(hit true false .Z)) (p:=(hit true false .Y)) (f:=omitLZ)
    checkLZ9A checkLZ9O checkLZ9P checkLZ9X checkLZ9Y checkLZ9Z
theorem checkLZ10 : block (hit true true .X) (hit true false .Z) omitLZ [(hit false false .Z)] = true := by decide +kernel
theorem checkLZ11 : block (hit true true .X) (hit true false .Z) omitLZ [(hit true false .Z)] = true := by decide +kernel
theorem checkLZ : block (hit true true .X) (hit true false .Z) omitLZ pList = true :=
  assemble (o:=(hit true true .X)) (x:=(hit true false .Z)) (f:=omitLZ)
    checkLZ0 checkLZ1 checkLZ2 checkLZ3 checkLZ4 checkLZ5 checkLZ6 checkLZ7 checkLZ8 checkLZ9 checkLZ10 checkLZ11

end Goldbach18F12.Clean34.Low41
#print axioms Goldbach18F12.Clean34.Low41.checkLZ
