import C41Cases
namespace Goldbach18F12.Clean34.Low41
open Ctrl38 Room39 Cell Blank40
set_option maxHeartbeats 2300000

theorem stitchZR {o x p : Cell} {f : Chart → Bool}
    (a : row o x f p skip = true)
    (b : (moves .O).all (row o x f p) = true)
    (d : (moves .P).all (row o x f p) = true)
    (e : (moves .X).all (row o x f p) = true)
    (g : (moves .Y).all (row o x f p) = true)
    (h : (moves .Z).all (row o x f p) = true) :
    block o x f [p] = true := by
  simp [block,cells,a,b,d,e,g,h]

theorem checkRZ0 : block (hit true false .X) (hit true true .Z) omitRZ [skip] = true := by decide +kernel
theorem checkRZ1 : block (hit true false .X) (hit true true .Z) omitRZ [(hit false false .P)] = true := by decide +kernel
theorem checkRZ2 : block (hit true false .X) (hit true true .Z) omitRZ [(hit false true .P)] = true := by decide +kernel
theorem checkRZ3 : block (hit true false .X) (hit true true .Z) omitRZ [(hit true true .P)] = true := by decide +kernel
theorem checkRZ4 : block (hit true false .X) (hit true true .Z) omitRZ [(hit false false .X)] = true := by decide +kernel
theorem checkRZ5 : block (hit true false .X) (hit true true .Z) omitRZ [(hit false true .X)] = true := by decide +kernel
theorem checkRZ6 : block (hit true false .X) (hit true true .Z) omitRZ [(hit true false .X)] = true := by decide +kernel
theorem checkRZ7 : block (hit true false .X) (hit true true .Z) omitRZ [(hit true true .X)] = true := by decide +kernel
theorem checkRZ8A : row (hit true false .X) (hit true true .Z) omitRZ (hit false false .Y) skip = true := by decide +kernel
theorem checkRZ8O : (moves .O).all (row (hit true false .X) (hit true true .Z) omitRZ (hit false false .Y)) = true := by decide +kernel
theorem checkRZ8P : (moves .P).all (row (hit true false .X) (hit true true .Z) omitRZ (hit false false .Y)) = true := by decide +kernel
theorem checkRZ8X : (moves .X).all (row (hit true false .X) (hit true true .Z) omitRZ (hit false false .Y)) = true := by decide +kernel
theorem checkRZ8Y : (moves .Y).all (row (hit true false .X) (hit true true .Z) omitRZ (hit false false .Y)) = true := by decide +kernel
theorem checkRZ8Z : (moves .Z).all (row (hit true false .X) (hit true true .Z) omitRZ (hit false false .Y)) = true := by decide +kernel
theorem checkRZ8 : block (hit true false .X) (hit true true .Z) omitRZ [(hit false false .Y)] = true :=
  stitchZR (o:=(hit true false .X)) (x:=(hit true true .Z)) (p:=(hit false false .Y)) (f:=omitRZ)
    checkRZ8A checkRZ8O checkRZ8P checkRZ8X checkRZ8Y checkRZ8Z
theorem checkRZ9A : row (hit true false .X) (hit true true .Z) omitRZ (hit true false .Y) skip = true := by decide +kernel
theorem checkRZ9O : (moves .O).all (row (hit true false .X) (hit true true .Z) omitRZ (hit true false .Y)) = true := by decide +kernel
theorem checkRZ9P : (moves .P).all (row (hit true false .X) (hit true true .Z) omitRZ (hit true false .Y)) = true := by decide +kernel
theorem checkRZ9X : (moves .X).all (row (hit true false .X) (hit true true .Z) omitRZ (hit true false .Y)) = true := by decide +kernel
theorem checkRZ9Y : (moves .Y).all (row (hit true false .X) (hit true true .Z) omitRZ (hit true false .Y)) = true := by decide +kernel
theorem checkRZ9Z : (moves .Z).all (row (hit true false .X) (hit true true .Z) omitRZ (hit true false .Y)) = true := by decide +kernel
theorem checkRZ9 : block (hit true false .X) (hit true true .Z) omitRZ [(hit true false .Y)] = true :=
  stitchZR (o:=(hit true false .X)) (x:=(hit true true .Z)) (p:=(hit true false .Y)) (f:=omitRZ)
    checkRZ9A checkRZ9O checkRZ9P checkRZ9X checkRZ9Y checkRZ9Z
theorem checkRZ10 : block (hit true false .X) (hit true true .Z) omitRZ [(hit false false .Z)] = true := by decide +kernel
theorem checkRZ11 : block (hit true false .X) (hit true true .Z) omitRZ [(hit true false .Z)] = true := by decide +kernel
theorem checkRZ : block (hit true false .X) (hit true true .Z) omitRZ pList = true :=
  assemble (o:=(hit true false .X)) (x:=(hit true true .Z)) (f:=omitRZ)
    checkRZ0 checkRZ1 checkRZ2 checkRZ3 checkRZ4 checkRZ5 checkRZ6 checkRZ7 checkRZ8 checkRZ9 checkRZ10 checkRZ11

end Goldbach18F12.Clean34.Low41
#print axioms Goldbach18F12.Clean34.Low41.checkRZ
