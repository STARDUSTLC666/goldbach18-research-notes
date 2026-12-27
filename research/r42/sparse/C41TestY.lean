import C41Cases
namespace Goldbach18F12.Clean34.Low41
open Ctrl38 Room39 Cell Blank40
set_option maxHeartbeats 2300000

theorem stitchY {o x p : Cell} {f : Chart → Bool}
    (a : row o x f p skip = true)
    (b : (moves .O).all (row o x f p) = true)
    (d : (moves .P).all (row o x f p) = true)
    (e : (moves .X).all (row o x f p) = true)
    (g : (moves .Y).all (row o x f p) = true)
    (h : (moves .Z).all (row o x f p) = true) :
    block o x f [p] = true := by
  simp [block,cells,a,b,d,e,g,h]

theorem checkRY0 : block (hit true false .X) (hit true true .Y) omitRY [skip] = true := by decide +kernel
theorem checkRY1 : block (hit true false .X) (hit true true .Y) omitRY [(hit false false .P)] = true := by decide +kernel
theorem checkRY2 : block (hit true false .X) (hit true true .Y) omitRY [(hit false true .P)] = true := by decide +kernel
theorem checkRY3 : block (hit true false .X) (hit true true .Y) omitRY [(hit true true .P)] = true := by decide +kernel
theorem checkRY4 : block (hit true false .X) (hit true true .Y) omitRY [(hit false false .X)] = true := by decide +kernel
theorem checkRY5 : block (hit true false .X) (hit true true .Y) omitRY [(hit false true .X)] = true := by decide +kernel
theorem checkRY6 : block (hit true false .X) (hit true true .Y) omitRY [(hit true false .X)] = true := by decide +kernel
theorem checkRY7 : block (hit true false .X) (hit true true .Y) omitRY [(hit true true .X)] = true := by decide +kernel
theorem checkRY8 : block (hit true false .X) (hit true true .Y) omitRY [(hit false false .Y)] = true := by decide +kernel
theorem checkRY9 : block (hit true false .X) (hit true true .Y) omitRY [(hit true false .Y)] = true := by decide +kernel
theorem checkRY10A : row (hit true false .X) (hit true true .Y) omitRY (hit false false .Z) skip = true := by decide +kernel
theorem checkRY10O : (moves .O).all (row (hit true false .X) (hit true true .Y) omitRY (hit false false .Z)) = true := by decide +kernel
theorem checkRY10P : (moves .P).all (row (hit true false .X) (hit true true .Y) omitRY (hit false false .Z)) = true := by decide +kernel
theorem checkRY10X : (moves .X).all (row (hit true false .X) (hit true true .Y) omitRY (hit false false .Z)) = true := by decide +kernel
theorem checkRY10Y : (moves .Y).all (row (hit true false .X) (hit true true .Y) omitRY (hit false false .Z)) = true := by decide +kernel
theorem checkRY10Z : (moves .Z).all (row (hit true false .X) (hit true true .Y) omitRY (hit false false .Z)) = true := by decide +kernel
theorem checkRY10 : block (hit true false .X) (hit true true .Y) omitRY [(hit false false .Z)] = true :=
  stitchY (o:=(hit true false .X)) (x:=(hit true true .Y)) (p:=(hit false false .Z)) (f:=omitRY)
    checkRY10A checkRY10O checkRY10P checkRY10X checkRY10Y checkRY10Z
theorem checkRY11A : row (hit true false .X) (hit true true .Y) omitRY (hit true false .Z) skip = true := by decide +kernel
theorem checkRY11O : (moves .O).all (row (hit true false .X) (hit true true .Y) omitRY (hit true false .Z)) = true := by decide +kernel
theorem checkRY11P : (moves .P).all (row (hit true false .X) (hit true true .Y) omitRY (hit true false .Z)) = true := by decide +kernel
theorem checkRY11X : (moves .X).all (row (hit true false .X) (hit true true .Y) omitRY (hit true false .Z)) = true := by decide +kernel
theorem checkRY11Y : (moves .Y).all (row (hit true false .X) (hit true true .Y) omitRY (hit true false .Z)) = true := by decide +kernel
theorem checkRY11Z : (moves .Z).all (row (hit true false .X) (hit true true .Y) omitRY (hit true false .Z)) = true := by decide +kernel
theorem checkRY11 : block (hit true false .X) (hit true true .Y) omitRY [(hit true false .Z)] = true :=
  stitchY (o:=(hit true false .X)) (x:=(hit true true .Y)) (p:=(hit true false .Z)) (f:=omitRY)
    checkRY11A checkRY11O checkRY11P checkRY11X checkRY11Y checkRY11Z
theorem checkRY : block (hit true false .X) (hit true true .Y) omitRY pList = true :=
  assemble (o:=(hit true false .X)) (x:=(hit true true .Y)) (f:=omitRY)
    checkRY0 checkRY1 checkRY2 checkRY3 checkRY4 checkRY5 checkRY6 checkRY7 checkRY8 checkRY9 checkRY10 checkRY11
theorem checkLY0 : block (hit true true .X) (hit true false .Y) omitLY [skip] = true := by decide +kernel
theorem checkLY1 : block (hit true true .X) (hit true false .Y) omitLY [(hit false false .P)] = true := by decide +kernel
theorem checkLY2 : block (hit true true .X) (hit true false .Y) omitLY [(hit false true .P)] = true := by decide +kernel
theorem checkLY3 : block (hit true true .X) (hit true false .Y) omitLY [(hit true true .P)] = true := by decide +kernel
theorem checkLY4 : block (hit true true .X) (hit true false .Y) omitLY [(hit false false .X)] = true := by decide +kernel
theorem checkLY5 : block (hit true true .X) (hit true false .Y) omitLY [(hit false true .X)] = true := by decide +kernel
theorem checkLY6 : block (hit true true .X) (hit true false .Y) omitLY [(hit true false .X)] = true := by decide +kernel
theorem checkLY7 : block (hit true true .X) (hit true false .Y) omitLY [(hit true true .X)] = true := by decide +kernel
theorem checkLY8 : block (hit true true .X) (hit true false .Y) omitLY [(hit false false .Y)] = true := by decide +kernel
theorem checkLY9 : block (hit true true .X) (hit true false .Y) omitLY [(hit true false .Y)] = true := by decide +kernel
theorem checkLY10A : row (hit true true .X) (hit true false .Y) omitLY (hit false false .Z) skip = true := by decide +kernel
theorem checkLY10O : (moves .O).all (row (hit true true .X) (hit true false .Y) omitLY (hit false false .Z)) = true := by decide +kernel
theorem checkLY10P : (moves .P).all (row (hit true true .X) (hit true false .Y) omitLY (hit false false .Z)) = true := by decide +kernel
theorem checkLY10X : (moves .X).all (row (hit true true .X) (hit true false .Y) omitLY (hit false false .Z)) = true := by decide +kernel
theorem checkLY10Y : (moves .Y).all (row (hit true true .X) (hit true false .Y) omitLY (hit false false .Z)) = true := by decide +kernel
theorem checkLY10Z : (moves .Z).all (row (hit true true .X) (hit true false .Y) omitLY (hit false false .Z)) = true := by decide +kernel
theorem checkLY10 : block (hit true true .X) (hit true false .Y) omitLY [(hit false false .Z)] = true :=
  stitchY (o:=(hit true true .X)) (x:=(hit true false .Y)) (p:=(hit false false .Z)) (f:=omitLY)
    checkLY10A checkLY10O checkLY10P checkLY10X checkLY10Y checkLY10Z
theorem checkLY11A : row (hit true true .X) (hit true false .Y) omitLY (hit true false .Z) skip = true := by decide +kernel
theorem checkLY11O : (moves .O).all (row (hit true true .X) (hit true false .Y) omitLY (hit true false .Z)) = true := by decide +kernel
theorem checkLY11P : (moves .P).all (row (hit true true .X) (hit true false .Y) omitLY (hit true false .Z)) = true := by decide +kernel
theorem checkLY11X : (moves .X).all (row (hit true true .X) (hit true false .Y) omitLY (hit true false .Z)) = true := by decide +kernel
theorem checkLY11Y : (moves .Y).all (row (hit true true .X) (hit true false .Y) omitLY (hit true false .Z)) = true := by decide +kernel
theorem checkLY11Z : (moves .Z).all (row (hit true true .X) (hit true false .Y) omitLY (hit true false .Z)) = true := by decide +kernel
theorem checkLY11 : block (hit true true .X) (hit true false .Y) omitLY [(hit true false .Z)] = true :=
  stitchY (o:=(hit true true .X)) (x:=(hit true false .Y)) (p:=(hit true false .Z)) (f:=omitLY)
    checkLY11A checkLY11O checkLY11P checkLY11X checkLY11Y checkLY11Z
theorem checkLY : block (hit true true .X) (hit true false .Y) omitLY pList = true :=
  assemble (o:=(hit true true .X)) (x:=(hit true false .Y)) (f:=omitLY)
    checkLY0 checkLY1 checkLY2 checkLY3 checkLY4 checkLY5 checkLY6 checkLY7 checkLY8 checkLY9 checkLY10 checkLY11

end Goldbach18F12.Clean34.Low41
#print axioms Goldbach18F12.Clean34.Low41.checkRY
#print axioms Goldbach18F12.Clean34.Low41.checkLY
