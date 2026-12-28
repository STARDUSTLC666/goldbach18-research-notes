import Full64
import DropCheck64
import FastK64
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000
namespace Goldbach18.Cuts64
open Cross49 Masks61 Patch60 Four62 Graph63 Count64

def fastKBlock0 : Log :=
  [((23,64,5,17),.early 5 2 28 7 2 14),
   ((23,64,19,17),.early 5 2 20 7 2 26),
   ((23,64,23,17),.early 5 2 30 7 2 14),
   ((23,64,72,17),.early 11 2 32 13 2 58),
   ((30,64,23,45),.early 2 3 136 2 9 34),
   ((30,64,49,23),.early 2 5 152 2 11 38),
   ((32,64,23,45),.early 2 3 134 2 9 32),
   ((32,64,49,23),.early 2 5 150 2 11 36),
   ((43,64,47,5),.early 2 2 8 2 2 2),
   ((43,64,47,19),.early 2 2 26 2 2 0),
   ((43,64,49,5),.stop 3 5 71 (-12)),
   ((44,64,5,43),.early 2 4 72 2 6 26),
   ((44,64,5,45),.early 3 5 55 7 2 0),
   ((44,64,5,46),.early 2 4 73 2 6 27),
   ((44,64,5,52),.early 2 4 75 2 6 29),
   ((44,64,19,43),.stop 5 2 46 6),
   ((44,64,23,45),.early 2 7 54 2 9 12),
   ((45,64,5,5),.drift 2 2 8 false 19 0),
   ((45,64,5,17),.stop 3 2 27 (-3)),
   ((45,64,5,19),.stop 3 2 26 4),
   ((45,64,5,43),.drift 2 2 6 false 21 0),
   ((45,64,5,45),.drift 2 2 7 false 20 0),
   ((45,64,5,46),.drift 2 2 7 false 20 0),
   ((45,64,5,52),.drift 2 2 5 false 22 0),
   ((45,64,22,5),.stop 3 5 49 7),
   ((45,64,30,5),.stop 5 2 32 (-9)),
   ((45,64,44,5),.early 3 7 31 2 7 8),
   ((45,64,47,5),.drift 2 2 8 false 21 0),
   ((45,64,47,17),.stop 2 2 15 (-3)),
   ((45,64,47,19),.stop 2 2 14 3),
   ((45,64,50,5),.early 3 7 31 2 7 8),
   ((46,64,5,5),.drift 2 2 8 false 19 0),
   ((46,64,5,17),.stop 3 2 27 (-3)),
   ((46,64,5,19),.stop 2 2 31 6),
   ((46,64,5,43),.drift 2 2 6 false 21 0),
   ((46,64,5,45),.drift 2 2 7 false 20 0),
   ((46,64,5,46),.drift 2 2 7 false 20 0),
   ((46,64,5,52),.drift 2 2 5 false 22 0),
   ((46,64,44,5),.early 3 7 31 2 7 8),
   ((46,64,47,5),.drift 2 2 8 false 21 0),
   ((46,64,47,17),.stop 2 2 15 (-3)),
   ((46,64,47,19),.early 4 2 9 3 2 21),
   ((46,64,49,5),.stop 2 2 38 7),
   ((46,64,49,23),.early 2 7 52 2 9 10),
   ((46,64,50,5),.early 3 7 31 2 7 8),
   ((46,64,69,5),.stop 3 5 78 (-12)),
   ((47,64,7,17),.stop 2 3 28 (-5)),
   ((47,64,22,17),.early 5 6 36 6 7 0),
   ((47,64,71,17),.stop 5 2 22 (-7)),
   ((47,64,72,17),.stop 5 2 22 (-7)),
   ((49,64,5,43),.early 4 2 10 3 2 25),
   ((49,64,5,45),.drift 2 2 6 false 18 0),
   ((49,64,5,46),.drift 2 2 6 false 18 0),
   ((49,64,5,52),.drift 2 2 4 false 22 0),
   ((49,64,17,43),.stop 2 2 15 (-3)),
   ((49,64,19,43),.stop 2 2 14 3),
   ((50,64,5,43),.early 2 3 52 5 8 0),
   ((50,64,5,45),.drift 2 2 6 false 18 0),
   ((50,64,17,43),.stop 2 2 15 (-3)),
   ((50,64,19,43),.early 4 2 9 3 2 21),
   ((50,64,23,45),.early 2 7 52 2 9 10),
   ((52,64,5,19),.stop 3 2 32 9),
   ((52,64,5,43),.drift 2 2 8 false 33 0),
   ((52,64,5,45),.drift 2 2 9 false 20 0),
   ((52,64,8,19),.early 2 5 45 1 7 0),
   ((52,64,47,19),.stop 5 2 44 6),
   ((52,64,58,19),.early 5 2 55 5 3 0)]

theorem fastKBlock0OK : tests .fast fastKBlock0=true := by decide +kernel

def fastKLog := fastKBlock0

theorem fastKOK : tests .fast fastKLog=true :=
  fastKBlock0OK

def fastKList := fastKLog.map Prod.fst

theorem fastKOut : NoHit .fast fastKList := fun h v => validExclusion fastKOK h v

theorem fastKCount : DropCheck .fast .k fastKNet fastKList 67 := by decide +kernel

end Goldbach18.Cuts64
#print axioms Goldbach18.Cuts64.fastKBlock0OK
#print axioms Goldbach18.Cuts64.fastKOK
#print axioms Goldbach18.Cuts64.fastKOut
#print axioms Goldbach18.Cuts64.fastKCount
