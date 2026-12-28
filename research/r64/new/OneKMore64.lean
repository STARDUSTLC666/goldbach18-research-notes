import Full64
import DropCheck64
import OneK64
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000
namespace Goldbach18.Cuts64
open Cross49 Masks61 Patch60 Four62 Graph63 Count64

def oneKBlock0 : Log :=
  [((22,64,49,43),.stop 2 3 40 5),
   ((25,64,49,43),.stop 7 2 81 7),
   ((30,64,7,17),.stop 5 2 39 1),
   ((30,64,22,17),.stop 3 2 62 (-6)),
   ((30,64,47,17),.early 5 6 60 7 6 0),
   ((30,64,49,43),.early 5 6 54 7 6 0),
   ((32,64,7,17),.stop 5 2 37 1),
   ((32,64,22,17),.stop 3 2 60 (-6)),
   ((32,64,47,17),.early 5 6 56 7 6 0),
   ((32,64,49,43),.early 5 6 52 7 6 0),
   ((34,64,49,43),.early 5 6 78 6 7 0),
   ((36,64,49,43),.early 5 6 76 6 7 0),
   ((38,64,49,43),.early 5 6 44 7 6 0),
   ((40,64,49,43),.early 5 6 46 7 6 0),
   ((43,64,47,5),.early 2 2 8 2 2 2),
   ((43,64,47,19),.early 2 2 26 2 2 0),
   ((43,64,49,43),.drift 2 2 0 false 29 4),
   ((44,64,5,43),.drift 2 2 7 false 7 0),
   ((44,64,5,45),.early 7 4 54 8 5 0),
   ((44,64,19,43),.stop 5 2 46 6),
   ((44,64,49,43),.early 5 6 72 6 7 0),
   ((45,64,44,17),.drift 2 2 0 false 23 3),
   ((45,64,47,5),.drift 2 2 8 false 5 0),
   ((45,64,47,17),.early 1 3 0 2 2 20),
   ((45,64,47,19),.stop 2 2 14 3),
   ((45,64,50,17),.drift 2 2 0 false 21 3),
   ((46,64,7,5),.drift 2 5 30 false 5 0),
   ((46,64,7,17),.stop 2 5 32 1),
   ((46,64,8,5),.early 2 4 4 3 2 28),
   ((46,64,8,19),.early 2 5 43 1 7 0),
   ((46,64,22,5),.early 5 2 19 8 2 0),
   ((46,64,22,17),.early 2 4 49 6 7 0),
   ((46,64,30,17),.stop 2 2 45 1),
   ((46,64,44,17),.early 2 4 12 3 2 26),
   ((46,64,47,5),.drift 2 2 8 false 5 0),
   ((46,64,47,17),.early 5 2 65 5 3 0),
   ((46,64,47,19),.early 4 2 9 3 2 21),
   ((46,64,49,43),.early 5 6 68 6 7 0),
   ((46,64,50,17),.early 2 4 10 3 2 24),
   ((46,64,58,5),.drift 5 2 0 false 33 6),
   ((46,64,58,19),.early 5 2 53 5 3 0),
   ((47,64,5,17),.drift 2 2 4 false 15 0),
   ((47,64,5,43),.early 2 2 8 2 2 2),
   ((47,64,5,45),.early 2 2 39 4 3 0),
   ((47,64,17,17),.stop 5 2 29 (-6)),
   ((47,64,17,43),.stop 5 2 31 (-6)),
   ((47,64,19,17),.stop 2 2 20 (-5)),
   ((47,64,19,43),.early 2 2 26 2 2 0),
   ((47,64,22,17),.early 5 6 36 6 7 0),
   ((47,64,30,17),.drift 2 2 0 false 36 4),
   ((47,64,32,17),.early 2 4 4 2 3 25),
   ((47,64,44,17),.drift 2 2 4 false 13 0),
   ((47,64,49,43),.drift 2 2 0 false 31 4),
   ((47,64,50,17),.drift 2 2 5 false 11 0),
   ((49,64,5,43),.drift 2 2 5 false 7 0),
   ((49,64,5,45),.early 2 2 12 4 2 8),
   ((49,64,17,43),.early 1 3 0 2 2 20),
   ((49,64,19,43),.stop 2 2 14 3),
   ((49,64,49,43),.drift 2 2 0 false 27 3),
   ((50,64,5,43),.drift 2 2 5 false 7 0),
   ((50,64,5,45),.early 3 2 44 4 4 0),
   ((50,64,17,43),.early 5 2 67 5 3 0),
   ((50,64,19,43),.early 4 2 9 3 2 21),
   ((50,64,49,43),.early 5 6 70 6 7 0),
   ((52,64,8,19),.early 2 5 45 1 7 0),
   ((52,64,17,19),.early 4 8 0 5 7 54),
   ((52,64,17,43),.stop 5 2 45 (-7)),
   ((52,64,47,19),.stop 5 2 44 6),
   ((52,64,49,43),.early 5 6 70 6 7 0),
   ((52,64,58,19),.early 5 2 55 5 3 0),
   ((53,64,49,43),.stop 7 2 79 7)]

theorem oneKBlock0OK : tests .one oneKBlock0=true := by decide +kernel

def oneKLog := oneKBlock0

theorem oneKOK : tests .one oneKLog=true :=
  oneKBlock0OK

def oneKList := oneKLog.map Prod.fst

theorem oneKOut : NoHit .one oneKList := fun h v => validExclusion oneKOK h v

theorem oneKCount : DropCheck .one .k oneKNet oneKList 71 := by decide +kernel

end Goldbach18.Cuts64
#print axioms Goldbach18.Cuts64.oneKBlock0OK
#print axioms Goldbach18.Cuts64.oneKOK
#print axioms Goldbach18.Cuts64.oneKOut
#print axioms Goldbach18.Cuts64.oneKCount
