import Cuts64
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000
namespace Goldbach18.Cuts64
open Cross49 Masks61 Patch60 Four62 Graph63 Count64

def fastBaseGKCases : Tests :=
  [((2,41),.drift 3 2 9 false 1 0),
   ((4,41),.drift 3 2 9 false 1 0),
   ((4,43),.drift 2 2 8 true 1 0),
   ((6,25),.drift 3 2 13 false 7 0),
   ((6,41),.drift 3 2 9 false 1 0),
   ((8,30),.drift 2 7 41 false 2 0),
   ((8,41),.drift 3 2 9 false 1 0),
   ((8,72),.early 4 5 0 2 7 56),
   ((10,25),.drift 3 2 13 false 9 0),
   ((10,29),.drift 3 2 0 false 13 4),
   ((10,37),.drift 3 2 0 false 11 4),
   ((10,41),.drift 3 2 9 false 1 0),
   ((12,25),.drift 3 2 13 false 11 0),
   ((12,29),.drift 3 2 0 false 13 4),
   ((12,37),.drift 3 2 0 false 11 4),
   ((12,41),.drift 3 2 9 false 1 0),
   ((13,17),.drift 2 4 25 false 3 0),
   ((13,18),.drift 2 4 25 false 3 0),
   ((13,25),.drift 3 2 13 false 7 0),
   ((13,28),.early 3 6 60 2 7 60),
   ((13,29),.drift 3 2 0 false 13 4),
   ((13,30),.drift 2 4 25 false 2 0),
   ((13,37),.drift 3 2 0 false 11 4),
   ((13,41),.drift 3 2 9 false 1 0),
   ((13,65),.drift 2 4 25 false 4 0),
   ((17,2),.drift 2 2 0 false 9 3),
   ((17,18),.drift 2 2 0 false 9 3),
   ((17,24),.drift 2 2 0 false 9 3),
   ((17,25),.drift 2 2 0 false 9 3),
   ((17,27),.drift 2 2 0 false 9 3),
   ((17,28),.drift 2 2 0 false 9 3),
   ((17,29),.drift 3 2 0 false 13 4),
   ((17,30),.drift 2 2 0 false 9 3),
   ((17,32),.drift 2 2 0 false 9 3),
   ((17,37),.drift 3 2 0 false 11 4),
   ((17,41),.drift 3 2 9 false 1 0),
   ((17,43),.drift 2 2 0 false 9 3),
   ((17,44),.drift 2 2 0 false 9 3),
   ((17,45),.drift 2 2 0 false 9 3),
   ((17,46),.drift 2 2 0 false 9 3),
   ((17,47),.drift 2 2 0 false 9 3),
   ((17,49),.drift 2 2 0 false 9 3),
   ((17,50),.drift 2 2 0 false 9 3),
   ((17,52),.drift 2 2 0 false 9 3),
   ((17,64),.drift 2 2 0 false 9 3),
   ((17,65),.drift 2 2 0 false 9 3),
   ((17,67),.drift 2 2 0 false 9 3),
   ((17,71),.drift 2 2 0 false 9 3),
   ((17,72),.drift 2 2 0 false 9 3),
   ((22,25),.drift 3 2 13 false 6 0),
   ((22,29),.drift 3 2 0 false 13 4),
   ((22,30),.drift 2 2 25 false 2 0),
   ((22,41),.drift 3 2 9 false 1 0),
   ((23,25),.drift 3 2 13 false 6 0),
   ((23,29),.drift 3 2 0 false 13 4),
   ((23,37),.drift 3 2 0 false 11 4),
   ((23,41),.drift 3 2 9 false 1 0),
   ((25,5),.drift 2 2 15 false 6 0),
   ((25,29),.drift 3 2 0 false 13 4),
   ((25,30),.drift 2 2 13 false 2 0),
   ((25,37),.drift 3 2 0 false 11 4),
   ((25,41),.drift 3 2 9 false 1 0),
   ((26,25),.drift 3 2 15 false 1 0),
   ((26,30),.drift 2 4 37 false 2 0),
   ((26,41),.drift 3 2 9 false 1 0),
   ((27,28),.drift 2 3 20 true 1 0),
   ((27,29),.drift 3 2 0 false 13 4),
   ((27,30),.drift 2 6 23 false 2 0),
   ((27,44),.drift 2 3 19 true 1 0),
   ((27,64),.drift 3 2 10 true 1 0),
   ((28,41),.drift 3 2 9 false 1 0),
   ((30,17),.drift 2 7 27 false 3 0),
   ((30,25),.drift 3 2 13 false 3 0),
   ((30,28),.early 3 6 58 2 7 54),
   ((30,41),.drift 3 2 9 false 1 0),
   ((31,27),.drift 3 2 20 true 3 1),
   ((31,41),.drift 3 2 9 false 1 0),
   ((32,17),.drift 2 7 25 false 3 0),
   ((32,28),.early 3 6 56 2 7 52),
   ((32,41),.drift 3 2 9 false 1 0),
   ((33,5),.drift 2 2 9 false 6 0),
   ((33,17),.drift 2 2 9 false 3 0),
   ((33,18),.drift 2 2 9 false 3 0),
   ((33,27),.drift 3 2 0 false 13 4),
   ((33,29),.drift 3 2 0 false 13 4),
   ((33,30),.drift 2 2 9 false 2 0),
   ((33,41),.drift 3 2 9 false 1 0),
   ((33,65),.drift 2 2 9 false 4 0),
   ((34,17),.drift 2 4 21 false 3 0),
   ((34,18),.drift 2 4 21 false 3 0),
   ((34,28),.early 3 6 56 2 7 56),
   ((34,29),.drift 3 2 0 false 13 4),
   ((34,30),.drift 2 4 21 false 2 0),
   ((34,37),.drift 3 2 0 false 11 4),
   ((34,41),.drift 3 2 9 false 1 0),
   ((34,65),.drift 2 4 21 false 4 0),
   ((35,41),.drift 3 2 9 false 1 0),
   ((36,17),.drift 2 4 19 false 3 0),
   ((36,18),.drift 2 4 19 false 3 0),
   ((36,28),.early 3 6 54 2 7 54),
   ((36,29),.drift 3 2 0 false 13 4),
   ((36,30),.drift 2 4 19 false 2 0),
   ((36,37),.drift 3 2 0 false 11 4),
   ((36,41),.drift 3 2 9 false 1 0),
   ((36,65),.drift 2 4 19 false 4 0),
   ((38,24),.early 3 4 7 2 5 39),
   ((38,41),.drift 3 2 9 false 1 0),
   ((39,29),.drift 3 2 0 false 13 4),
   ((39,37),.drift 3 2 0 false 11 4),
   ((39,41),.drift 3 2 9 false 1 0),
   ((40,24),.early 3 4 7 2 5 41),
   ((40,41),.drift 3 2 9 false 1 0),
   ((41,5),.drift 2 2 7 false 6 0),
   ((41,17),.drift 2 2 7 false 3 0),
   ((41,18),.drift 2 2 7 false 3 0),
   ((41,25),.drift 2 2 7 false 2 0),
   ((41,29),.drift 3 2 0 false 13 4),
   ((41,30),.drift 2 2 7 false 2 0),
   ((41,41),.drift 3 2 9 false 1 0),
   ((41,65),.drift 2 2 7 false 4 0),
   ((42,5),.drift 2 2 7 false 6 0),
   ((42,17),.drift 2 2 7 false 3 0),
   ((42,18),.drift 2 2 7 false 3 0),
   ((42,25),.drift 2 2 7 false 2 0),
   ((42,29),.drift 3 2 0 false 13 4),
   ((42,30),.drift 2 2 7 false 2 0),
   ((42,37),.drift 3 2 0 false 11 4),
   ((42,41),.drift 3 2 9 false 1 0),
   ((42,65),.drift 2 2 7 false 4 0),
   ((43,29),.drift 3 2 0 false 13 4),
   ((43,37),.drift 3 2 0 false 11 4),
   ((43,41),.drift 3 2 9 false 1 0),
   ((44,5),.drift 3 2 17 false 6 0),
   ((44,17),.drift 3 2 0 false 22 4),
   ((44,25),.drift 3 2 11 false 5 0),
   ((44,29),.drift 3 2 0 false 13 4),
   ((44,37),.drift 3 2 0 false 11 4),
   ((44,41),.drift 3 2 9 false 1 0),
   ((45,29),.drift 3 2 0 false 13 4),
   ((45,37),.drift 3 2 0 false 11 4),
   ((45,41),.drift 3 2 9 false 1 0),
   ((46,29),.drift 3 2 0 false 13 4),
   ((46,37),.drift 3 2 0 false 11 4),
   ((46,41),.drift 3 2 9 false 1 0),
   ((46,67),.early 3 4 24 2 5 4),
   ((47,29),.drift 3 2 0 false 13 4),
   ((47,37),.drift 3 2 0 false 11 4),
   ((47,41),.drift 3 2 9 false 1 0),
   ((48,5),.drift 2 2 9 false 6 0),
   ((48,17),.drift 2 2 9 false 3 0),
   ((48,18),.drift 2 2 9 false 3 0),
   ((48,29),.drift 3 2 0 false 13 4),
   ((48,30),.drift 2 2 9 false 2 0),
   ((48,37),.drift 3 2 0 false 11 4),
   ((48,41),.drift 3 2 9 false 1 0),
   ((48,65),.drift 2 2 9 false 4 0),
   ((49,29),.drift 3 2 0 false 13 4),
   ((49,37),.drift 3 2 0 false 11 4),
   ((49,41),.drift 3 2 9 false 1 0),
   ((50,29),.drift 3 2 0 false 13 4),
   ((50,37),.drift 3 2 0 false 11 4),
   ((50,41),.drift 3 2 9 false 1 0),
   ((51,41),.drift 3 2 9 false 1 0),
   ((52,29),.drift 3 2 0 false 13 4),
   ((52,37),.drift 3 2 0 false 11 4),
   ((52,41),.drift 3 2 9 false 1 0),
   ((52,67),.early 3 4 22 2 5 4),
   ((53,29),.drift 3 2 0 false 13 4),
   ((53,37),.drift 3 2 0 false 11 4),
   ((53,41),.drift 3 2 9 false 1 0),
   ((53,43),.drift 2 3 11 true 1 0),
   ((53,44),.drift 2 3 11 true 1 0),
   ((58,25),.drift 3 2 13 false 7 0),
   ((58,30),.drift 2 7 43 false 2 0),
   ((58,41),.drift 3 2 9 false 1 0),
   ((58,72),.early 4 5 0 2 7 58),
   ((59,29),.drift 3 2 0 false 13 4),
   ((59,37),.drift 3 2 0 false 11 4),
   ((59,41),.drift 3 2 9 false 1 0),
   ((59,43),.drift 2 3 9 true 1 0),
   ((59,44),.drift 2 3 9 true 1 0),
   ((60,41),.drift 3 2 9 false 1 0),
   ((60,43),.drift 2 3 9 true 1 0),
   ((60,44),.drift 2 3 9 true 1 0),
   ((62,29),.drift 3 2 0 false 13 4),
   ((62,37),.drift 3 2 0 false 11 4),
   ((62,41),.drift 3 2 9 false 1 0),
   ((64,29),.drift 3 2 0 false 13 4),
   ((64,37),.drift 3 2 0 false 11 4),
   ((64,41),.drift 3 2 9 false 1 0),
   ((66,17),.drift 3 2 0 false 24 4),
   ((66,25),.drift 3 2 13 false 5 0),
   ((66,29),.drift 3 2 0 false 13 4),
   ((66,37),.drift 3 2 0 false 11 4),
   ((66,41),.drift 3 2 9 false 1 0),
   ((68,17),.drift 3 2 0 false 22 4),
   ((68,29),.drift 3 2 0 false 13 4),
   ((68,37),.drift 3 2 0 false 11 4),
   ((68,41),.drift 3 2 9 false 1 0)]

theorem fastBaseGKOK : audit .fast 12 20 none fastBaseGKCases=true := by decide +kernel

def fastBaseGK (a : Digit) : ℕ := (show List ℕ from [0, 0, 2361185185376749223936, 0, 2361189680180283572224, 0, 2361189688976376594432, 0, 2361189706567522451456, 0, 2361189706568562638848, 0, 2361189706568562638848, 7102002915914362650624, 0, 0, 0, 0, 0, 0, 0, 0, 7083556171845216501760, 7286470374249432743940, 0, 7102002845545618472960, 7083556189437134110720, 2361189539441738252288, 2361185185376749223936, 0, 2379631859076345888768, 2361189688976376594432, 2379631859076379443200, 5268859988738048, 7102002915914362650624, 6447541553987584, 7102002915914362650624, 0, 2379636433050086146048, 2361189706568562638848, 2379636433050086146048, 5268859988738048, 7083556171840921534464, 7286470374249432743940, 7286470356657246568448, 7286470374249466298404, 7138896421659789885476, 7138896421659789885476, 7083556171840955088896, 7286470374249197862944, 7286470356657280253984, 6447536235741184, 7138896421659789885476, 2379636424254278336516, 0, 0, 0, 0, 2361189706567488897024, 2361189680180568784900, 7083556163049928785920, 0, 2361189706568562638848, 0, 2361189706568562638848, 0, 2361189706568562638848, 0, 2361189706568562638848, 0, 0, 0, 0])[a.val]?.getD 0

theorem fastBaseGKSpan : covers fastGK fastBaseGK fastMask.g fastMask.k (fastBaseGKCases.map Prod.fst)=true := by decide +kernel

def fastBaseGLCases : Tests :=
  [((2,71),.drift 2 4 19 true 3 0),
   ((8,19),.early 4 3 0 2 5 40),
   ((22,20),.early 4 3 0 2 5 44),
   ((22,29),.early 4 3 11 2 5 27),
   ((22,37),.early 4 3 11 2 5 25),
   ((27,29),.early 5 4 0 2 7 64),
   ((27,65),.early 4 5 0 2 7 62),
   ((27,71),.drift 2 4 19 true 1 0),
   ((28,71),.drift 2 4 19 true 1 0),
   ((30,71),.drift 2 2 25 true 13 3),
   ((32,25),.drift 2 5 20 false 4 0),
   ((32,71),.drift 2 2 25 true 11 5),
   ((45,25),.drift 2 2 7 false 2 0),
   ((45,26),.drift 2 2 7 false 2 0),
   ((46,25),.drift 2 2 7 false 2 0),
   ((46,71),.drift 2 4 19 true 9 3),
   ((53,20),.early 6 3 0 2 7 50),
   ((53,29),.early 5 4 0 2 7 48),
   ((53,37),.early 5 4 0 2 7 46),
   ((58,19),.early 4 3 0 2 5 42),
   ((59,20),.early 6 3 0 2 7 48),
   ((59,29),.early 5 4 0 2 7 46),
   ((59,37),.early 5 4 0 2 7 44),
   ((60,19),.early 6 3 0 2 7 48)]

theorem fastBaseGLOK : audit .fast 12 22 none fastBaseGLCases=true := by decide +kernel

def fastBaseGL (a : Digit) : ℕ := (show List ℕ from [0, 0, 592326817247949488512, 0, 2031006897867325824, 0, 2953510058691395584384, 0, 2031006897867325856, 0, 2953510058829372457344, 0, 2953510058829372457344, 38339027218802802944, 0, 0, 0, 7883402413112702227892, 0, 0, 0, 0, 172663390164132386228, 7883402413112702227892, 0, 7883402413112702227892, 2953510058691395584384, 592326815057549853056, 592326817247949488512, 0, 762381596264331695504, 2953510058691395584384, 762381596264298141072, 7883402413112702227892, 38339027218769248512, 2953510058691395584384, 38339027218769248512, 0, 2031006897867325824, 2953510058829372457344, 2031006897867325824, 7883402413112702227892, 7883402413112702227892, 2031006892498747648, 7883402413112702227892, 628346607098512424992, 629220305528915640736, 7883402413112702227892, 7883402413112702227892, 7883402413112702227892, 7883402413112702227892, 7883402413112702227892, 2990403546963771802016, 2031006897867325856, 0, 0, 0, 0, 2031006897867325856, 2031006897867325856, 2031006889277391264, 0, 2953510058829372457344, 0, 2953510058829372588416, 0, 2031007035844329856, 0, 2031007035844329856, 0, 0, 0, 0])[a.val]?.getD 0

theorem fastBaseGLSpan : covers fastGL fastBaseGL fastMask.g fastMask.l (fastBaseGLCases.map Prod.fst)=true := by decide +kernel

def fastBaseGMCases : Tests :=
  [((6,4),.early 5 4 13 2 7 25),
   ((27,65),.early 4 3 0 2 5 54),
   ((31,4),.early 5 4 13 2 7 25),
   ((49,25),.drift 2 2 7 false 2 0),
   ((50,25),.drift 2 2 7 false 2 0),
   ((59,20),.early 6 7 0 2 11 56),
   ((59,29),.early 5 8 0 2 11 54),
   ((59,37),.early 5 8 0 2 11 52)]

theorem fastBaseGMOK : audit .fast 12 24 none fastBaseGMCases=true := by decide +kernel

def fastBaseGM (a : Digit) : ℕ := (show List ℕ from [0, 0, 295388210819760512, 0, 295388210853314944, 0, 295388210853314944, 0, 295388202263904672, 0, 295388348830187904, 0, 295388348830187904, 37188876483363733760, 0, 0, 0, 37188876496250208688, 0, 0, 0, 0, 295388348830712224, 37188876496250208688, 0, 37188876496250208688, 295388202263380352, 7155636181664128, 295388210819760512, 0, 295102323871580544, 295388210853314944, 295102323871580544, 37188876496250208688, 37188876483330179328, 295388210853314944, 37188876483330179328, 0, 295388210853314944, 295388348830187904, 295388210853314944, 37188876496250208688, 37188876496250208672, 37188876496250208688, 37188876483363733920, 37188876496250208688, 37188876496250208672, 295388205484736768, 37188876496250208672, 36900645969739513888, 37188876483330179488, 37188876496250208688, 37188876496250208672, 295388348830187904, 0, 0, 0, 0, 295388202263904672, 295388210853314944, 295388210853314944, 0, 295388348830187904, 0, 295388348830187904, 0, 295388348830318976, 0, 295388348830318976, 0, 0, 0, 0])[a.val]?.getD 0

theorem fastBaseGMSpan : covers fastGM fastBaseGM fastMask.g fastMask.m (fastBaseGMCases.map Prod.fst)=true := by decide +kernel

def fastBaseKLCases : Tests :=
  [((5,33),.drift 7 2 19 false 6 0),
   ((5,41),.drift 7 2 17 false 6 0),
   ((5,42),.drift 7 2 17 false 6 0),
   ((5,48),.drift 7 2 19 false 6 0),
   ((17,33),.drift 7 2 19 false 3 0),
   ((17,41),.drift 7 2 17 false 3 0),
   ((17,42),.drift 7 2 17 false 3 0),
   ((17,48),.drift 7 2 19 false 3 0),
   ((18,33),.drift 7 2 19 false 3 0),
   ((18,41),.drift 7 2 17 false 3 0),
   ((18,42),.drift 7 2 17 false 3 0),
   ((18,48),.drift 7 2 19 false 3 0),
   ((24,60),.early 7 4 21 3 8 11),
   ((30,5),.drift 3 2 18 false 2 0),
   ((30,17),.drift 3 2 15 false 2 0),
   ((30,18),.drift 3 2 15 false 2 0),
   ((30,22),.drift 3 2 17 false 2 0),
   ((30,25),.drift 7 2 23 false 2 0),
   ((30,29),.drift 3 2 14 false 2 0),
   ((30,30),.drift 3 2 14 false 2 0),
   ((30,41),.drift 3 2 14 false 2 0),
   ((30,42),.drift 3 2 14 false 2 0),
   ((30,48),.drift 3 2 16 false 2 0),
   ((30,51),.drift 3 2 15 false 2 0),
   ((30,65),.drift 3 2 16 false 2 0),
   ((32,5),.drift 3 2 10 false 9 0),
   ((32,17),.drift 3 2 10 false 6 0),
   ((32,18),.drift 3 2 10 false 6 0),
   ((32,22),.drift 3 2 10 false 8 0),
   ((32,29),.drift 3 2 10 false 5 0),
   ((32,30),.drift 3 2 10 false 5 0),
   ((32,41),.drift 3 2 10 false 4 0),
   ((32,65),.drift 3 2 10 false 7 0),
   ((43,17),.drift 3 2 16 false 6 0),
   ((43,27),.drift 3 3 24 true 1 0),
   ((43,30),.drift 3 2 13 false 5 1),
   ((45,4),.drift 3 2 1 false 9 3),
   ((45,5),.drift 3 2 9 false 7 0),
   ((45,17),.drift 3 2 9 false 4 0),
   ((45,18),.drift 3 2 9 false 4 0),
   ((45,22),.drift 3 2 9 false 6 0),
   ((45,29),.drift 3 2 9 false 3 0),
   ((45,30),.drift 3 2 9 false 3 0),
   ((45,39),.drift 3 2 0 false 13 4),
   ((45,41),.drift 3 2 9 false 2 0),
   ((45,42),.drift 3 2 9 false 2 0),
   ((45,62),.drift 3 2 0 false 11 4),
   ((45,65),.drift 3 2 9 false 5 0),
   ((46,5),.drift 3 2 9 false 7 0),
   ((46,17),.drift 3 2 9 false 4 0),
   ((46,18),.drift 3 2 9 false 4 0),
   ((46,22),.drift 3 2 9 false 6 0),
   ((46,29),.drift 3 2 9 false 3 0),
   ((46,30),.drift 3 2 9 false 3 0),
   ((46,41),.drift 3 2 9 false 2 0),
   ((46,65),.drift 3 2 9 false 5 0),
   ((47,17),.drift 3 2 15 false 4 0),
   ((47,33),.drift 3 2 0 false 13 4),
   ((52,58),.early 9 2 49 9 3 0),
   ((65,33),.drift 7 2 19 false 4 0),
   ((65,41),.drift 7 2 17 false 4 0),
   ((65,42),.drift 7 2 17 false 4 0),
   ((65,48),.drift 7 2 19 false 4 0),
   ((67,5),.drift 3 4 30 false 4 0),
   ((67,17),.drift 3 4 28 false 4 0),
   ((67,22),.drift 3 4 29 false 4 0)]

theorem fastBaseKLOK : audit .fast 20 22 none fastBaseKLCases=true := by decide +kernel

def fastBaseKL (a : Digit) : ℕ := (show List ℕ from [0, 0, 7882816657080356656564, 0, 0, 7883402125032065815988, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7883402125032032261556, 7883402125032032261556, 0, 0, 0, 0, 0, 7711029102579274351008, 7883402413112702227892, 0, 7883402127239679006132, 7882816659287969846708, 7883402413112702227892, 5313817061916862857600, 0, 5313819313716710097280, 0, 0, 0, 0, 7883402125032065815988, 0, 0, 0, 7883402413112702227892, 0, 627191145690000523264, 7881664023656386221492, 758338218639325418752, 5313817061916896412032, 627193683364582260736, 0, 7883402413112702227892, 7883402413112702227892, 0, 7882526177103414515124, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7821709564813918290336, 7883402125032032261556, 0, 2951767985857130135936, 0, 0, 0, 7883402125032065815988, 7882816942953379878324])[a.val]?.getD 0

theorem fastBaseKLSpan : covers fastKL fastBaseKL fastMask.k fastMask.l (fastBaseKLCases.map Prod.fst)=true := by decide +kernel

def fastBaseKMCases : Tests :=
  [((5,30),.drift 5 2 21 false 6 0),
   ((5,32),.drift 5 2 19 false 6 0),
   ((5,33),.drift 5 2 15 false 6 0),
   ((5,41),.drift 5 2 13 false 6 0),
   ((5,42),.drift 5 2 13 false 6 0),
   ((5,48),.drift 5 2 15 false 6 0),
   ((17,30),.drift 5 2 21 false 3 0),
   ((17,32),.drift 5 2 19 false 3 0),
   ((17,33),.drift 5 2 15 false 3 0),
   ((17,41),.drift 5 2 13 false 3 0),
   ((17,42),.drift 5 2 13 false 3 0),
   ((17,48),.drift 5 2 15 false 3 0),
   ((18,30),.drift 5 2 21 false 3 0),
   ((18,32),.drift 5 2 19 false 3 0),
   ((18,33),.drift 5 2 15 false 3 0),
   ((18,41),.drift 5 2 13 false 3 0),
   ((18,42),.drift 5 2 13 false 3 0),
   ((18,48),.drift 5 2 15 false 3 0),
   ((30,8),.drift 5 2 23 false 2 0),
   ((30,25),.drift 5 2 19 false 2 0),
   ((30,30),.drift 5 2 21 false 2 0),
   ((30,32),.drift 5 2 19 false 2 0),
   ((30,33),.drift 5 2 15 false 2 0),
   ((30,41),.drift 5 2 13 false 2 0),
   ((30,42),.drift 5 2 13 false 2 0),
   ((30,48),.drift 5 2 15 false 2 0),
   ((30,51),.drift 5 2 23 false 2 0),
   ((30,58),.drift 5 2 25 false 2 0),
   ((44,5),.drift 3 2 10 false 14 0),
   ((44,17),.drift 3 2 10 false 11 0),
   ((44,65),.drift 3 2 10 false 12 0),
   ((49,4),.drift 3 2 1 false 9 3),
   ((49,5),.drift 3 2 9 false 7 0),
   ((49,17),.drift 3 2 9 false 4 0),
   ((49,18),.drift 3 2 9 false 4 0),
   ((49,22),.drift 3 2 9 false 6 0),
   ((49,29),.drift 3 2 9 false 3 0),
   ((49,30),.drift 3 2 9 false 3 0),
   ((49,41),.drift 3 2 9 false 2 0),
   ((49,42),.drift 3 2 9 false 2 0),
   ((49,65),.drift 3 2 9 false 5 0),
   ((50,5),.drift 3 2 9 false 7 0),
   ((50,17),.drift 3 2 9 false 4 0),
   ((50,18),.drift 3 2 9 false 4 0),
   ((50,22),.drift 3 2 9 false 6 0),
   ((50,29),.drift 3 2 9 false 3 0),
   ((50,30),.drift 3 2 9 false 3 0),
   ((50,41),.drift 3 2 9 false 2 0),
   ((50,65),.drift 3 2 9 false 5 0),
   ((52,17),.drift 3 2 0 false 13 4),
   ((64,18),.early 5 9 0 3 11 56),
   ((64,33),.early 6 8 0 3 11 62),
   ((64,41),.early 6 8 0 3 11 60),
   ((64,65),.early 5 9 0 3 11 58),
   ((65,30),.drift 5 2 21 false 4 0),
   ((65,32),.drift 5 2 19 false 4 0),
   ((65,33),.drift 5 2 15 false 4 0),
   ((65,41),.drift 5 2 13 false 4 0),
   ((65,42),.drift 5 2 13 false 4 0),
   ((65,48),.drift 5 2 15 false 4 0),
   ((67,17),.drift 3 2 24 false 4 0),
   ((67,58),.early 5 4 18 3 6 10)]

theorem fastBaseKMOK : audit .fast 20 24 none fastBaseKMCases=true := by decide +kernel

def fastBaseKM (a : Digit) : ℕ := (show List ℕ from [0, 0, 37186336610427207984, 0, 0, 37188588410245087664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37188588410211533232, 37188588410211533232, 0, 0, 0, 0, 0, 4620156458369056, 37188876496250208688, 0, 37186338809454657968, 37186338818044592432, 37188876496250208688, 36898106234246135856, 0, 37188876496250208560, 0, 0, 0, 0, 37188588410245087664, 0, 0, 0, 37188876496250208688, 0, 37188876496250208688, 4617949415997440, 37188876496250208688, 37188876496250208560, 37186338814823367088, 0, 293129804301992192, 4617948878602496, 0, 7157830368886816, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4617948845703200, 37188588410211533232, 0, 4617948845047824, 0, 0, 0, 37186336610431402416, 37186622488823333168])[a.val]?.getD 0

theorem fastBaseKMSpan : covers fastKM fastBaseKM fastMask.k fastMask.m (fastBaseKMCases.map Prod.fst)=true := by decide +kernel

def fastBaseLMCases : Tests :=
  [((14,4),.early 7 4 28 6 5 14),
   ((14,5),.early 7 4 28 6 5 14),
   ((14,7),.early 7 4 28 6 5 14),
   ((14,8),.early 7 4 28 6 5 14),
   ((14,17),.early 7 4 28 6 5 14),
   ((14,18),.early 7 4 28 6 5 14),
   ((14,19),.early 7 4 28 6 5 14),
   ((14,20),.early 7 4 28 6 5 14),
   ((14,22),.early 7 4 28 6 5 14),
   ((14,23),.early 7 4 28 6 5 14),
   ((14,25),.early 7 4 28 6 5 14),
   ((14,29),.early 7 4 28 6 5 14),
   ((14,30),.early 7 4 28 6 5 14),
   ((14,32),.early 7 4 28 6 5 14),
   ((14,33),.early 7 4 28 6 5 14),
   ((14,37),.early 7 4 28 6 5 14),
   ((14,41),.early 7 4 28 6 5 14),
   ((14,42),.early 7 4 28 6 5 14),
   ((14,45),.early 7 4 28 6 5 14),
   ((14,46),.early 7 4 28 6 5 14),
   ((14,48),.early 7 4 28 6 5 14),
   ((14,51),.early 7 4 28 6 5 14),
   ((14,52),.early 7 4 28 6 5 14),
   ((14,58),.early 7 4 28 6 5 14),
   ((14,65),.early 7 4 28 6 5 14),
   ((16,4),.early 7 4 25 6 5 13),
   ((16,5),.early 7 4 25 6 5 13),
   ((16,7),.early 7 4 25 6 5 13),
   ((16,8),.early 7 4 25 6 5 13),
   ((16,17),.early 7 4 25 6 5 13),
   ((16,18),.early 7 4 25 6 5 13),
   ((16,19),.early 7 4 25 6 5 13),
   ((16,20),.early 7 4 25 6 5 13),
   ((16,22),.early 7 4 25 6 5 13),
   ((16,23),.early 7 4 25 6 5 13),
   ((16,25),.early 7 4 25 6 5 13),
   ((16,29),.early 7 4 25 6 5 13),
   ((16,30),.early 7 4 25 6 5 13),
   ((16,32),.early 7 4 25 6 5 13),
   ((16,33),.early 7 4 25 6 5 13),
   ((16,37),.early 7 4 25 6 5 13),
   ((16,41),.early 7 4 25 6 5 13),
   ((16,42),.early 7 4 25 6 5 13),
   ((16,48),.early 7 4 25 6 5 13),
   ((16,51),.early 7 4 25 6 5 13),
   ((16,58),.early 7 4 25 6 5 13),
   ((16,65),.early 7 4 25 6 5 13),
   ((49,45),.drift 5 2 13 false 2 0),
   ((49,46),.drift 5 2 13 false 2 0),
   ((50,45),.drift 5 2 13 false 2 0),
   ((67,4),.early 7 4 20 6 5 8),
   ((67,5),.early 7 4 20 6 5 8),
   ((67,7),.early 7 4 20 6 5 8),
   ((67,8),.early 7 4 20 6 5 8),
   ((67,17),.early 7 4 20 6 5 8),
   ((67,18),.early 7 4 20 6 5 8),
   ((67,19),.early 7 4 20 6 5 8),
   ((67,20),.early 7 4 20 6 5 8),
   ((67,22),.early 7 4 20 6 5 8),
   ((67,23),.early 7 4 20 6 5 8),
   ((67,25),.early 7 4 20 6 5 8),
   ((67,29),.early 7 4 20 6 5 8),
   ((67,30),.early 7 4 20 6 5 8),
   ((67,32),.early 7 4 20 6 5 8),
   ((67,33),.early 7 4 20 6 5 8),
   ((67,37),.early 7 4 20 6 5 8),
   ((67,41),.early 7 4 20 6 5 8),
   ((67,42),.early 7 4 20 6 5 8),
   ((67,45),.early 7 4 20 6 5 8),
   ((67,48),.early 7 4 20 6 5 8),
   ((67,51),.early 7 4 20 6 5 8),
   ((67,58),.early 7 4 20 6 5 8),
   ((67,65),.early 7 4 20 6 5 8)]

theorem fastBaseLMOK : audit .fast 22 24 none fastBaseLMCases=true := by decide +kernel

def fastBaseLM (a : Digit) : ℕ := (show List ℕ from [0, 0, 37184258547413549488, 0, 37184302527878660528, 37188876496250208688, 0, 37183981465114116512, 37188876487660274096, 0, 37184293731785638320, 0, 37184293731785638320, 0, 0, 0, 0, 37188876496250208688, 37188876496250208688, 37184267343506571696, 37184267343506571696, 0, 37188876496250208688, 37188876496250208688, 37184293731785638320, 37188876496250208688, 37188867700157186480, 37184293731785638320, 37184293731785638320, 37188876496250208688, 36900645974068036000, 0, 36896072005696487840, 37184267343506571696, 0, 37184293731785638320, 0, 37184267343506571696, 0, 37184293731785638320, 0, 37188876496250208688, 37188876496250208688, 0, 36896063209603465632, 0, 0, 37184258547413549488, 37188876496250208688, 37184267197476110640, 36896028025231376800, 37188876496250208688, 0, 37184258547413549488, 0, 0, 0, 0, 37184302519288725936, 37184293731785638320, 37188867700157186480, 0, 37184293731785638320, 0, 37184293731785638320, 37188876496250208688, 0, 0, 0, 37188867700157186480, 0, 37184258547413549488, 37188832515785097648])[a.val]?.getD 0

theorem fastBaseLMSpan : covers fastLM fastBaseLM fastMask.l fastMask.m (fastBaseLMCases.map Prod.fst)=true := by decide +kernel

def fastBaseNet : Net := ⟨fastBaseGK,fastBaseGL,fastBaseGM,fastBaseKL,fastBaseKM,fastBaseLM⟩

theorem fastBaseGood : Admits fastBaseNet .fast := by
  intro w z h v
  obtain ⟨⟨g,k,l,m⟩,_⟩ := Join63.necessary (s:=.fast) (w:=w) h v
  obtain ⟨q0,q1,q2,q3,q4,q5⟩ := fastGood h v
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact Cuts64.gate (s:=.fast) (i:=12) (j:=20) (c:=none) (w:=w)
      (R:=fastGK) (S:=fastBaseGK) (A:=fastMask.g) (B:=fastMask.k) (L:=fastBaseGKCases)
      fastBaseGKOK fastBaseGKSpan h v trivial g k q0
  · exact Cuts64.gate (s:=.fast) (i:=12) (j:=22) (c:=none) (w:=w)
      (R:=fastGL) (S:=fastBaseGL) (A:=fastMask.g) (B:=fastMask.l) (L:=fastBaseGLCases)
      fastBaseGLOK fastBaseGLSpan h v trivial g l q1
  · exact Cuts64.gate (s:=.fast) (i:=12) (j:=24) (c:=none) (w:=w)
      (R:=fastGM) (S:=fastBaseGM) (A:=fastMask.g) (B:=fastMask.m) (L:=fastBaseGMCases)
      fastBaseGMOK fastBaseGMSpan h v trivial g m q2
  · exact Cuts64.gate (s:=.fast) (i:=20) (j:=22) (c:=none) (w:=w)
      (R:=fastKL) (S:=fastBaseKL) (A:=fastMask.k) (B:=fastMask.l) (L:=fastBaseKLCases)
      fastBaseKLOK fastBaseKLSpan h v trivial k l q3
  · exact Cuts64.gate (s:=.fast) (i:=20) (j:=24) (c:=none) (w:=w)
      (R:=fastKM) (S:=fastBaseKM) (A:=fastMask.k) (B:=fastMask.m) (L:=fastBaseKMCases)
      fastBaseKMOK fastBaseKMSpan h v trivial k m q4
  · exact Cuts64.gate (s:=.fast) (i:=22) (j:=24) (c:=none) (w:=w)
      (R:=fastLM) (S:=fastBaseLM) (A:=fastMask.l) (B:=fastMask.m) (L:=fastBaseLMCases)
      fastBaseLMOK fastBaseLMSpan h v trivial l m q5

theorem fastBaseFits : Fits .fast .all fastBaseNet := fun h v _ => fastBaseGood h v

theorem fastBaseSize : volume .fast .all fastBaseNet=114956 := by decide +kernel

end Goldbach18.Cuts64
#print axioms Goldbach18.Cuts64.fastBaseGKOK
#print axioms Goldbach18.Cuts64.fastBaseGKSpan
#print axioms Goldbach18.Cuts64.fastBaseGLOK
#print axioms Goldbach18.Cuts64.fastBaseGLSpan
#print axioms Goldbach18.Cuts64.fastBaseGMOK
#print axioms Goldbach18.Cuts64.fastBaseGMSpan
#print axioms Goldbach18.Cuts64.fastBaseKLOK
#print axioms Goldbach18.Cuts64.fastBaseKLSpan
#print axioms Goldbach18.Cuts64.fastBaseKMOK
#print axioms Goldbach18.Cuts64.fastBaseKMSpan
#print axioms Goldbach18.Cuts64.fastBaseLMOK
#print axioms Goldbach18.Cuts64.fastBaseLMSpan
#print axioms Goldbach18.Cuts64.fastBaseGood
#print axioms Goldbach18.Cuts64.fastBaseFits
#print axioms Goldbach18.Cuts64.fastBaseSize
