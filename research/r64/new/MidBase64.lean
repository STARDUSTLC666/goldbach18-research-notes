import Cuts64
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000
namespace Goldbach18.Cuts64
open Cross49 Masks61 Patch60 Four62 Graph63 Count64

def midBaseGKCases : Tests :=
  [((2,41),.drift 3 2 9 false 1 0),
   ((4,41),.drift 3 2 9 false 1 0),
   ((4,43),.drift 2 2 8 true 1 0),
   ((6,25),.drift 3 2 13 false 7 0),
   ((6,41),.drift 3 2 9 false 1 0),
   ((8,30),.drift 2 7 41 false 2 0),
   ((8,41),.drift 3 2 9 false 1 0),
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
   ((22,30),.drift 2 2 27 false 2 0),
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
   ((68,41),.drift 3 2 9 false 1 0),
   ((70,29),.drift 3 2 0 false 13 4),
   ((70,37),.drift 3 2 0 false 11 4),
   ((70,41),.drift 3 2 9 false 1 0),
   ((71,29),.drift 3 2 0 false 13 4),
   ((71,37),.drift 3 2 0 false 11 4),
   ((71,41),.drift 3 2 9 false 1 0),
   ((71,43),.drift 2 3 13 true 1 0),
   ((71,44),.drift 2 3 13 true 1 0),
   ((72,29),.drift 3 2 0 false 13 4),
   ((72,37),.drift 3 2 0 false 11 4),
   ((72,41),.drift 3 2 9 false 1 0)]

theorem midBaseGKOK : audit .mid 12 20 none midBaseGKCases=true := by decide +kernel

def midBaseGK (a : Digit) : ℕ := (show List ℕ from [0, 0, 2361185185376749223936, 0, 2361189680180283572224, 0, 2361189688976376594432, 0, 2361189706567522451456, 0, 2361189706568562638848, 0, 2361189706568562638848, 4740819674479540043776, 0, 0, 0, 0, 0, 0, 0, 0, 7083556171845216501760, 7286470374249432743940, 0, 7102002845545618472960, 2361189706567488897024, 7083556022311383465984, 2361185185376749223936, 0, 4740815100511168495616, 2361189688976376594432, 4740815100511202050048, 5268859988738048, 4740819674479540043776, 6447541553987584, 4740819674479540043776, 0, 7102002915919731359744, 2361189706568562638848, 7102002915919731359744, 5268859988738048, 2361189688971276320768, 7286470374249432743940, 7286470356657246568448, 7286470374249466298404, 7138896421659789885476, 7138896421659789885476, 2361189688971309875200, 7286470374249197862944, 7286470356657280253984, 2361189688971058348032, 7138896421659789885476, 7102002907123923550212, 0, 0, 0, 0, 2361189706567488897024, 7083556163050213998596, 2361189680180283572224, 0, 2361189706568562638848, 0, 2361189706568562638848, 0, 2361189706568562638848, 0, 2361189706568562638848, 0, 2361189706568730411008, 4740819665689134628868, 2361189706568596324352])[a.val]?.getD 0

theorem midBaseGKSpan : covers midGK midBaseGK midMask.g midMask.k (midBaseGKCases.map Prod.fst)=true := by decide +kernel

def midBaseGLCases : Tests :=
  [((8,19),.early 4 3 0 2 5 40),
   ((22,20),.early 4 3 0 2 5 46),
   ((22,29),.early 4 3 11 2 5 29),
   ((22,37),.early 4 3 11 2 5 27),
   ((27,29),.early 5 4 0 2 7 64),
   ((27,65),.early 4 5 0 2 7 62),
   ((32,25),.drift 2 5 20 false 4 0),
   ((45,25),.drift 2 2 7 false 2 0),
   ((45,26),.drift 2 2 7 false 2 0),
   ((46,25),.drift 2 2 7 false 2 0),
   ((53,20),.early 6 3 0 2 7 50),
   ((53,29),.early 5 4 0 2 7 48),
   ((53,37),.early 5 4 0 2 7 46),
   ((58,19),.early 4 3 0 2 5 42),
   ((59,20),.early 6 3 0 2 7 48),
   ((59,29),.early 5 4 0 2 7 46),
   ((59,37),.early 5 4 0 2 7 44),
   ((60,19),.early 6 3 0 2 7 48),
   ((71,20),.early 6 3 0 2 7 52),
   ((71,29),.early 5 4 0 2 7 50),
   ((71,37),.early 5 4 0 2 7 48)]

theorem midBaseGLOK : audit .mid 12 22 none midBaseGLCases=true := by decide +kernel

def midBaseGL (a : Digit) : ℕ := (show List ℕ from [0, 0, 2363214248324066443648, 0, 2363214248332689932672, 0, 2363214248332689932672, 0, 2363214248332689932704, 0, 2363214248470666805632, 0, 2363214248470666805632, 38339027218802802944, 0, 0, 0, 8473698223471407879604, 0, 0, 0, 0, 8436804735186011510196, 8473698223471407879604, 0, 8473698223471407879604, 2363214248332689932672, 2363214246133666808192, 2363214248324066443648, 0, 6075043889492682560912, 2363214248332689932672, 6075043889492649006480, 8473698223471407879604, 38339027218769248512, 2363214248332689932672, 38339027218769248512, 0, 2363214248332689932672, 2363214248470666805632, 2363214248332689932672, 8473698223471407879604, 8473698223471407879604, 2363214248327321354496, 8473698223471407879604, 1218642417457218076704, 3580699357322443899296, 8473698223471407879604, 8473698223471407879604, 8473698223471407879604, 8473698223471407879604, 8473698223471407879604, 3580699357322477453728, 2363214248332689932704, 0, 0, 0, 0, 2363214248332689932704, 2363214248332689932704, 2363214248324099998112, 0, 2363214248470666805632, 0, 2363214248470666936704, 0, 2363214248470666936704, 0, 2363214248470666936704, 0, 2363214248470666805632, 2363214248332690063776, 2363214248470666936704])[a.val]?.getD 0

theorem midBaseGLSpan : covers midGL midBaseGL midMask.g midMask.l (midBaseGLCases.map Prod.fst)=true := by decide +kernel

def midBaseGMCases : Tests :=
  [((6,4),.early 5 4 13 2 7 25),
   ((27,65),.early 4 3 0 2 5 54),
   ((31,4),.early 5 4 13 2 7 25),
   ((49,25),.drift 2 2 7 false 2 0),
   ((50,25),.drift 2 2 7 false 2 0),
   ((59,20),.early 6 7 0 2 11 56),
   ((59,29),.early 5 8 0 2 11 54),
   ((59,37),.early 5 8 0 2 11 52)]

theorem midBaseGMOK : audit .mid 12 24 none midBaseGMCases=true := by decide +kernel

def midBaseGM (a : Digit) : ℕ := (show List ℕ from [0, 0, 295388210819760512, 0, 295388210853314944, 0, 295388210853314944, 0, 295388202263904672, 0, 295388348830187904, 0, 295388348830187904, 37188876483363733760, 0, 0, 0, 37188876496250208688, 0, 0, 0, 0, 295388348830712224, 37188876496250208688, 0, 37188876496250208688, 295388202263380352, 7155636181664128, 295388210819760512, 0, 295102323871580544, 295388210853314944, 295102323871580544, 37188876496250208688, 37188876483330179328, 295388210853314944, 37188876483330179328, 0, 295388210853314944, 295388348830187904, 295388210853314944, 37188876496250208688, 37188876496250208672, 37188876496250208688, 37188876483363733920, 37188876496250208688, 37188876496250208672, 295388205484736768, 37188876496250208672, 36900645969739513888, 37188876483330179488, 37188876496250208688, 37188876496250208672, 295388348830187904, 0, 0, 0, 0, 295388202263904672, 295388210853314944, 295388210853314944, 0, 295388348830187904, 0, 295388348830187904, 0, 295388348830318976, 0, 295388348830318976, 0, 295388348830187904, 295388348830318976, 295388348830318976])[a.val]?.getD 0

theorem midBaseGMSpan : covers midGM midBaseGM midMask.g midMask.m (midBaseGMCases.map Prod.fst)=true := by decide +kernel

def midBaseKLCases : Tests :=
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

theorem midBaseKLOK : audit .mid 20 22 none midBaseKLCases=true := by decide +kernel

def midBaseKL (a : Digit) : ℕ := (show List ℕ from [0, 0, 6111929226004239701428, 0, 0, 8473697935390771467700, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8473697935390737913268, 8473697935390737913268, 0, 0, 0, 0, 0, 37183567916100878752, 8473698223471407879604, 0, 8473697937598384657844, 6111929228211852891572, 8473698223471407879604, 1181746389405923295616, 0, 1181748641205770535296, 0, 0, 0, 0, 8473697935390771467700, 0, 0, 0, 8473698223471407879604, 0, 1217486956048706174976, 6110776592580269266356, 8432183753302498891008, 1181746389405956850048, 1217489493723287912448, 0, 8473698223471407879604, 8473698223471407879604, 0, 6111638746027297559988, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 147864030150744818080, 8473697935390737913268, 0, 288934063601877376, 0, 0, 0, 8473697937598384657844, 6111929228211852891572])[a.val]?.getD 0

theorem midBaseKLSpan : covers midKL midBaseKL midMask.k midMask.l (midBaseKLCases.map Prod.fst)=true := by decide +kernel

def midBaseKMCases : Tests :=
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

theorem midBaseKMOK : audit .mid 20 24 none midBaseKMCases=true := by decide +kernel

def midBaseKM (a : Digit) : ℕ := (show List ℕ from [0, 0, 37186336610427207984, 0, 0, 37188588410245087664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37188588410211533232, 37188588410211533232, 0, 0, 0, 0, 0, 4620156458369056, 37188876496250208688, 0, 37186338809454657968, 37186338818044592432, 37188876496250208688, 36898106234246135856, 0, 37188876496250208560, 0, 0, 0, 0, 37188588410245087664, 0, 0, 0, 37188876496250208688, 0, 37188876496250208688, 4617949415997440, 37188876496250208688, 37188876496250208560, 37186338814823367088, 0, 293129804301992192, 4617948878602496, 0, 7157830368886816, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4617948845703200, 37188588410211533232, 0, 4617948845047824, 0, 0, 0, 37186338818044592560, 37186338818044592432])[a.val]?.getD 0

theorem midBaseKMSpan : covers midKM midBaseKM midMask.k midMask.m (midBaseKMCases.map Prod.fst)=true := by decide +kernel

def midBaseLMCases : Tests :=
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

theorem midBaseLMOK : audit .mid 22 24 none midBaseLMCases=true := by decide +kernel

def midBaseLM (a : Digit) : ℕ := (show List ℕ from [0, 0, 37184258547413549488, 0, 37184302527878660528, 37188876496250208688, 0, 37183981465114116512, 37188876487660274096, 0, 37184293731785638320, 0, 37184293731785638320, 0, 0, 0, 0, 37188876496250208688, 37188876496250208688, 37184267343506571696, 37184267343506571696, 0, 37188876496250208688, 37188876496250208688, 37184293731785638320, 37188876496250208688, 37188867700157186480, 37184293731785638320, 37184293731785638320, 37188876496250208688, 36900645974068036000, 0, 36896072005696487840, 37184267343506571696, 0, 37184293731785638320, 0, 37184267343506571696, 0, 37184293731785638320, 0, 37188876496250208688, 37188876496250208688, 0, 36896063209603465632, 0, 0, 37184258547413549488, 37188876496250208688, 37184267197476110640, 36896028025231376800, 37188876496250208688, 0, 37184258547413549488, 0, 0, 0, 0, 37184302519288725936, 37184293731785638320, 37188867700157186480, 0, 37184293731785638320, 0, 37184293731785638320, 37188876496250208688, 0, 0, 0, 0, 37188867700157186480, 37184293731785638320, 37184293731785638320])[a.val]?.getD 0

theorem midBaseLMSpan : covers midLM midBaseLM midMask.l midMask.m (midBaseLMCases.map Prod.fst)=true := by decide +kernel

def midBaseNet : Net := ⟨midBaseGK,midBaseGL,midBaseGM,midBaseKL,midBaseKM,midBaseLM⟩

theorem midBaseGood : Admits midBaseNet .mid := by
  intro w z h v
  obtain ⟨⟨g,k,l,m⟩,_⟩ := Join63.necessary (s:=.mid) (w:=w) h v
  obtain ⟨q0,q1,q2,q3,q4,q5⟩ := midGood h v
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact Cuts64.gate (s:=.mid) (i:=12) (j:=20) (c:=none) (w:=w)
      (R:=midGK) (S:=midBaseGK) (A:=midMask.g) (B:=midMask.k) (L:=midBaseGKCases)
      midBaseGKOK midBaseGKSpan h v trivial g k q0
  · exact Cuts64.gate (s:=.mid) (i:=12) (j:=22) (c:=none) (w:=w)
      (R:=midGL) (S:=midBaseGL) (A:=midMask.g) (B:=midMask.l) (L:=midBaseGLCases)
      midBaseGLOK midBaseGLSpan h v trivial g l q1
  · exact Cuts64.gate (s:=.mid) (i:=12) (j:=24) (c:=none) (w:=w)
      (R:=midGM) (S:=midBaseGM) (A:=midMask.g) (B:=midMask.m) (L:=midBaseGMCases)
      midBaseGMOK midBaseGMSpan h v trivial g m q2
  · exact Cuts64.gate (s:=.mid) (i:=20) (j:=22) (c:=none) (w:=w)
      (R:=midKL) (S:=midBaseKL) (A:=midMask.k) (B:=midMask.l) (L:=midBaseKLCases)
      midBaseKLOK midBaseKLSpan h v trivial k l q3
  · exact Cuts64.gate (s:=.mid) (i:=20) (j:=24) (c:=none) (w:=w)
      (R:=midKM) (S:=midBaseKM) (A:=midMask.k) (B:=midMask.m) (L:=midBaseKMCases)
      midBaseKMOK midBaseKMSpan h v trivial k m q4
  · exact Cuts64.gate (s:=.mid) (i:=22) (j:=24) (c:=none) (w:=w)
      (R:=midLM) (S:=midBaseLM) (A:=midMask.l) (B:=midMask.m) (L:=midBaseLMCases)
      midBaseLMOK midBaseLMSpan h v trivial l m q5

theorem midBaseFits : Fits .mid .all midBaseNet := fun h v _ => midBaseGood h v

theorem midBaseSize : volume .mid .all midBaseNet=122513 := by decide +kernel

end Goldbach18.Cuts64
#print axioms Goldbach18.Cuts64.midBaseGKOK
#print axioms Goldbach18.Cuts64.midBaseGKSpan
#print axioms Goldbach18.Cuts64.midBaseGLOK
#print axioms Goldbach18.Cuts64.midBaseGLSpan
#print axioms Goldbach18.Cuts64.midBaseGMOK
#print axioms Goldbach18.Cuts64.midBaseGMSpan
#print axioms Goldbach18.Cuts64.midBaseKLOK
#print axioms Goldbach18.Cuts64.midBaseKLSpan
#print axioms Goldbach18.Cuts64.midBaseKMOK
#print axioms Goldbach18.Cuts64.midBaseKMSpan
#print axioms Goldbach18.Cuts64.midBaseLMOK
#print axioms Goldbach18.Cuts64.midBaseLMSpan
#print axioms Goldbach18.Cuts64.midBaseGood
#print axioms Goldbach18.Cuts64.midBaseFits
#print axioms Goldbach18.Cuts64.midBaseSize
