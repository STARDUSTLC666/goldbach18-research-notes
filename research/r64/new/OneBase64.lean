import Cuts64
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000
namespace Goldbach18.Cuts64
open Cross49 Masks61 Patch60 Four62 Graph63 Count64

def oneBaseGKCases : Tests :=
  [((2,41),.drift 3 2 9 false 1 0),
   ((4,41),.drift 3 2 9 false 1 0),
   ((4,43),.drift 2 2 8 true 1 0),
   ((6,41),.drift 3 2 9 false 1 0),
   ((8,30),.drift 2 7 41 false 2 0),
   ((8,41),.drift 3 2 9 false 1 0),
   ((10,29),.drift 3 2 0 false 13 4),
   ((10,37),.drift 3 2 0 false 11 4),
   ((10,41),.drift 3 2 9 false 1 0),
   ((12,29),.drift 3 2 0 false 13 4),
   ((12,37),.drift 3 2 0 false 11 4),
   ((12,41),.drift 3 2 9 false 1 0),
   ((17,2),.drift 2 2 0 false 9 3),
   ((17,18),.drift 2 2 0 false 9 3),
   ((17,24),.drift 2 2 0 false 9 3),
   ((17,25),.drift 2 2 0 false 9 3),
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
   ((22,41),.drift 3 2 9 false 1 0),
   ((25,29),.drift 3 2 0 false 13 4),
   ((25,30),.drift 2 2 13 false 2 0),
   ((25,37),.drift 3 2 0 false 11 4),
   ((25,41),.drift 3 2 9 false 1 0),
   ((26,25),.drift 3 2 15 false 1 0),
   ((26,30),.drift 2 4 37 false 2 0),
   ((26,41),.drift 3 2 9 false 1 0),
   ((27,5),.drift 2 3 21 true 1 0),
   ((27,28),.drift 2 3 20 true 1 0),
   ((27,29),.drift 3 2 0 false 13 4),
   ((27,30),.drift 2 6 23 false 2 0),
   ((27,44),.drift 2 3 19 true 1 0),
   ((27,64),.drift 3 2 10 true 1 0),
   ((28,41),.drift 3 2 9 false 1 0),
   ((30,25),.drift 3 2 13 false 3 0),
   ((30,28),.early 3 6 58 2 7 54),
   ((30,41),.drift 3 2 9 false 1 0),
   ((31,27),.drift 3 2 20 true 3 1),
   ((31,41),.drift 3 2 9 false 1 0),
   ((32,28),.early 3 6 56 2 7 52),
   ((32,41),.drift 3 2 9 false 1 0),
   ((33,27),.drift 3 2 0 false 13 4),
   ((33,29),.drift 3 2 0 false 13 4),
   ((33,30),.drift 2 2 9 false 2 0),
   ((33,41),.drift 3 2 9 false 1 0),
   ((34,28),.early 3 6 56 2 7 56),
   ((34,29),.drift 3 2 0 false 13 4),
   ((34,30),.drift 2 4 21 false 2 0),
   ((34,37),.drift 3 2 0 false 11 4),
   ((34,41),.drift 3 2 9 false 1 0),
   ((35,41),.drift 3 2 9 false 1 0),
   ((36,28),.early 3 6 54 2 7 54),
   ((36,29),.drift 3 2 0 false 13 4),
   ((36,30),.drift 2 4 19 false 2 0),
   ((36,37),.drift 3 2 0 false 11 4),
   ((36,41),.drift 3 2 9 false 1 0),
   ((38,24),.early 3 4 7 2 5 39),
   ((38,25),.drift 3 2 0 false 31 4),
   ((38,41),.drift 3 2 9 false 1 0),
   ((39,29),.drift 3 2 0 false 13 4),
   ((39,37),.drift 3 2 0 false 11 4),
   ((39,41),.drift 3 2 9 false 1 0),
   ((40,24),.early 3 4 7 2 5 41),
   ((40,41),.drift 3 2 9 false 1 0),
   ((41,25),.drift 2 2 7 false 2 0),
   ((41,29),.drift 3 2 0 false 13 4),
   ((41,30),.drift 2 2 7 false 2 0),
   ((41,41),.drift 3 2 9 false 1 0),
   ((42,25),.drift 2 2 7 false 2 0),
   ((42,29),.drift 3 2 0 false 13 4),
   ((42,30),.drift 2 2 7 false 2 0),
   ((42,37),.drift 3 2 0 false 11 4),
   ((42,41),.drift 3 2 9 false 1 0),
   ((43,29),.drift 3 2 0 false 13 4),
   ((43,37),.drift 3 2 0 false 11 4),
   ((43,41),.drift 3 2 9 false 1 0),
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
   ((47,29),.drift 3 2 0 false 13 4),
   ((47,37),.drift 3 2 0 false 11 4),
   ((47,41),.drift 3 2 9 false 1 0),
   ((48,29),.drift 3 2 0 false 13 4),
   ((48,30),.drift 2 2 9 false 2 0),
   ((48,37),.drift 3 2 0 false 11 4),
   ((48,41),.drift 3 2 9 false 1 0),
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
   ((53,29),.drift 3 2 0 false 13 4),
   ((53,37),.drift 3 2 0 false 11 4),
   ((53,41),.drift 3 2 9 false 1 0),
   ((53,43),.drift 2 3 11 true 1 0),
   ((53,44),.drift 2 3 11 true 1 0),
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
   ((66,29),.drift 3 2 0 false 13 4),
   ((66,37),.drift 3 2 0 false 11 4),
   ((66,41),.drift 3 2 9 false 1 0),
   ((68,17),.drift 3 2 0 false 22 4),
   ((68,29),.drift 3 2 0 false 13 4),
   ((68,37),.drift 3 2 0 false 11 4),
   ((68,41),.drift 3 2 9 false 1 0)]

theorem oneBaseGKOK : audit .one 12 20 none oneBaseGKCases=true := by decide +kernel

def oneBaseGK (a : Digit) : ℕ := (show List ℕ from [0, 0, 1943941926617088, 0, 6438745460965376, 0, 6447541553987584, 0, 6465132699844608, 0, 6465133740032000, 0, 6465133740032000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18453191615716524036, 0, 0, 18453121241150652416, 6465132666421248, 6298006915645440, 1943941926617088, 0, 18448617641523412992, 6447541553987584, 18448617641556967424, 5268859988738080, 55346679757313933312, 6447541553987584, 55346679757313933312, 0, 18453191615263539200, 6465133740032000, 18453191615263539200, 5268859988738080, 6447536453713952, 55346697355288510500, 55346679763102334976, 55346697355322064932, 55346697355322064932, 55346697355322064932, 6447536487399456, 55346697355053629472, 55346679763136020512, 6447536235741184, 55346697355322064932, 18453182819455729668, 0, 0, 0, 0, 6465132666290176, 6438745746178052, 6438745460965376, 0, 6465133740032000, 0, 6465133740032000, 0, 6465133773586432, 0, 6465133740032000, 0, 0, 0, 0])[a.val]?.getD 0

theorem oneBaseGKSpan : covers oneGK oneBaseGK oneMask.g oneMask.k (oneBaseGKCases.map Prod.fst)=true := by decide +kernel

def oneBaseGLCases : Tests :=
  [((8,19),.early 4 3 0 2 5 40),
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
   ((60,19),.early 6 3 0 2 7 48)]

theorem oneBaseGLOK : audit .one 12 22 none oneBaseGLCases=true := by decide +kernel

def oneBaseGL (a : Digit) : ℕ := (show List ℕ from [0, 0, 2031006889235448192, 0, 2031006897858937216, 0, 2031006897858937216, 0, 2031006897858937248, 0, 2031007035835810176, 0, 2031007035835810176, 0, 0, 0, 0, 6112514982036576884148, 0, 0, 0, 0, 6075621493751175796116, 0, 0, 6112514982036576884148, 2031006897859068288, 2031004698835812768, 2031006889235448192, 0, 6075043889492674024848, 2031006897858937216, 6075043889492640470416, 6112514982036576884148, 38339027218760466688, 2031006897858937216, 38339027218760466688, 0, 2031006897858937216, 2031007035835810176, 2031006897858937216, 6112514982036576884148, 6112514982036576884148, 2031006892486164736, 6112514982036576884148, 1181748929309785980960, 1182622627740193391008, 6112514982036576884148, 6112514982036576884148, 6112514982036576884148, 6112514982036576884148, 6112514982036576884148, 1182622627740227076512, 2031006897858937248, 0, 0, 0, 0, 2031006897858937248, 2031006897858937248, 2031006889269002656, 0, 2031007035835810176, 0, 2031007035835941248, 0, 2031007035835941248, 0, 2031007035835941248, 0, 0, 0, 0])[a.val]?.getD 0

theorem oneBaseGLSpan : covers oneGL oneBaseGL oneMask.g oneMask.l (oneBaseGLCases.map Prod.fst)=true := by decide +kernel

def oneBaseGMCases : Tests :=
  [((6,4),.early 5 4 13 2 7 25),
   ((26,17),.drift 2 6 20 false 11 0),
   ((27,65),.early 4 3 0 2 5 54),
   ((31,4),.early 5 4 13 2 7 25),
   ((49,5),.drift 2 2 5 false 5 0),
   ((49,25),.drift 2 2 7 false 2 0),
   ((50,25),.drift 2 2 7 false 2 0),
   ((59,20),.early 6 7 0 2 11 56),
   ((59,29),.early 5 8 0 2 11 54),
   ((59,37),.early 5 8 0 2 11 52)]

theorem oneBaseGMOK : audit .one 12 24 none oneBaseGMCases=true := by decide +kernel

def oneBaseGM (a : Digit) : ℕ := (show List ℕ from [0, 0, 295388210811371904, 0, 295388210844926336, 0, 295388210844926336, 0, 295388202255516064, 0, 295388348821799296, 0, 295388348821799296, 0, 0, 0, 0, 37188876496241820080, 0, 0, 0, 0, 295388210840732032, 0, 0, 37188876496241820080, 295388202254991744, 7155636206829952, 295388210811371904, 0, 295102323863191936, 295388210844926336, 295102323863191936, 37188876496241820080, 37188876483321397504, 295388210844926336, 37188876483321397504, 0, 295388210844926336, 295388348821799296, 295388210844926336, 37188876496241820080, 37188876496241820064, 37188876496241820080, 295388335935979904, 37188876496241820080, 37188876496241820064, 295388205472153856, 37188876496241820064, 7157822307434496, 295388335902294400, 37188876496241689008, 37188876496241820064, 295388348821799296, 0, 0, 0, 0, 295388202255516064, 295388210844926336, 295388210844926336, 0, 295388348821799296, 0, 295388348821799296, 0, 295388348821930368, 0, 295388348821930368, 0, 0, 0, 0])[a.val]?.getD 0

theorem oneBaseGMSpan : covers oneGM oneBaseGM oneMask.g oneMask.m (oneBaseGMCases.map Prod.fst)=true := by decide +kernel

def oneBaseKLCases : Tests :=
  [((30,25),.drift 7 2 23 false 2 0),
   ((30,29),.drift 3 2 14 false 2 0),
   ((30,30),.drift 3 2 14 false 2 0),
   ((30,41),.drift 3 2 14 false 2 0),
   ((30,42),.drift 3 2 14 false 2 0),
   ((30,48),.drift 3 2 16 false 2 0),
   ((30,51),.drift 3 2 15 false 2 0),
   ((32,29),.drift 3 2 10 false 5 0),
   ((32,30),.drift 3 2 10 false 5 0),
   ((32,41),.drift 3 2 10 false 4 0),
   ((43,27),.drift 3 3 24 true 1 0),
   ((43,30),.drift 3 2 13 false 5 1),
   ((45,4),.drift 3 2 1 false 9 3),
   ((45,18),.drift 3 2 0 false 11 4),
   ((45,29),.drift 3 2 9 false 3 0),
   ((45,30),.drift 3 2 9 false 3 0),
   ((45,39),.drift 3 2 0 false 13 4),
   ((45,41),.drift 3 2 9 false 2 0),
   ((45,42),.drift 3 2 9 false 2 0),
   ((45,62),.drift 3 2 0 false 11 4),
   ((46,29),.drift 3 2 9 false 3 0),
   ((46,30),.drift 3 2 9 false 3 0),
   ((46,41),.drift 3 2 9 false 2 0),
   ((47,33),.drift 3 2 0 false 13 4)]

theorem oneBaseKLOK : audit .one 20 22 none oneBaseKLCases=true := by decide +kernel

def oneBaseKL (a : Digit) : ℕ := (show List ℕ from [0, 0, 6111929226004231312820, 0, 0, 6112514982036576884148, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6112514979828930139572, 6112514696163520107956, 0, 0, 0, 0, 0, 38336489420699337120, 6112514982036576884148, 0, 6112514696163553662388, 6111929228211844502964, 6112514982036576884148, 1181746389405914890656, 0, 1181748641205762130336, 0, 0, 0, 0, 6112514693955940472244, 0, 0, 0, 6112514982036576884148, 0, 1217486956048697786400, 6110776592580260877748, 6071000511867672073504, 1181746389405948445088, 1217489493723279523872, 0, 6112514982036576884148, 6112514982036576884148, 0, 6111926976403440883124, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6050822133737792946592, 6112514693955906917812, 0, 0, 0, 0, 0, 0, 0])[a.val]?.getD 0

theorem oneBaseKLSpan : covers oneKL oneBaseKL oneMask.k oneMask.l (oneBaseKLCases.map Prod.fst)=true := by decide +kernel

def oneBaseKMCases : Tests :=
  [((30,8),.drift 5 2 23 false 2 0),
   ((30,25),.drift 5 2 19 false 2 0),
   ((30,30),.drift 5 2 21 false 2 0),
   ((30,32),.drift 5 2 19 false 2 0),
   ((30,33),.drift 5 2 15 false 2 0),
   ((30,41),.drift 5 2 13 false 2 0),
   ((30,42),.drift 5 2 13 false 2 0),
   ((30,48),.drift 5 2 15 false 2 0),
   ((30,51),.drift 5 2 23 false 2 0),
   ((30,58),.drift 5 2 25 false 2 0),
   ((49,4),.drift 3 2 1 false 9 3),
   ((49,5),.drift 3 2 7 false 5 0),
   ((49,18),.drift 3 2 0 false 11 4),
   ((49,29),.drift 3 2 9 false 3 0),
   ((49,30),.drift 3 2 9 false 3 0),
   ((49,41),.drift 3 2 9 false 2 0),
   ((49,42),.drift 3 2 9 false 2 0),
   ((50,5),.drift 3 2 7 false 5 0),
   ((50,29),.drift 3 2 9 false 3 0),
   ((50,30),.drift 3 2 9 false 3 0),
   ((50,41),.drift 3 2 9 false 2 0),
   ((52,17),.drift 3 2 0 false 13 4),
   ((64,18),.early 5 9 0 3 11 56),
   ((64,33),.early 6 8 0 3 11 62),
   ((64,41),.early 6 8 0 3 11 60),
   ((64,65),.early 5 9 0 3 11 58)]

theorem oneBaseKMOK : audit .one 20 24 none oneBaseKMCases=true := by decide +kernel

def oneBaseKM (a : Digit) : ℕ := (show List ℕ from [0, 0, 37186336610418819376, 0, 0, 37188590610333696432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37188588410203144624, 37188590617816334768, 0, 0, 0, 0, 0, 4620156449980448, 37188876496241820080, 0, 37186338809446269360, 37186338818032009520, 37188876496241820080, 36898106234237747248, 0, 37188876496241819952, 0, 0, 0, 0, 37188588410236699056, 0, 0, 0, 37188876496241820080, 0, 37188876496241820080, 36898106096826843136, 37188876496241820080, 37188876496241819952, 37186338814814978480, 0, 293129804297797888, 4617948870213888, 0, 7157830360498208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4617948837314592, 37188588410203144624, 0, 0, 0, 0, 0, 0, 0])[a.val]?.getD 0

theorem oneBaseKMSpan : covers oneKM oneBaseKM oneMask.k oneMask.m (oneBaseKMCases.map Prod.fst)=true := by decide +kernel

def oneBaseLMCases : Tests :=
  [((14,4),.early 7 4 28 6 5 14),
   ((14,5),.early 7 4 28 6 5 14),
   ((14,7),.early 7 4 28 6 5 14),
   ((14,8),.early 7 4 28 6 5 14),
   ((14,17),.early 7 4 28 6 5 14),
   ((14,18),.early 7 4 28 6 5 14),
   ((14,19),.early 7 4 28 6 5 14),
   ((14,20),.early 7 4 28 6 5 14),
   ((14,22),.early 7 4 28 6 5 14),
   ((14,25),.early 7 4 28 6 5 14),
   ((14,29),.early 7 4 28 6 5 14),
   ((14,30),.early 7 4 28 6 5 14),
   ((14,32),.early 7 4 28 6 5 14),
   ((14,33),.early 7 4 28 6 5 14),
   ((14,37),.early 7 4 28 6 5 14),
   ((14,41),.early 7 4 28 6 5 14),
   ((14,42),.early 7 4 28 6 5 14),
   ((14,48),.early 7 4 28 6 5 14),
   ((14,51),.early 7 4 28 6 5 14),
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
   ((22,45),.drift 5 2 0 false 17 6),
   ((49,5),.drift 7 2 15 false 5 0),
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
   ((67,65),.early 7 4 20 6 5 8),
   ((70,4),.early 7 4 31 6 5 15),
   ((70,5),.early 7 4 31 6 5 15),
   ((70,7),.early 7 4 31 6 5 15),
   ((70,8),.early 7 4 31 6 5 15),
   ((70,17),.early 7 4 31 6 5 15),
   ((70,18),.early 7 4 31 6 5 15),
   ((70,19),.early 7 4 31 6 5 15),
   ((70,20),.early 7 4 31 6 5 15),
   ((70,22),.early 7 4 31 6 5 15),
   ((70,25),.early 7 4 31 6 5 15),
   ((70,29),.early 7 4 31 6 5 15),
   ((70,30),.early 7 4 31 6 5 15),
   ((70,32),.early 7 4 31 6 5 15),
   ((70,33),.early 7 4 31 6 5 15),
   ((70,37),.early 7 4 31 6 5 15),
   ((70,41),.early 7 4 31 6 5 15),
   ((70,42),.early 7 4 31 6 5 15),
   ((70,45),.early 7 4 31 6 5 15),
   ((70,48),.early 7 4 31 6 5 15),
   ((70,51),.early 7 4 31 6 5 15),
   ((70,58),.early 7 4 31 6 5 15),
   ((70,65),.early 7 4 31 6 5 15),
   ((72,4),.early 7 4 22 6 5 8),
   ((72,5),.early 7 4 22 6 5 8),
   ((72,7),.early 7 4 22 6 5 8),
   ((72,8),.early 7 4 22 6 5 8),
   ((72,17),.early 7 4 22 6 5 8),
   ((72,18),.early 7 4 22 6 5 8),
   ((72,19),.early 7 4 22 6 5 8),
   ((72,20),.early 7 4 22 6 5 8),
   ((72,22),.early 7 4 22 6 5 8),
   ((72,25),.early 7 4 22 6 5 8),
   ((72,29),.early 7 4 22 6 5 8),
   ((72,30),.early 7 4 22 6 5 8),
   ((72,32),.early 7 4 22 6 5 8),
   ((72,33),.early 7 4 22 6 5 8),
   ((72,37),.early 7 4 22 6 5 8),
   ((72,41),.early 7 4 22 6 5 8),
   ((72,42),.early 7 4 22 6 5 8),
   ((72,45),.early 7 4 22 6 5 8),
   ((72,48),.early 7 4 22 6 5 8),
   ((72,51),.early 7 4 22 6 5 8),
   ((72,58),.early 7 4 22 6 5 8),
   ((72,65),.early 7 4 22 6 5 8)]

theorem oneBaseLMOK : audit .one 22 24 none oneBaseLMCases=true := by decide +kernel

def oneBaseLM (a : Digit) : ℕ := (show List ℕ from [0, 0, 37184258547405160880, 0, 37184302527870271920, 37184302527870271920, 0, 37183981465101533600, 37188876487651885488, 0, 37184293731777249712, 0, 37184293731777249712, 0, 0, 0, 0, 37184267343498183088, 37184302527870271920, 37184267343498183088, 37184267343498183088, 0, 37184267343498183072, 0, 37184293731777249712, 37188876496241820080, 37188867700148797872, 37184293731777249712, 37184293731777249712, 37188876496241820080, 7157826636087680, 0, 2583858264539520, 37184267343498183088, 0, 37184293731777249712, 0, 37184267343498183088, 0, 37184293731777249712, 0, 37188876496241820080, 37188876496241820080, 0, 2575062171517312, 0, 0, 37184258547405160880, 37188876496241820080, 290779050048487696, 2539877799428480, 37188876496241820080, 0, 37184258547405160880, 0, 0, 0, 0, 37184302519280337328, 37184293731777249712, 37188867700148797872, 0, 37184293731777249712, 0, 37184293731777249712, 37184267343498183088, 0, 0, 0, 0, 0, 0, 0])[a.val]?.getD 0

theorem oneBaseLMSpan : covers oneLM oneBaseLM oneMask.l oneMask.m (oneBaseLMCases.map Prod.fst)=true := by decide +kernel

def oneBaseNet : Net := ⟨oneBaseGK,oneBaseGL,oneBaseGM,oneBaseKL,oneBaseKM,oneBaseLM⟩

theorem oneBaseGood : Admits oneBaseNet .one := by
  intro w z h v
  obtain ⟨⟨g,k,l,m⟩,_⟩ := Join63.necessary (s:=.one) (w:=w) h v
  obtain ⟨q0,q1,q2,q3,q4,q5⟩ := oneGood h v
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact Cuts64.gate (s:=.one) (i:=12) (j:=20) (c:=none) (w:=w)
      (R:=oneGK) (S:=oneBaseGK) (A:=oneMask.g) (B:=oneMask.k) (L:=oneBaseGKCases)
      oneBaseGKOK oneBaseGKSpan h v trivial g k q0
  · exact Cuts64.gate (s:=.one) (i:=12) (j:=22) (c:=none) (w:=w)
      (R:=oneGL) (S:=oneBaseGL) (A:=oneMask.g) (B:=oneMask.l) (L:=oneBaseGLCases)
      oneBaseGLOK oneBaseGLSpan h v trivial g l q1
  · exact Cuts64.gate (s:=.one) (i:=12) (j:=24) (c:=none) (w:=w)
      (R:=oneGM) (S:=oneBaseGM) (A:=oneMask.g) (B:=oneMask.m) (L:=oneBaseGMCases)
      oneBaseGMOK oneBaseGMSpan h v trivial g m q2
  · exact Cuts64.gate (s:=.one) (i:=20) (j:=22) (c:=none) (w:=w)
      (R:=oneKL) (S:=oneBaseKL) (A:=oneMask.k) (B:=oneMask.l) (L:=oneBaseKLCases)
      oneBaseKLOK oneBaseKLSpan h v trivial k l q3
  · exact Cuts64.gate (s:=.one) (i:=20) (j:=24) (c:=none) (w:=w)
      (R:=oneKM) (S:=oneBaseKM) (A:=oneMask.k) (B:=oneMask.m) (L:=oneBaseKMCases)
      oneBaseKMOK oneBaseKMSpan h v trivial k m q4
  · exact Cuts64.gate (s:=.one) (i:=22) (j:=24) (c:=none) (w:=w)
      (R:=oneLM) (S:=oneBaseLM) (A:=oneMask.l) (B:=oneMask.m) (L:=oneBaseLMCases)
      oneBaseLMOK oneBaseLMSpan h v trivial l m q5

theorem oneBaseFits : Fits .one .all oneBaseNet := fun h v _ => oneBaseGood h v

theorem oneBaseSize : volume .one .all oneBaseNet=68966 := by decide +kernel

end Goldbach18.Cuts64
#print axioms Goldbach18.Cuts64.oneBaseGKOK
#print axioms Goldbach18.Cuts64.oneBaseGKSpan
#print axioms Goldbach18.Cuts64.oneBaseGLOK
#print axioms Goldbach18.Cuts64.oneBaseGLSpan
#print axioms Goldbach18.Cuts64.oneBaseGMOK
#print axioms Goldbach18.Cuts64.oneBaseGMSpan
#print axioms Goldbach18.Cuts64.oneBaseKLOK
#print axioms Goldbach18.Cuts64.oneBaseKLSpan
#print axioms Goldbach18.Cuts64.oneBaseKMOK
#print axioms Goldbach18.Cuts64.oneBaseKMSpan
#print axioms Goldbach18.Cuts64.oneBaseLMOK
#print axioms Goldbach18.Cuts64.oneBaseLMSpan
#print axioms Goldbach18.Cuts64.oneBaseGood
#print axioms Goldbach18.Cuts64.oneBaseFits
#print axioms Goldbach18.Cuts64.oneBaseSize
