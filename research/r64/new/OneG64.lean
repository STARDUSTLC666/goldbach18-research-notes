import OneBase64
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000
namespace Goldbach18.Cuts64
open Cross49 Masks61 Patch60 Four62 Graph63 Count64

def oneGKLCases : Tests :=
  [((2,5),.stop 7 2 66 9),
   ((2,25),.stop 7 2 70 9),
   ((2,51),.early 1 8 0 2 7 50),
   ((2,60),.early 1 14 0 2 13 86),
   ((24,5),.stop 2 7 64 10),
   ((24,33),.stop 2 7 76 10),
   ((24,41),.stop 2 7 74 10),
   ((28,5),.stop 7 2 64 9),
   ((28,25),.stop 7 2 66 9),
   ((28,51),.early 1 8 0 2 7 48),
   ((28,60),.early 1 14 0 2 13 84),
   ((30,5),.early 2 3 18 2 3 2),
   ((32,5),.early 2 3 16 2 3 2),
   ((32,25),.early 2 4 0 3 3 24),
   ((45,5),.early 2 3 14 2 2 2),
   ((45,8),.stop 3 2 36 (-5)),
   ((45,24),.early 2 3 18 2 2 4),
   ((45,25),.stop 3 2 30 2),
   ((45,58),.stop 3 2 26 (-5)),
   ((45,59),.early 2 3 14 2 2 4),
   ((45,60),.stop 3 3 30 (-11)),
   ((46,5),.early 2 3 14 2 3 2),
   ((46,25),.early 2 4 0 3 3 22),
   ((47,5),.drift 2 3 9 true 4 0),
   ((47,25),.early 2 3 11 2 2 7),
   ((47,27),.drift 2 3 9 true 12 0),
   ((47,32),.early 3 5 51 2 7 18),
   ((47,42),.early 3 6 7 2 7 21),
   ((47,44),.drift 2 3 9 true 2 0),
   ((47,47),.drift 2 3 10 true 1 0),
   ((47,48),.drift 2 3 10 true 1 0),
   ((47,50),.early 3 6 7 2 7 21),
   ((49,25),.stop 7 2 29 2),
   ((50,25),.stop 7 2 40 6),
   ((52,5),.early 13 2 46 13 2 20)]

theorem oneGKLOK : audit .one 20 22 (some (12,59)) oneGKLCases=true := by decide +kernel

def oneGKL (a : Digit) : ℕ := (show List ℕ from [0, 0, 6110774052699777226132, 0, 0, 6112514982036576884148, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6112514979828930139572, 6112514696163520107956, 0, 0, 0, 0, 0, 38336487213086146944, 6112514982036576884148, 0, 6112514696163553662388, 6110774054907390416276, 6112514982036576884148, 1181746389405914890624, 0, 1181748641205728575872, 0, 0, 0, 0, 6112514693955940472244, 0, 0, 0, 6112514982036576884148, 0, 1217486956048697786400, 6110776592580260877748, 6068982899234559759360, 1181746389405914890624, 1217487923616212320256, 0, 6112514982036543329716, 6112514982036543329716, 0, 6111926976403440883092, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6050822133737792946592, 6112514693955906917812, 0, 0, 0, 0, 0, 0, 0])[a.val]?.getD 0

theorem oneGKLSpan : covers oneBaseKL oneGKL oneMask.k oneMask.l (oneGKLCases.map Prod.fst)=true := by decide +kernel

def oneGKMCases : Tests :=
  [((2,8),.early 1 12 0 2 11 78),
   ((2,25),.stop 5 2 26 (-6)),
   ((2,58),.early 1 12 0 2 11 80),
   ((24,33),.stop 5 2 34 (-6)),
   ((24,41),.stop 5 2 32 (-6)),
   ((28,8),.early 1 12 0 2 11 76),
   ((28,25),.stop 5 2 24 (-6)),
   ((28,33),.stop 3 5 42 1),
   ((28,58),.early 1 12 0 2 11 78),
   ((32,25),.early 2 11 47 7 7 0),
   ((32,33),.early 2 11 45 7 7 0),
   ((32,41),.early 2 11 43 7 7 0),
   ((45,7),.stop 5 3 34 (-12)),
   ((49,8),.stop 3 2 36 (-5)),
   ((49,22),.stop 2 5 35 (-3)),
   ((49,25),.stop 3 2 30 2),
   ((49,58),.stop 3 2 26 (-5)),
   ((50,25),.early 2 4 0 3 3 22),
   ((52,30),.early 2 5 29 3 3 24),
   ((52,42),.early 3 4 7 2 5 19),
   ((52,43),.drift 2 3 9 true 2 0),
   ((52,48),.early 3 4 8 2 5 20),
   ((52,51),.drift 2 3 10 true 1 0),
   ((52,52),.drift 2 3 10 true 1 0)]

theorem oneGKMOK : audit .one 20 24 (some (12,59)) oneGKMCases=true := by decide +kernel

def oneGKM (a : Digit) : ℕ := (show List ℕ from [0, 0, 36898106234233552944, 0, 0, 37188590610333696432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37188588410203144624, 37188590617816334768, 0, 0, 0, 0, 0, 4617948836790304, 37188876496241820080, 0, 37186338809446269360, 36898108433256808496, 37188876496241820080, 36898106234237747248, 0, 37188874288595075376, 0, 0, 0, 0, 37188588410236699056, 0, 0, 0, 37188876496241820080, 0, 37188876496241820080, 36898106096826843136, 37188876496241819952, 37188876496241819952, 37186338814814978480, 0, 4899428108337152, 4617948836659456, 0, 107760729456672, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4617948837314592, 37188588410203144624, 0, 0, 0, 0, 0, 0, 0])[a.val]?.getD 0

theorem oneGKMSpan : covers oneBaseKM oneGKM oneMask.k oneMask.m (oneGKMCases.map Prod.fst)=true := by decide +kernel

def oneGLMCases : Tests :=
  [((5,43),.stop 5 2 24 (-6)),
   ((7,33),.stop 7 2 38 (-8)),
   ((7,41),.stop 7 2 36 (-8)),
   ((8,45),.early 5 8 0 2 11 60),
   ((24,45),.stop 5 2 32 (-6)),
   ((25,45),.stop 5 2 34 4),
   ((25,46),.early 4 8 0 5 7 30),
   ((25,52),.early 4 8 0 5 7 32),
   ((27,45),.stop 5 2 33 3),
   ((30,45),.early 2 11 45 7 7 0),
   ((32,45),.early 2 11 43 7 7 0),
   ((49,8),.early 5 4 0 2 7 52),
   ((49,22),.early 2 7 45 5 3 0),
   ((49,25),.stop 7 2 38 6),
   ((49,30),.early 2 7 37 7 3 0),
   ((49,32),.early 2 7 35 7 3 0),
   ((49,58),.early 5 4 0 2 7 54),
   ((58,45),.early 5 8 0 2 11 62),
   ((59,45),.stop 5 2 28 (-6)),
   ((60,45),.stop 5 2 28 (-7))]

theorem oneGLMOK : audit .one 22 24 (some (12,59)) oneGLMCases=true := by decide +kernel

def oneGLM (a : Digit) : ℕ := (show List ℕ from [0, 0, 37184258547405160880, 0, 37184302527870271920, 37184293731777249712, 0, 37183979257488343456, 37188841303279796656, 0, 37184293731777249712, 0, 37184293731777249712, 0, 0, 0, 0, 37184267343498183088, 37184302527870271920, 37184267343498183088, 37184267343498183088, 0, 37184267343498183072, 0, 37184258547405160880, 37184267343498183088, 37188867700148797872, 37184258547405160880, 37184293731777249712, 37188876496241820080, 7122642263998848, 0, 2548673892450688, 37184267343498183088, 0, 37184293731777249712, 0, 37184267343498183088, 0, 37184293731777249712, 0, 37188876496241820080, 37188876496241820080, 0, 2575062171517312, 0, 0, 37184258547405160880, 37188876496241820080, 2548668490317840, 2539877799428480, 37188876496241820080, 0, 37184258547405160880, 0, 0, 0, 0, 37184267334908248496, 37184258547405160880, 37188832515776709040, 0, 37184293731777249712, 0, 37184293731777249712, 37184267343498183088, 0, 0, 0, 0, 0, 0, 0])[a.val]?.getD 0

theorem oneGLMSpan : covers oneBaseLM oneGLM oneMask.l oneMask.m (oneGLMCases.map Prod.fst)=true := by decide +kernel

def oneGNet : Net := ⟨oneBaseGK,oneBaseGL,oneBaseGM,oneGKL,oneGKM,oneGLM⟩

theorem oneGGood : Fits .one .g oneGNet := by
  intro w z h v u
  obtain ⟨⟨g,k,l,m⟩,_⟩ := Join63.necessary (s:=.one) (w:=w) h v
  obtain ⟨q0,q1,q2,q3,q4,q5⟩ := oneBaseGood h v
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact q0
  · exact q1
  · exact q2
  · exact Cuts64.gate (s:=.one) (i:=20) (j:=22) (c:=(some (12,59))) (w:=w)
      (R:=oneBaseKL) (S:=oneGKL) (A:=oneMask.k) (B:=oneMask.l) (L:=oneGKLCases)
      oneGKLOK oneGKLSpan h v u.1 k l q3
  · exact Cuts64.gate (s:=.one) (i:=20) (j:=24) (c:=(some (12,59))) (w:=w)
      (R:=oneBaseKM) (S:=oneGKM) (A:=oneMask.k) (B:=oneMask.m) (L:=oneGKMCases)
      oneGKMOK oneGKMSpan h v u.1 k m q4
  · exact Cuts64.gate (s:=.one) (i:=22) (j:=24) (c:=(some (12,59))) (w:=w)
      (R:=oneBaseLM) (S:=oneGLM) (A:=oneMask.l) (B:=oneMask.m) (L:=oneGLMCases)
      oneGLMOK oneGLMSpan h v u.1 l m q5

theorem oneGSize : volume .one .g oneGNet=466 := by decide +kernel

end Goldbach18.Cuts64
#print axioms Goldbach18.Cuts64.oneGKLOK
#print axioms Goldbach18.Cuts64.oneGKLSpan
#print axioms Goldbach18.Cuts64.oneGKMOK
#print axioms Goldbach18.Cuts64.oneGKMSpan
#print axioms Goldbach18.Cuts64.oneGLMOK
#print axioms Goldbach18.Cuts64.oneGLMSpan
#print axioms Goldbach18.Cuts64.oneGGood
#print axioms Goldbach18.Cuts64.oneGSize
