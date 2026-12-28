import MidBase64
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000
namespace Goldbach18.Cuts64
open Cross49 Masks61 Patch60 Four62 Graph63 Count64

def midGKLCases : Tests :=
  [((2,5),.stop 7 2 64 9),
   ((2,25),.stop 7 2 68 9),
   ((2,51),.early 1 8 0 2 7 50),
   ((2,60),.early 1 14 0 2 13 86),
   ((24,5),.stop 2 7 62 10),
   ((24,33),.stop 2 7 74 10),
   ((24,41),.stop 2 7 72 10),
   ((28,5),.stop 7 2 62 9),
   ((28,25),.stop 7 2 64 9),
   ((28,51),.early 1 8 0 2 7 48),
   ((28,60),.early 1 14 0 2 13 84),
   ((32,25),.early 2 4 0 3 3 24),
   ((45,8),.stop 3 2 36 (-5)),
   ((45,24),.early 2 3 18 2 2 4),
   ((45,25),.stop 3 2 28 2),
   ((45,32),.early 2 9 39 7 5 0),
   ((45,58),.stop 3 2 26 (-5)),
   ((45,59),.early 2 3 14 2 2 4),
   ((45,60),.stop 3 3 30 (-11)),
   ((45,71),.early 2 3 18 2 2 4),
   ((46,25),.early 2 4 0 3 3 22),
   ((47,25),.early 2 3 11 2 2 7),
   ((47,32),.early 3 5 51 2 7 18),
   ((47,42),.early 3 6 7 2 7 21),
   ((47,44),.drift 2 3 9 true 2 0),
   ((47,47),.drift 2 3 10 true 1 0),
   ((47,48),.drift 2 3 10 true 1 0),
   ((47,50),.early 3 6 7 2 7 21),
   ((49,25),.stop 7 2 29 2),
   ((50,25),.stop 7 2 38 6),
   ((52,5),.early 13 2 46 13 2 20),
   ((72,5),.stop 13 2 76 12),
   ((72,33),.early 5 4 0 2 7 50),
   ((72,41),.early 5 4 0 2 7 48),
   ((72,51),.early 1 8 0 2 7 42),
   ((72,60),.early 1 14 0 2 13 74)]

theorem midGKLOK : audit .mid 20 22 (some (12,59)) midGKLCases=true := by decide +kernel

def midGKL (a : Digit) : ℕ := (show List ℕ from [0, 0, 6110774052699785614740, 0, 0, 8473697935390771467700, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8473697935390737913268, 8473697935390737913268, 0, 0, 0, 0, 0, 37183565708487688576, 8473698223471407879604, 0, 8473697937598384657844, 6110774054907398804884, 8473698223471407879604, 1181746389405923295616, 0, 1181748641205736980864, 0, 0, 0, 0, 8473697935390771467700, 0, 0, 0, 8473698223471407879604, 0, 1217486956048706174976, 6110776592580269266356, 6068982899230269002752, 1181746389405923295616, 1217487923616354926592, 0, 8473698223471374325172, 8473698223471374325172, 0, 6111638746027297559956, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 147864030150744818080, 8473697935390737913268, 0, 288934063601877376, 0, 0, 0, 8473697937598384657844, 6110774052699819169172])[a.val]?.getD 0

theorem midGKLSpan : covers midBaseKL midGKL midMask.k midMask.l (midGKLCases.map Prod.fst)=true := by decide +kernel

def midGKMCases : Tests :=
  [((2,8),.early 1 12 0 2 11 78),
   ((2,25),.stop 5 2 24 (-6)),
   ((2,58),.early 1 12 0 2 11 80),
   ((24,33),.stop 5 2 32 (-6)),
   ((24,41),.stop 5 2 30 (-6)),
   ((28,8),.early 1 12 0 2 11 76),
   ((28,22),.stop 2 5 58 7),
   ((28,25),.stop 5 2 22 (-6)),
   ((28,33),.stop 3 5 42 1),
   ((28,58),.early 1 12 0 2 11 78),
   ((32,25),.early 2 11 47 7 7 0),
   ((32,33),.early 2 11 45 7 7 0),
   ((32,41),.early 2 11 43 7 7 0),
   ((45,7),.stop 5 3 34 (-12)),
   ((49,8),.stop 3 2 36 (-5)),
   ((49,25),.stop 3 2 28 2),
   ((49,32),.early 2 9 39 7 5 0),
   ((49,58),.stop 3 2 26 (-5)),
   ((50,25),.early 2 4 0 3 3 22),
   ((52,30),.early 2 5 29 3 3 24),
   ((52,42),.early 3 4 7 2 5 19),
   ((52,43),.drift 2 3 9 true 2 0),
   ((52,48),.early 3 4 8 2 5 20),
   ((52,51),.drift 2 3 10 true 1 0),
   ((52,52),.drift 2 3 10 true 1 0),
   ((71,33),.stop 5 2 32 (-6)),
   ((71,41),.stop 5 2 30 (-6)),
   ((72,8),.early 1 12 0 2 11 66),
   ((72,22),.stop 2 11 80 3),
   ((72,33),.early 5 8 0 2 11 58),
   ((72,41),.early 5 8 0 2 11 56),
   ((72,58),.early 1 12 0 2 11 68)]

theorem midGKMOK : audit .mid 20 24 (some (12,59)) midGKMCases=true := by decide +kernel

def midGKM (a : Digit) : ℕ := (show List ℕ from [0, 0, 36898106234241941552, 0, 0, 37188588410245087664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37188588410211533232, 37188588410211533232, 0, 0, 0, 0, 0, 4617948845178912, 37188876496250208688, 0, 37186338809454657968, 36898108433265197104, 37188876496250208688, 36898106234246135856, 0, 37188874288603463984, 0, 0, 0, 0, 37188588410245087664, 0, 0, 0, 37188876496250208688, 0, 37188876496250208688, 4617949415997440, 37188876496250208560, 37188876496250208560, 37186338814823367088, 0, 4899423821758464, 4617948845048064, 0, 107760737845280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4617948845703200, 37188588410211533232, 0, 4617948845047824, 0, 0, 0, 37186336610431402416, 36898106234275495984])[a.val]?.getD 0

theorem midGKMSpan : covers midBaseKM midGKM midMask.k midMask.m (midGKMCases.map Prod.fst)=true := by decide +kernel

def midGLMCases : Tests :=
  [((5,43),.stop 5 2 22 (-6)),
   ((5,45),.stop 2 5 32 (-10)),
   ((5,46),.early 2 5 18 2 5 2),
   ((5,52),.early 2 5 20 2 5 2),
   ((7,33),.stop 7 2 36 (-8)),
   ((7,41),.stop 7 2 34 (-8)),
   ((8,45),.early 5 8 0 2 11 60),
   ((24,45),.stop 5 2 30 (-6)),
   ((25,45),.stop 5 2 32 4),
   ((25,46),.early 4 8 0 5 7 30),
   ((25,52),.early 4 8 0 5 7 32),
   ((27,45),.stop 5 2 31 3),
   ((30,45),.early 2 11 45 7 7 0),
   ((32,45),.early 2 11 43 7 7 0),
   ((49,8),.early 5 4 0 2 7 52),
   ((49,25),.stop 7 2 36 6),
   ((49,30),.early 2 7 37 7 3 0),
   ((49,32),.early 2 7 35 7 3 0),
   ((49,58),.early 5 4 0 2 7 54),
   ((58,45),.early 5 8 0 2 11 62),
   ((59,45),.stop 5 2 26 (-6)),
   ((60,45),.stop 5 2 26 (-7)),
   ((71,45),.stop 5 2 30 (-6))]

theorem midGLMOK : audit .mid 22 24 (some (12,59)) midGLMCases=true := by decide +kernel

def midGLM (a : Digit) : ℕ := (show List ℕ from [0, 0, 37184258547413549488, 0, 37184302527878660528, 37184258547413549488, 0, 37183979257500926368, 37188841303288185264, 0, 37184293731785638320, 0, 37184293731785638320, 0, 0, 0, 0, 37188876496250208688, 37188876496250208688, 37184267343506571696, 37184267343506571696, 0, 37188876496250208688, 37188876496250208688, 37184258547413549488, 37184267343506571696, 37188867700157186480, 37184258547413549488, 37184293731785638320, 37188876496250208688, 36900610789695947168, 0, 36896036821324399008, 37184267343506571696, 0, 37184293731785638320, 0, 37184267343506571696, 0, 37184293731785638320, 0, 37188876496250208688, 37188876496250208688, 0, 36896063209603465632, 0, 0, 37184258547413549488, 37188876496250208688, 36896036815922135088, 36896028025231376800, 37188876496250208688, 0, 37184258547413549488, 0, 0, 0, 0, 37184267334916637104, 37184258547413549488, 37188832515785097648, 0, 37184293731785638320, 0, 37184293731785638320, 37188876496250208688, 0, 0, 0, 0, 37188867700157186480, 37184258547413549488, 37184293731785638320])[a.val]?.getD 0

theorem midGLMSpan : covers midBaseLM midGLM midMask.l midMask.m (midGLMCases.map Prod.fst)=true := by decide +kernel

def midGNet : Net := ⟨midBaseGK,midBaseGL,midBaseGM,midGKL,midGKM,midGLM⟩

theorem midGGood : Fits .mid .g midGNet := by
  intro w z h v u
  obtain ⟨⟨g,k,l,m⟩,_⟩ := Join63.necessary (s:=.mid) (w:=w) h v
  obtain ⟨q0,q1,q2,q3,q4,q5⟩ := midBaseGood h v
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact q0
  · exact q1
  · exact q2
  · exact Cuts64.gate (s:=.mid) (i:=20) (j:=22) (c:=(some (12,59))) (w:=w)
      (R:=midBaseKL) (S:=midGKL) (A:=midMask.k) (B:=midMask.l) (L:=midGKLCases)
      midGKLOK midGKLSpan h v u.1 k l q3
  · exact Cuts64.gate (s:=.mid) (i:=20) (j:=24) (c:=(some (12,59))) (w:=w)
      (R:=midBaseKM) (S:=midGKM) (A:=midMask.k) (B:=midMask.m) (L:=midGKMCases)
      midGKMOK midGKMSpan h v u.1 k m q4
  · exact Cuts64.gate (s:=.mid) (i:=22) (j:=24) (c:=(some (12,59))) (w:=w)
      (R:=midBaseLM) (S:=midGLM) (A:=midMask.l) (B:=midMask.m) (L:=midGLMCases)
      midGLMOK midGLMSpan h v u.1 l m q5

theorem midGSize : volume .mid .g midGNet=890 := by decide +kernel

end Goldbach18.Cuts64
#print axioms Goldbach18.Cuts64.midGKLOK
#print axioms Goldbach18.Cuts64.midGKLSpan
#print axioms Goldbach18.Cuts64.midGKMOK
#print axioms Goldbach18.Cuts64.midGKMSpan
#print axioms Goldbach18.Cuts64.midGLMOK
#print axioms Goldbach18.Cuts64.midGLMSpan
#print axioms Goldbach18.Cuts64.midGGood
#print axioms Goldbach18.Cuts64.midGSize
