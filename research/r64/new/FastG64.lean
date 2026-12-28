import FastBase64
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000
namespace Goldbach18.Cuts64
open Cross49 Masks61 Patch60 Four62 Graph63 Count64

def fastGKLCases : Tests :=
  [((2,5),.stop 7 2 62 9),
   ((2,25),.stop 7 2 66 9),
   ((2,51),.early 1 8 0 2 7 50),
   ((2,60),.early 1 14 0 2 13 86),
   ((24,5),.stop 2 7 60 10),
   ((24,33),.stop 2 7 70 10),
   ((24,41),.stop 2 7 68 10),
   ((28,5),.stop 7 2 60 9),
   ((28,25),.stop 7 2 62 9),
   ((28,51),.early 1 8 0 2 7 48),
   ((28,60),.early 1 14 0 2 13 84),
   ((32,25),.early 2 4 0 3 3 24),
   ((45,8),.stop 3 2 36 (-5)),
   ((45,24),.early 2 3 16 2 2 4),
   ((45,25),.stop 3 2 26 2),
   ((45,32),.early 2 9 39 7 5 0),
   ((45,58),.stop 3 2 26 (-5)),
   ((45,59),.early 2 3 14 2 2 4),
   ((45,60),.stop 3 2 29 (-8)),
   ((46,25),.early 2 4 0 3 3 22),
   ((47,25),.early 2 3 11 2 2 7),
   ((47,32),.early 3 5 51 2 7 18),
   ((47,42),.early 3 6 7 2 7 21),
   ((47,44),.drift 2 3 9 true 2 0),
   ((47,47),.drift 2 3 10 true 1 0),
   ((47,48),.drift 2 3 10 true 1 0),
   ((47,50),.early 3 6 7 2 7 21),
   ((49,25),.stop 7 2 29 2),
   ((50,25),.stop 7 2 36 6),
   ((52,5),.early 13 2 46 13 2 20),
   ((71,51),.stop 2 7 44 (-14))]

theorem fastGKLOK : audit .fast 20 22 (some (12,59)) fastGKLCases=true := by decide +kernel

def fastGKL (a : Digit) : ℕ := (show List ℕ from [0, 0, 7881661483775902569876, 0, 0, 7883402125032065815988, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7883402125032032261556, 7883402125032032261556, 0, 0, 0, 0, 0, 7711029100371661160832, 7883402413112702227892, 0, 7883402127239679006132, 7881661485983515760020, 7883402413112702227892, 5313817061916862857600, 0, 5313819313716676542848, 0, 0, 0, 0, 7883402125032065815988, 0, 0, 0, 7883402413112702227892, 0, 627191145690000523264, 7881664023656386221492, 756320606001918137344, 5313817061916862857600, 627192113257649274880, 0, 7883402413112668673460, 7883402413112668673460, 0, 7882526177103414515092, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7821709564813918290336, 7883402125032032261556, 0, 2951767985857130135936, 0, 0, 0, 7883399873232252130740, 7882816942953379878324])[a.val]?.getD 0

theorem fastGKLSpan : covers fastBaseKL fastGKL fastMask.k fastMask.l (fastGKLCases.map Prod.fst)=true := by decide +kernel

def fastGKMCases : Tests :=
  [((2,8),.early 1 12 0 2 11 78),
   ((2,25),.stop 5 2 22 (-6)),
   ((2,58),.early 1 12 0 2 11 80),
   ((24,33),.stop 5 2 28 (-6)),
   ((24,41),.stop 5 2 26 (-6)),
   ((28,8),.early 1 12 0 2 11 76),
   ((28,22),.stop 2 5 54 7),
   ((28,25),.stop 5 2 20 (-6)),
   ((28,33),.stop 3 5 42 1),
   ((28,58),.early 1 12 0 2 11 78),
   ((32,25),.early 2 11 47 7 7 0),
   ((32,33),.early 2 11 45 7 7 0),
   ((32,41),.early 2 11 43 7 7 0),
   ((45,7),.stop 5 2 33 (-9)),
   ((49,8),.stop 3 2 36 (-5)),
   ((49,25),.stop 3 2 26 2),
   ((49,32),.early 2 9 39 7 5 0),
   ((49,58),.stop 3 2 26 (-5)),
   ((50,25),.early 2 4 0 3 3 22),
   ((52,30),.early 2 5 29 3 3 24),
   ((52,42),.early 3 4 7 2 5 19),
   ((52,43),.drift 2 3 9 true 2 0),
   ((52,48),.early 3 4 8 2 5 20),
   ((52,51),.drift 2 3 10 true 1 0),
   ((52,52),.drift 2 3 10 true 1 0)]

theorem fastGKMOK : audit .fast 20 24 (some (12,59)) fastGKMCases=true := by decide +kernel

def fastGKM (a : Digit) : ℕ := (show List ℕ from [0, 0, 36898106234241941552, 0, 0, 37188588410245087664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37188588410211533232, 37188588410211533232, 0, 0, 0, 0, 0, 4617948845178912, 37188876496250208688, 0, 37186338809454657968, 36898108433265197104, 37188876496250208688, 36898106234246135856, 0, 37188874288603463984, 0, 0, 0, 0, 37188588410245087664, 0, 0, 0, 37188876496250208688, 0, 37188876496250208688, 4617949415997440, 37188876496250208560, 37188876496250208560, 37186338814823367088, 0, 4899423821758464, 4617948845048064, 0, 107760737845280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4617948845703200, 37188588410211533232, 0, 4617948845047824, 0, 0, 0, 37186336610431402416, 37186622488823333168])[a.val]?.getD 0

theorem fastGKMSpan : covers fastBaseKM fastGKM fastMask.k fastMask.m (fastGKMCases.map Prod.fst)=true := by decide +kernel

def fastGLMCases : Tests :=
  [((5,43),.stop 5 2 20 (-6)),
   ((5,45),.stop 2 5 30 (-10)),
   ((5,46),.early 2 5 18 2 5 2),
   ((5,52),.early 2 5 20 2 5 2),
   ((7,33),.stop 7 2 34 (-8)),
   ((7,41),.stop 7 2 32 (-8)),
   ((8,45),.early 5 8 0 2 11 60),
   ((24,45),.stop 5 2 26 (-6)),
   ((25,45),.stop 5 2 30 4),
   ((25,46),.early 4 8 0 5 7 30),
   ((25,52),.early 4 8 0 5 7 32),
   ((27,45),.stop 5 2 29 3),
   ((30,45),.early 2 11 45 7 7 0),
   ((32,45),.early 2 11 43 7 7 0),
   ((49,8),.early 5 4 0 2 7 52),
   ((49,25),.stop 7 2 34 6),
   ((49,30),.early 2 7 37 7 3 0),
   ((49,32),.early 2 7 35 7 3 0),
   ((49,58),.early 5 4 0 2 7 54),
   ((58,45),.early 5 8 0 2 11 62),
   ((59,45),.stop 5 2 24 (-6)),
   ((60,45),.stop 5 2 24 (-7))]

theorem fastGLMOK : audit .fast 22 24 (some (12,59)) fastGLMCases=true := by decide +kernel

def fastGLM (a : Digit) : ℕ := (show List ℕ from [0, 0, 37184258547413549488, 0, 37184302527878660528, 37184258547413549488, 0, 37183979257500926368, 37188841303288185264, 0, 37184293731785638320, 0, 37184293731785638320, 0, 0, 0, 0, 37188876496250208688, 37188876496250208688, 37184267343506571696, 37184267343506571696, 0, 37188876496250208688, 37188876496250208688, 37184258547413549488, 37184267343506571696, 37188867700157186480, 37184258547413549488, 37184293731785638320, 37188876496250208688, 36900610789695947168, 0, 36896036821324399008, 37184267343506571696, 0, 37184293731785638320, 0, 37184267343506571696, 0, 37184293731785638320, 0, 37188876496250208688, 37188876496250208688, 0, 36896063209603465632, 0, 0, 37184258547413549488, 37188876496250208688, 36896036815922135088, 36896028025231376800, 37188876496250208688, 0, 37184258547413549488, 0, 0, 0, 0, 37184267334916637104, 37184258547413549488, 37188832515785097648, 0, 37184293731785638320, 0, 37184293731785638320, 37188876496250208688, 0, 0, 0, 37188867700157186480, 0, 37184258547413549488, 37188832515785097648])[a.val]?.getD 0

theorem fastGLMSpan : covers fastBaseLM fastGLM fastMask.l fastMask.m (fastGLMCases.map Prod.fst)=true := by decide +kernel

def fastGNet : Net := ⟨fastBaseGK,fastBaseGL,fastBaseGM,fastGKL,fastGKM,fastGLM⟩

theorem fastGGood : Fits .fast .g fastGNet := by
  intro w z h v u
  obtain ⟨⟨g,k,l,m⟩,_⟩ := Join63.necessary (s:=.fast) (w:=w) h v
  obtain ⟨q0,q1,q2,q3,q4,q5⟩ := fastBaseGood h v
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact q0
  · exact q1
  · exact q2
  · exact Cuts64.gate (s:=.fast) (i:=20) (j:=22) (c:=(some (12,59))) (w:=w)
      (R:=fastBaseKL) (S:=fastGKL) (A:=fastMask.k) (B:=fastMask.l) (L:=fastGKLCases)
      fastGKLOK fastGKLSpan h v u.1 k l q3
  · exact Cuts64.gate (s:=.fast) (i:=20) (j:=24) (c:=(some (12,59))) (w:=w)
      (R:=fastBaseKM) (S:=fastGKM) (A:=fastMask.k) (B:=fastMask.m) (L:=fastGKMCases)
      fastGKMOK fastGKMSpan h v u.1 k m q4
  · exact Cuts64.gate (s:=.fast) (i:=22) (j:=24) (c:=(some (12,59))) (w:=w)
      (R:=fastBaseLM) (S:=fastGLM) (A:=fastMask.l) (B:=fastMask.m) (L:=fastGLMCases)
      fastGLMOK fastGLMSpan h v u.1 l m q5

theorem fastGSize : volume .fast .g fastGNet=810 := by decide +kernel

end Goldbach18.Cuts64
#print axioms Goldbach18.Cuts64.fastGKLOK
#print axioms Goldbach18.Cuts64.fastGKLSpan
#print axioms Goldbach18.Cuts64.fastGKMOK
#print axioms Goldbach18.Cuts64.fastGKMSpan
#print axioms Goldbach18.Cuts64.fastGLMOK
#print axioms Goldbach18.Cuts64.fastGLMSpan
#print axioms Goldbach18.Cuts64.fastGGood
#print axioms Goldbach18.Cuts64.fastGSize
