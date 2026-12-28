import Tree65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 RMask64

def midSet03p0 : Tree :=
  (.fork .l 23
  (.fork .m 46
  (.fork .m 45
  (.leaf [(⟨none,some 72,some 22,some 23,some 45⟩,.drift 3 2 10 false 11 0),
    (⟨none,some 72,some 22,some 23,some 46⟩,.drift 3 2 10 false 11 0),
    (⟨none,some 72,some 22,some 23,some 30⟩,.drift 7 2 8 false 221 0),
    (⟨none,some 72,some 22,some 23,some 32⟩,.drift 7 2 0 false 62 8)])
  (.leaf [(⟨none,some 72,some 22,some 45,some 24⟩,.stop 3 5 53 7),
    (⟨none,some 72,some 22,some 45,some 27⟩,.stop 3 2 27 (-5)),
    (⟨none,some 72,some 22,some 45,some 36⟩,.early 3 2 40 6 7 0),
    (⟨none,some 72,some 22,some 45,some 45⟩,.drift 3 2 10 false 9 0),
    (⟨none,some 72,some 22,some 45,some 46⟩,.drift 3 2 10 false 9 0),
    (⟨none,some 72,some 22,some 45,some 47⟩,.drift 3 2 12 false 11 0),
    (⟨none,some 72,some 22,some 45,some 52⟩,.drift 3 2 10 false 11 0),
    (⟨none,some 72,some 22,some 45,some 53⟩,.stop 3 5 51 7),
    (⟨none,some 72,some 22,some 45,some 55⟩,.stop 5 2 36 (-12)),
    (⟨none,some 72,some 22,some 45,some 59⟩,.stop 3 5 49 7),
    (⟨none,some 72,some 22,some 45,some 40⟩,.drift 5 2 34 false 186 1)]))
  (.fork .m 52
  (.leaf [(⟨none,some 72,some 22,some 46,some 30⟩,.early 7 2 77 12 2 0),
    (⟨none,some 72,some 22,some 46,some 32⟩,.early 5 2 79 11 3 0),
    (⟨none,some 72,some 22,some 46,some 36⟩,.early 5 2 45 12 2 0),
    (⟨none,some 72,some 22,some 46,some 38⟩,.early 5 2 23 12 2 0),
    (⟨none,some 72,some 22,some 46,some 40⟩,.early 5 2 25 12 2 0),
    (⟨none,some 72,some 22,some 46,some 45⟩,.drift 3 2 10 false 9 0),
    (⟨none,some 72,some 22,some 46,some 46⟩,.drift 3 2 10 false 9 0),
    (⟨none,some 72,some 22,some 46,some 47⟩,.drift 3 2 12 false 11 0),
    (⟨none,some 72,some 22,some 46,some 50⟩,.early 5 2 57 11 3 0),
    (⟨none,some 72,some 22,some 46,some 52⟩,.drift 3 2 10 false 11 0),
    (⟨none,some 72,some 22,some 46,some 66⟩,.early 5 2 47 11 3 0),
    (⟨none,some 72,some 22,some 46,some 24⟩,.early 5 2 126 14 3 0)])
  (.leaf [(⟨none,some 72,some 22,some 52,some 30⟩,.early 7 2 79 12 2 0),
    (⟨none,some 72,some 22,some 52,some 32⟩,.early 5 2 81 11 3 0),
    (⟨none,some 72,some 22,some 52,some 36⟩,.early 5 2 47 12 2 0),
    (⟨none,some 72,some 22,some 52,some 38⟩,.early 5 2 25 12 2 0),
    (⟨none,some 72,some 22,some 52,some 40⟩,.early 5 2 27 12 2 0),
    (⟨none,some 72,some 22,some 52,some 45⟩,.drift 3 2 10 false 11 0),
    (⟨none,some 72,some 22,some 52,some 46⟩,.drift 3 2 10 false 11 0),
    (⟨none,some 72,some 22,some 52,some 47⟩,.drift 3 2 12 false 15 0),
    (⟨none,some 72,some 22,some 52,some 50⟩,.early 5 2 59 11 3 0),
    (⟨none,some 72,some 22,some 52,some 66⟩,.early 5 2 49 11 3 0),
    (⟨none,some 72,some 22,some 52,some 24⟩,.early 5 2 130 14 3 0)])))
  (.fork .m 45
  (.fork .m 43
  (.leaf [(⟨none,some 72,some 23,some 23,some 45⟩,.drift 3 2 10 false 11 0),
    (⟨none,some 72,some 23,some 23,some 47⟩,.drift 3 2 4 true 17 1),
    (⟨none,some 72,some 23,some 23,some 30⟩,.drift 5 2 10 false 103 0)])
  (.leaf [(⟨none,some 72,some 23,some 43,some 45⟩,.drift 3 2 10 false 13 0),
    (⟨none,some 72,some 23,some 43,some 47⟩,.drift 3 2 4 true 19 1),
    (⟨none,some 72,some 23,some 43,some 30⟩,.drift 5 2 10 false 103 0)]))
  (.fork .m 46
  (.leaf [(⟨none,some 72,some 23,some 45,some 30⟩,.early 3 5 83 3 14 0),
    (⟨none,some 72,some 23,some 45,some 45⟩,.drift 3 2 10 false 9 0),
    (⟨none,some 72,some 23,some 45,some 47⟩,.drift 3 2 12 false 11 0),
    (⟨none,some 72,some 23,some 45,some 52⟩,.drift 3 2 10 false 11 0),
    (⟨none,some 72,some 23,some 45,some 50⟩,.drift 5 2 0 false 49 6)])
  (.fork .m 52
  (.leaf [(⟨none,some 72,some 23,some 46,some 45⟩,.drift 3 2 10 false 12 0),
    (⟨none,some 72,some 23,some 46,some 47⟩,.early 3 3 17 3 2 14)])
  (.leaf [(⟨none,some 72,some 23,some 52,some 45⟩,.drift 3 2 10 false 14 0),
    (⟨none,some 72,some 23,some 52,some 47⟩,.early 3 3 21 3 2 18)])))))

theorem midSet03p0OK : test .mid midSet03p0=true := by decide +kernel

def midSet03p1 : Tree :=
  (.both (.fork .l 44
  (.fork .m 43
  (.fork .l 32
  (.leaf [(⟨none,some 72,some 30,some 23,some 45⟩,.drift 3 2 10 false 8 0),
    (⟨none,some 72,some 30,some 23,some 46⟩,.drift 3 2 10 false 8 0),
    (⟨none,some 72,some 30,some 23,some 47⟩,.drift 3 2 16 false 11 0),
    (⟨none,some 72,some 30,some 23,some 60⟩,.early 5 2 57 5 5 0)])
  (.fork .m 25
  (.leaf [(⟨none,some 72,some 32,some 23,some 30⟩,.early 7 2 73 12 2 0)])
  (.leaf [(⟨none,some 72,some 32,some 25,some 46⟩,.early 5 2 51 8 2 0)])))
  (.fork .l 30
  (.leaf [(⟨none,some 72,some 25,some 43,some 13⟩,.early 5 2 33 6 2 0),
    (⟨none,some 72,some 25,some 43,some 24⟩,.stop 5 2 28 (-6)),
    (⟨none,some 72,some 25,some 43,some 30⟩,.early 5 2 51 5 3 0),
    (⟨none,some 72,some 25,some 43,some 32⟩,.early 5 2 49 5 3 0),
    (⟨none,some 72,some 25,some 43,some 34⟩,.early 5 2 29 6 2 0),
    (⟨none,some 72,some 25,some 43,some 40⟩,.early 5 2 23 6 2 0),
    (⟨none,some 72,some 25,some 43,some 47⟩,.early 3 2 11 3 2 3),
    (⟨none,some 72,some 25,some 43,some 53⟩,.stop 5 2 26 (-6)),
    (⟨none,some 72,some 25,some 43,some 59⟩,.stop 5 2 24 (-6)),
    (⟨none,some 72,some 25,some 43,some 60⟩,.stop 5 2 24 (-6))])
  (.fork .m 52
  (.leaf [(⟨none,some 72,some 30,some 46,some 13⟩,.drift 5 2 14 false 6 0),
    (⟨none,some 72,some 30,some 46,some 38⟩,.early 7 2 37 12 2 0),
    (⟨none,some 72,some 30,some 46,some 40⟩,.early 7 2 39 12 2 0),
    (⟨none,some 72,some 30,some 46,some 45⟩,.drift 3 2 10 false 6 0),
    (⟨none,some 72,some 30,some 46,some 46⟩,.drift 3 2 10 false 6 0),
    (⟨none,some 72,some 30,some 46,some 47⟩,.drift 3 2 12 false 8 0),
    (⟨none,some 72,some 30,some 46,some 51⟩,.early 5 2 47 7 3 0),
    (⟨none,some 72,some 30,some 46,some 52⟩,.drift 3 2 10 false 8 0),
    (⟨none,some 72,some 30,some 46,some 60⟩,.early 5 2 57 7 3 0)])
  (.leaf [(⟨none,some 72,some 30,some 52,some 13⟩,.drift 5 2 16 false 6 0),
    (⟨none,some 72,some 30,some 52,some 45⟩,.drift 3 2 10 false 8 0),
    (⟨none,some 72,some 30,some 52,some 46⟩,.drift 3 2 10 false 8 0),
    (⟨none,some 72,some 30,some 52,some 47⟩,.drift 3 2 12 false 12 0),
    (⟨none,some 72,some 30,some 52,some 60⟩,.early 5 2 59 7 3 0)]))))
  (.fork .l 50
  (.fork .l 47
  (.leaf [(⟨none,some 72,some 44,some 23,some 30⟩,.early 3 7 49 3 12 0),
    (⟨none,some 72,some 44,some 23,some 45⟩,.stop 3 2 43 5)])
  (.fork .l 49
  (.leaf [(⟨none,some 72,some 47,some 23,some 30⟩,.drift 5 2 8 false 107 0)])
  (.leaf [(⟨none,some 72,some 49,some 23,some 42⟩,.drift 3 2 10 false 9 0),
    (⟨none,some 72,some 49,some 23,some 45⟩,.drift 3 2 10 false 12 0),
    (⟨none,some 72,some 49,some 23,some 46⟩,.drift 3 2 10 false 12 0),
    (⟨none,some 72,some 49,some 23,some 48⟩,.drift 3 2 10 false 11 0)])))
  (.fork .l 58
  (.leaf [(⟨none,some 72,some 50,some 23,some 30⟩,.early 3 7 47 3 12 0)])
  (.fork .m 25
  (.leaf [(⟨none,some 72,some 58,some 23,some 46⟩,.stop 5 2 52 8),
    (⟨none,some 72,some 58,some 23,some 30⟩,.drift 5 2 6 false 106 0),
    (⟨none,some 72,some 58,some 23,some 32⟩,.drift 5 2 6 false 102 0),
    (⟨none,some 72,some 58,some 23,some 36⟩,.drift 7 2 7 false 133 1),
    (⟨none,some 72,some 58,some 23,some 38⟩,.drift 7 2 7 false 123 1),
    (⟨none,some 72,some 58,some 23,some 42⟩,.drift 5 2 6 false 100 0)])
  (.leaf [(⟨none,some 72,some 58,some 25,some 46⟩,.drift 5 2 0 false 35 6)]))))) (.leaf [(⟨some 23,none,none,none,some 0⟩,.stop 2 2 5 (-3)),
    (⟨some 23,none,none,none,some 1⟩,.stop 2 2 13 (-3)),
    (⟨some 23,none,none,none,some 3⟩,.stop 2 2 6 (-4)),
    (⟨some 23,none,none,none,some 4⟩,.stop 2 2 6 (-4)),
    (⟨some 23,none,none,none,some 5⟩,.drift 2 2 0 false 15 4),
    (⟨some 23,none,none,none,some 6⟩,.early 3 4 2 2 5 6),
    (⟨some 23,none,none,none,some 7⟩,.early 2 2 17 3 2 0),
    (⟨some 23,none,none,none,some 8⟩,.stop 2 2 12 (-4)),
    (⟨some 23,none,none,none,some 9⟩,.stop 2 2 28 2),
    (⟨some 23,none,none,none,some 10⟩,.early 2 2 22 2 2 0),
    (⟨some 23,none,none,none,some 11⟩,.stop 2 2 16 (-6)),
    (⟨some 23,none,none,none,some 12⟩,.early 2 2 24 2 2 0),
    (⟨some 23,none,none,none,some 13⟩,.early 2 3 19 4 2 0),
    (⟨some 23,none,none,none,some 14⟩,.early 1 3 0 2 2 24),
    (⟨some 23,none,none,none,some 15⟩,.early 2 2 17 3 2 0),
    (⟨some 23,none,none,none,some 16⟩,.stop 2 2 12 (-4)),
    (⟨some 23,none,none,none,some 17⟩,.drift 2 2 0 false 22 4),
    (⟨some 23,none,none,none,some 18⟩,.drift 2 2 0 false 11 4),
    (⟨some 23,none,none,none,some 21⟩,.stop 2 2 11 (-3)),
    (⟨some 23,none,none,none,some 22⟩,.stop 2 2 18 (-4)),
    (⟨some 23,none,none,none,some 23⟩,.drift 2 2 0 false 13 4),
    (⟨some 23,none,none,none,some 26⟩,.early 2 2 26 2 2 0),
    (⟨some 23,none,none,none,some 27⟩,.early 3 2 4 2 2 16),
    (⟨some 23,none,none,none,some 31⟩,.early 3 4 4 2 5 6),
    (⟨some 23,none,none,none,some 34⟩,.early 2 3 15 4 2 0),
    (⟨some 23,none,none,none,some 35⟩,.early 2 2 24 2 2 0),
    (⟨some 23,none,none,none,some 36⟩,.early 2 3 13 4 2 0),
    (⟨some 23,none,none,none,some 38⟩,.early 2 3 11 4 2 0),
    (⟨some 23,none,none,none,some 53⟩,.stop 2 2 16 (-6)),
    (⟨some 23,none,none,none,some 54⟩,.stop 2 2 17 (-7)),
    (⟨some 23,none,none,none,some 55⟩,.stop 2 2 15 (-7)),
    (⟨some 23,none,none,none,some 56⟩,.stop 2 2 15 (-7)),
    (⟨some 23,none,none,none,some 57⟩,.stop 2 2 7 (-3)),
    (⟨some 23,none,none,none,some 58⟩,.stop 2 2 14 (-4)),
    (⟨some 23,none,none,none,some 59⟩,.stop 2 2 14 (-6)),
    (⟨some 23,none,none,none,some 60⟩,.stop 2 2 14 (-6)),
    (⟨some 23,none,none,none,some 61⟩,.stop 2 2 28 2),
    (⟨some 23,none,none,none,some 62⟩,.early 2 2 22 2 2 0),
    (⟨some 23,none,none,none,some 63⟩,.stop 2 2 15 (-7)),
    (⟨some 23,none,none,none,some 64⟩,.stop 2 2 15 (-7)),
    (⟨some 23,none,none,none,some 65⟩,.drift 2 2 0 false 13 4),
    (⟨some 23,none,none,none,some 66⟩,.early 2 2 15 3 2 0),
    (⟨some 23,none,none,none,some 68⟩,.early 2 2 13 3 2 0),
    (⟨some 23,none,none,none,some 69⟩,.stop 2 2 10 (-4)),
    (⟨some 23,none,none,none,some 70⟩,.early 2 2 24 2 2 0),
    (⟨some 23,none,none,none,some 71⟩,.stop 2 2 19 (-7))]))

theorem midSet03p1OK : test .mid midSet03p1=true := by decide +kernel

def midSet03p2 : Tree :=
  (.both (.leaf [(⟨some 71,none,none,none,some 0⟩,.stop 2 2 12 (-8)),
    (⟨some 71,none,none,none,some 1⟩,.stop 2 2 13 (-7)),
    (⟨some 71,none,none,none,some 2⟩,.stop 2 2 13 (-7)),
    (⟨some 71,none,none,none,some 3⟩,.stop 2 2 13 (-9)),
    (⟨some 71,none,none,none,some 4⟩,.stop 2 2 13 (-9)),
    (⟨some 71,none,none,none,some 5⟩,.stop 2 2 19 (-7)),
    (⟨some 71,none,none,none,some 6⟩,.stop 2 2 19 (-7)),
    (⟨some 71,none,none,none,some 8⟩,.stop 2 2 22 (-8)),
    (⟨some 71,none,none,none,some 9⟩,.early 1 3 0 2 2 32),
    (⟨some 71,none,none,none,some 10⟩,.stop 2 2 40 5),
    (⟨some 71,none,none,none,some 12⟩,.stop 2 2 42 5),
    (⟨some 71,none,none,none,some 13⟩,.stop 2 2 19 (-7)),
    (⟨some 71,none,none,none,some 14⟩,.stop 2 2 19 (-7)),
    (⟨some 71,none,none,none,some 16⟩,.stop 2 2 22 (-8)),
    (⟨some 71,none,none,none,some 20⟩,.early 2 5 12 2 2 14),
    (⟨some 71,none,none,none,some 24⟩,.stop 2 2 46 7),
    (⟨some 71,none,none,none,some 25⟩,.early 2 2 13 2 2 11),
    (⟨some 71,none,none,none,some 26⟩,.stop 2 2 18 (-10)),
    (⟨some 71,none,none,none,some 27⟩,.drift 2 2 11 true 2 0),
    (⟨some 71,none,none,none,some 28⟩,.drift 2 2 11 true 2 0),
    (⟨some 71,none,none,none,some 35⟩,.stop 2 2 17 (-9)),
    (⟨some 71,none,none,none,some 37⟩,.early 2 2 32 1 4 0),
    (⟨some 71,none,none,none,some 39⟩,.stop 2 2 16 (-10)),
    (⟨some 71,none,none,none,some 40⟩,.stop 2 2 42 5),
    (⟨some 71,none,none,none,some 41⟩,.early 2 3 13 2 2 13),
    (⟨some 71,none,none,none,some 54⟩,.stop 2 2 15 (-9)),
    (⟨some 71,none,none,none,some 56⟩,.stop 2 2 46 6),
    (⟨some 71,none,none,none,some 60⟩,.stop 2 2 48 7),
    (⟨some 71,none,none,none,some 62⟩,.stop 2 2 15 (-9)),
    (⟨some 71,none,none,none,some 64⟩,.stop 2 2 46 6),
    (⟨some 71,none,none,none,some 65⟩,.early 2 2 64 3 2 0),
    (⟨some 71,none,none,none,some 68⟩,.stop 2 2 42 6),
    (⟨some 71,none,none,none,some 69⟩,.stop 2 2 18 (-8)),
    (⟨some 71,none,none,none,some 71⟩,.drift 2 2 12 true 1 0),
    (⟨some 71,none,none,none,some 72⟩,.drift 2 2 12 true 1 0)]) (.fork .m 19
  (.fork .m 17
  (.leaf [(⟨some 23,none,none,some 5,some 2⟩,.early 5 2 31 4 4 0),
    (⟨some 23,none,none,some 5,some 28⟩,.early 5 2 27 4 4 0),
    (⟨some 23,none,none,some 5,some 39⟩,.stop 5 2 24 (-6)),
    (⟨some 23,none,none,some 5,some 51⟩,.stop 2 2 13 (-3)),
    (⟨some 23,none,none,some 5,some 52⟩,.early 5 2 31 4 4 0),
    (⟨some 23,none,none,some 5,some 67⟩,.early 2 6 53 2 7 2),
    (⟨some 23,none,none,some 5,some 72⟩,.stop 5 4 37 (-13)),
    (⟨some 23,none,none,some 5,some 20⟩,.early 5 2 27 6 2 0),
    (⟨some 23,none,none,some 5,some 24⟩,.drift 5 2 0 false 27 6)])
  (.leaf [(⟨some 23,none,none,some 17,some 2⟩,.early 5 2 61 6 4 0),
    (⟨some 23,none,none,some 17,some 20⟩,.early 5 2 49 8 2 0),
    (⟨some 23,none,none,some 17,some 24⟩,.early 5 2 49 7 3 0),
    (⟨some 23,none,none,some 17,some 28⟩,.early 5 2 53 6 4 0),
    (⟨some 23,none,none,some 17,some 67⟩,.early 2 6 69 2 9 0),
    (⟨some 23,none,none,some 17,some 40⟩,.drift 2 2 21 false 92 0)]))
  (.fork .g 23
  (.leaf [(⟨some 13,none,none,some 23,some 2⟩,.stop 2 6 32 (-1)),
    (⟨some 13,none,none,some 23,some 10⟩,.early 5 2 49 6 2 0),
    (⟨some 13,none,none,some 23,some 12⟩,.early 5 2 51 6 2 0),
    (⟨some 13,none,none,some 23,some 26⟩,.early 5 2 53 6 2 0),
    (⟨some 13,none,none,some 23,some 27⟩,.stop 5 2 19 (-3)),
    (⟨some 13,none,none,some 23,some 35⟩,.early 5 2 51 6 2 0),
    (⟨some 13,none,none,some 23,some 62⟩,.early 5 2 49 6 2 0),
    (⟨some 13,none,none,some 23,some 70⟩,.drift 2 6 31 false 1 0)])
  (.fork .m 23
  (.leaf [(⟨some 23,none,none,some 19,some 2⟩,.early 5 2 51 4 4 0),
    (⟨some 23,none,none,some 19,some 28⟩,.early 5 2 47 4 4 0),
    (⟨some 23,none,none,some 19,some 39⟩,.stop 5 2 44 (-6)),
    (⟨some 23,none,none,some 19,some 49⟩,.stop 2 2 14 4),
    (⟨some 23,none,none,some 19,some 50⟩,.stop 2 2 14 4),
    (⟨some 23,none,none,some 19,some 51⟩,.stop 2 2 11 (-5)),
    (⟨some 23,none,none,some 19,some 52⟩,.early 2 4 11 4 2 9),
    (⟨some 23,none,none,some 19,some 67⟩,.early 2 6 71 2 7 0),
    (⟨some 23,none,none,some 19,some 20⟩,.early 5 2 47 6 2 0),
    (⟨some 23,none,none,some 19,some 24⟩,.early 5 2 47 5 3 0)])
  (.leaf [(⟨some 23,none,none,some 23,some 2⟩,.early 5 2 29 4 4 0),
    (⟨some 23,none,none,some 23,some 28⟩,.early 5 2 25 4 4 0)])))))

theorem midSet03p2OK : test .mid midSet03p2=true := by decide +kernel

def midSet03p3 : Tree :=
  (.fork .g 38
  (.fork .g 34
  (.fork .g 32
  (.leaf [(⟨some 30,none,none,some 23,some 2⟩,.stop 2 3 22 (-1)),
    (⟨some 30,none,none,some 23,some 10⟩,.early 2 6 67 2 7 0),
    (⟨some 30,none,none,some 23,some 12⟩,.early 2 6 69 2 7 0),
    (⟨some 30,none,none,some 23,some 18⟩,.drift 5 2 0 false 32 6),
    (⟨some 30,none,none,some 23,some 23⟩,.early 2 6 58 2 8 0),
    (⟨some 30,none,none,some 23,some 26⟩,.early 2 6 71 2 7 0),
    (⟨some 30,none,none,some 23,some 28⟩,.early 5 2 25 6 2 0),
    (⟨some 30,none,none,some 23,some 33⟩,.stop 2 3 26 2),
    (⟨some 30,none,none,some 23,some 35⟩,.early 2 6 69 2 7 0),
    (⟨some 30,none,none,some 23,some 62⟩,.early 2 6 67 2 7 0),
    (⟨some 30,none,none,some 23,some 65⟩,.drift 5 2 0 false 34 6),
    (⟨some 30,none,none,some 23,some 70⟩,.drift 2 3 21 false 1 0)])
  (.leaf [(⟨some 32,none,none,some 23,some 2⟩,.stop 2 3 20 (-1)),
    (⟨some 32,none,none,some 23,some 10⟩,.early 2 6 65 2 7 0),
    (⟨some 32,none,none,some 23,some 12⟩,.early 2 6 67 2 7 0),
    (⟨some 32,none,none,some 23,some 18⟩,.drift 5 2 0 false 30 6),
    (⟨some 32,none,none,some 23,some 23⟩,.early 2 6 56 2 8 0),
    (⟨some 32,none,none,some 23,some 26⟩,.early 2 3 27 2 6 0),
    (⟨some 32,none,none,some 23,some 28⟩,.early 5 2 23 6 2 0),
    (⟨some 32,none,none,some 23,some 33⟩,.stop 2 3 24 2),
    (⟨some 32,none,none,some 23,some 35⟩,.early 2 6 67 2 7 0),
    (⟨some 32,none,none,some 23,some 62⟩,.early 2 6 65 2 7 0),
    (⟨some 32,none,none,some 23,some 65⟩,.drift 5 2 0 false 32 6),
    (⟨some 32,none,none,some 23,some 70⟩,.drift 2 3 19 false 1 0)]))
  (.fork .g 36
  (.leaf [(⟨some 34,none,none,some 23,some 2⟩,.stop 2 6 28 (-1)),
    (⟨some 34,none,none,some 23,some 10⟩,.early 5 2 45 6 2 0),
    (⟨some 34,none,none,some 23,some 12⟩,.early 5 2 47 6 2 0),
    (⟨some 34,none,none,some 23,some 26⟩,.stop 2 6 33 3),
    (⟨some 34,none,none,some 23,some 28⟩,.early 2 6 31 2 7 4),
    (⟨some 34,none,none,some 23,some 35⟩,.early 5 2 47 6 2 0),
    (⟨some 34,none,none,some 23,some 62⟩,.early 5 2 45 6 2 0),
    (⟨some 34,none,none,some 23,some 70⟩,.drift 2 6 27 false 1 0)])
  (.leaf [(⟨some 36,none,none,some 23,some 2⟩,.stop 2 6 26 (-1)),
    (⟨some 36,none,none,some 23,some 10⟩,.early 5 2 43 6 2 0),
    (⟨some 36,none,none,some 23,some 12⟩,.early 5 2 45 6 2 0),
    (⟨some 36,none,none,some 23,some 26⟩,.drift 2 6 21 false 8 0),
    (⟨some 36,none,none,some 23,some 27⟩,.early 5 2 13 5 2 5),
    (⟨some 36,none,none,some 23,some 28⟩,.early 2 6 29 2 7 4),
    (⟨some 36,none,none,some 23,some 35⟩,.early 5 2 45 6 2 0),
    (⟨some 36,none,none,some 23,some 62⟩,.early 5 2 43 6 2 0),
    (⟨some 36,none,none,some 23,some 70⟩,.drift 2 6 25 false 1 0)])))
  (.fork .g 44
  (.fork .g 40
  (.leaf [(⟨some 38,none,none,some 23,some 2⟩,.early 5 2 21 6 2 0),
    (⟨some 38,none,none,some 23,some 5⟩,.early 2 6 40 4 6 0),
    (⟨some 38,none,none,some 23,some 10⟩,.early 5 2 37 6 2 0),
    (⟨some 38,none,none,some 23,some 12⟩,.early 5 2 39 6 2 0),
    (⟨some 38,none,none,some 23,some 18⟩,.drift 5 2 0 false 26 6),
    (⟨some 38,none,none,some 23,some 23⟩,.early 2 6 40 2 8 0),
    (⟨some 38,none,none,some 23,some 26⟩,.early 5 2 41 6 2 0),
    (⟨some 38,none,none,some 23,some 28⟩,.early 5 2 19 6 2 0),
    (⟨some 38,none,none,some 23,some 35⟩,.early 5 2 39 6 2 0),
    (⟨some 38,none,none,some 23,some 62⟩,.early 5 2 37 6 2 0),
    (⟨some 38,none,none,some 23,some 65⟩,.drift 5 2 0 false 28 6),
    (⟨some 38,none,none,some 23,some 70⟩,.early 5 2 39 6 2 0)])
  (.leaf [(⟨some 40,none,none,some 23,some 2⟩,.early 5 2 23 6 2 0),
    (⟨some 40,none,none,some 23,some 10⟩,.early 5 2 39 6 2 0),
    (⟨some 40,none,none,some 23,some 12⟩,.early 5 2 41 6 2 0),
    (⟨some 40,none,none,some 23,some 17⟩,.early 2 6 64 3 7 0),
    (⟨some 40,none,none,some 23,some 18⟩,.drift 5 2 0 false 28 6),
    (⟨some 40,none,none,some 23,some 23⟩,.early 2 6 42 2 8 0),
    (⟨some 40,none,none,some 23,some 26⟩,.early 5 2 43 6 2 0),
    (⟨some 40,none,none,some 23,some 28⟩,.early 5 2 21 6 2 0),
    (⟨some 40,none,none,some 23,some 35⟩,.early 5 2 41 6 2 0),
    (⟨some 40,none,none,some 23,some 62⟩,.early 5 2 39 6 2 0),
    (⟨some 40,none,none,some 23,some 65⟩,.drift 5 2 0 false 30 6),
    (⟨some 40,none,none,some 23,some 70⟩,.early 5 2 41 6 2 0)]))
  (.fork .g 45
  (.leaf [(⟨some 44,none,none,some 23,some 2⟩,.stop 2 2 12 (-1)),
    (⟨some 44,none,none,some 23,some 26⟩,.drift 2 2 7 false 6 0),
    (⟨some 44,none,none,some 23,some 27⟩,.early 2 2 13 2 2 7),
    (⟨some 44,none,none,some 23,some 33⟩,.stop 2 2 16 2),
    (⟨some 44,none,none,some 23,some 35⟩,.stop 5 2 46 6),
    (⟨some 44,none,none,some 23,some 62⟩,.stop 5 2 42 6),
    (⟨some 44,none,none,some 23,some 70⟩,.drift 2 2 11 false 1 0)])
  (.fork .g 46
  (.leaf [(⟨some 45,none,none,some 23,some 28⟩,.drift 5 2 16 false 5 0),
    (⟨some 45,none,none,some 23,some 2⟩,.stop 5 2 22 (-1))])
  (.leaf [(⟨some 46,none,none,some 23,some 28⟩,.drift 5 2 16 false 5 0),
    (⟨some 46,none,none,some 23,some 2⟩,.stop 5 2 22 (-1))])))))

theorem midSet03p3OK : test .mid midSet03p3=true := by decide +kernel

def midSet03p4 : Tree :=
  (.both (.fork .g 53
  (.fork .g 49
  (.leaf [(⟨some 47,none,none,some 23,some 10⟩,.early 2 2 24 2 2 0),
    (⟨some 47,none,none,some 23,some 12⟩,.early 2 2 26 2 2 0),
    (⟨some 47,none,none,some 23,some 18⟩,.drift 2 2 0 false 13 4),
    (⟨some 47,none,none,some 23,some 23⟩,.drift 2 2 0 false 15 4),
    (⟨some 47,none,none,some 23,some 26⟩,.early 2 2 28 2 2 0),
    (⟨some 47,none,none,some 23,some 65⟩,.drift 2 2 0 false 15 4),
    (⟨some 47,none,none,some 23,some 60⟩,.stop 2 2 16 (-6)),
    (⟨some 47,none,none,some 23,some 35⟩,.early 2 2 26 2 2 0),
    (⟨some 47,none,none,some 23,some 62⟩,.early 2 2 24 2 2 0),
    (⟨some 47,none,none,some 23,some 70⟩,.early 2 2 26 2 2 0)])
  (.fork .g 50
  (.leaf [(⟨some 49,none,none,some 23,some 2⟩,.stop 2 2 10 (-1)),
    (⟨some 49,none,none,some 23,some 33⟩,.stop 2 2 14 2),
    (⟨some 49,none,none,some 23,some 35⟩,.stop 2 2 14 3),
    (⟨some 49,none,none,some 23,some 62⟩,.stop 2 2 12 3),
    (⟨some 49,none,none,some 23,some 70⟩,.drift 2 2 9 false 1 0),
    (⟨some 49,none,none,some 23,some 60⟩,.stop 2 2 18 (-3))])
  (.leaf [(⟨some 50,none,none,some 23,some 2⟩,.stop 2 2 10 (-1)),
    (⟨some 50,none,none,some 23,some 26⟩,.drift 2 2 7 false 4 1),
    (⟨some 50,none,none,some 23,some 27⟩,.early 2 2 11 2 2 7),
    (⟨some 50,none,none,some 23,some 33⟩,.stop 2 2 14 2),
    (⟨some 50,none,none,some 23,some 35⟩,.stop 5 2 44 6),
    (⟨some 50,none,none,some 23,some 62⟩,.stop 5 2 40 6),
    (⟨some 50,none,none,some 23,some 70⟩,.drift 2 2 9 false 1 0)])))
  (.fork .g 59
  (.leaf [(⟨some 53,none,none,some 23,some 2⟩,.stop 5 2 18 (-6)),
    (⟨some 53,none,none,some 23,some 10⟩,.stop 5 2 42 (-6)),
    (⟨some 53,none,none,some 23,some 12⟩,.stop 5 2 44 (-6)),
    (⟨some 53,none,none,some 23,some 17⟩,.stop 5 2 46 (-6)),
    (⟨some 53,none,none,some 23,some 18⟩,.stop 5 2 24 (-5)),
    (⟨some 53,none,none,some 23,some 23⟩,.early 4 3 0 2 5 44),
    (⟨some 53,none,none,some 23,some 26⟩,.stop 5 2 46 (-6)),
    (⟨some 53,none,none,some 23,some 28⟩,.stop 5 2 16 (-6)),
    (⟨some 53,none,none,some 23,some 35⟩,.stop 5 2 44 (-6)),
    (⟨some 53,none,none,some 23,some 62⟩,.stop 5 2 42 (-6)),
    (⟨some 53,none,none,some 23,some 65⟩,.stop 5 2 26 (-5)),
    (⟨some 53,none,none,some 23,some 70⟩,.stop 5 2 44 (-6)),
    (⟨some 53,none,none,some 23,some 32⟩,.early 7 6 8 2 11 30),
    (⟨some 53,none,none,some 23,some 46⟩,.early 7 6 10 2 11 30)])
  (.fork .g 71
  (.leaf [(⟨some 59,none,none,some 23,some 27⟩,.stop 5 2 14 (-6)),
    (⟨some 59,none,none,some 23,some 40⟩,.early 1 6 0 2 5 36),
    (⟨some 59,none,none,some 23,some 70⟩,.stop 5 2 42 (-6)),
    (⟨some 59,none,none,some 23,some 17⟩,.stop 5 2 42 (-6)),
    (⟨some 59,none,none,some 23,some 18⟩,.stop 5 2 22 (-5)),
    (⟨some 59,none,none,some 23,some 23⟩,.early 4 3 0 2 5 42),
    (⟨some 59,none,none,some 23,some 65⟩,.stop 5 2 24 (-5)),
    (⟨some 59,none,none,some 23,some 2⟩,.stop 5 2 16 (-6)),
    (⟨some 59,none,none,some 23,some 10⟩,.stop 5 2 40 (-6)),
    (⟨some 59,none,none,some 23,some 12⟩,.stop 5 2 42 (-6)),
    (⟨some 59,none,none,some 23,some 26⟩,.stop 5 2 44 (-6)),
    (⟨some 59,none,none,some 23,some 28⟩,.stop 5 2 14 (-6)),
    (⟨some 59,none,none,some 23,some 35⟩,.stop 5 2 42 (-6)),
    (⟨some 59,none,none,some 23,some 62⟩,.stop 5 2 40 (-6)),
    (⟨some 59,none,none,some 23,some 32⟩,.early 7 6 8 2 11 28),
    (⟨some 59,none,none,some 23,some 46⟩,.early 7 6 10 2 11 28)])
  (.leaf [(⟨some 71,none,none,some 23,some 18⟩,.stop 5 2 32 (-7)),
    (⟨some 71,none,none,some 23,some 23⟩,.early 4 3 0 2 5 46),
    (⟨some 71,none,none,some 23,some 70⟩,.stop 5 2 46 (-6))])))) (.fork .l 23
  (.fork .l 8
  (.fork .l 7
  (.leaf [(⟨some 23,none,some 5,none,some 2⟩,.early 7 2 47 6 4 0),
    (⟨some 23,none,some 5,none,some 28⟩,.early 7 2 39 6 4 0),
    (⟨some 23,none,some 5,none,some 47⟩,.stop 2 2 13 (-3)),
    (⟨some 23,none,some 5,none,some 48⟩,.early 7 2 47 6 4 0),
    (⟨some 23,none,some 5,none,some 67⟩,.early 2 3 2 2 2 37),
    (⟨some 23,none,some 5,none,some 20⟩,.early 7 2 35 8 2 0),
    (⟨some 23,none,some 5,none,some 24⟩,.drift 7 2 0 false 35 8)])
  (.leaf [(⟨some 23,none,some 7,none,some 48⟩,.early 2 3 32 2 3 0),
    (⟨some 23,none,some 7,none,some 45⟩,.stop 2 2 36 2)]))
  (.fork .l 19
  (.leaf [(⟨some 23,none,some 8,none,some 45⟩,.drift 2 2 0 false 31 4),
    (⟨some 23,none,some 8,none,some 47⟩,.early 1 4 0 2 3 30)])
  (.leaf [(⟨some 23,none,some 19,none,some 30⟩,.stop 2 2 18 4),
    (⟨some 23,none,some 19,none,some 32⟩,.stop 2 2 16 4),
    (⟨some 23,none,some 19,none,some 45⟩,.stop 2 2 14 4),
    (⟨some 23,none,some 19,none,some 46⟩,.stop 2 2 14 4),
    (⟨some 23,none,some 19,none,some 47⟩,.stop 2 2 11 (-5)),
    (⟨some 23,none,some 19,none,some 48⟩,.early 2 4 11 4 2 9),
    (⟨some 23,none,some 19,none,some 67⟩,.early 2 2 55 2 3 0)])))
  (.fork .g 30
  (.fork .g 23
  (.leaf [(⟨some 13,none,some 23,none,some 10⟩,.early 7 2 57 8 2 0),
    (⟨some 13,none,some 23,none,some 12⟩,.early 7 2 59 8 2 0),
    (⟨some 13,none,some 23,none,some 26⟩,.early 7 2 61 8 2 0),
    (⟨some 13,none,some 23,none,some 27⟩,.stop 7 2 23 (-3)),
    (⟨some 13,none,some 23,none,some 33⟩,.stop 2 2 28 2),
    (⟨some 13,none,some 23,none,some 2⟩,.stop 2 2 24 (-1)),
    (⟨some 13,none,some 23,none,some 70⟩,.drift 2 2 23 false 1 0)])
  (.fork .l 58
  (.leaf [(⟨some 23,none,some 23,none,some 28⟩,.early 7 2 37 6 4 0),
    (⟨some 23,none,some 23,none,some 67⟩,.early 2 3 4 2 2 37)])
  (.leaf [(⟨some 23,none,some 58,none,some 45⟩,.drift 2 2 0 false 21 4),
    (⟨some 23,none,some 58,none,some 30⟩,.early 2 2 27 3 2 0),
    (⟨some 23,none,some 58,none,some 32⟩,.early 2 2 25 3 2 0),
    (⟨some 23,none,some 58,none,some 46⟩,.early 2 2 23 3 2 0),
    (⟨some 23,none,some 58,none,some 47⟩,.stop 2 2 24 (-6))])))
  (.fork .g 32
  (.leaf [(⟨some 30,none,some 23,none,some 67⟩,.early 2 3 4 2 2 37)])
  (.leaf [(⟨some 32,none,some 23,none,some 67⟩,.early 2 3 4 2 2 37)])))))

theorem midSet03p4OK : test .mid midSet03p4=true := by decide +kernel

def midSet03p5 : Tree :=
  (.fork .g 43
  (.fork .g 38
  (.fork .g 36
  (.leaf [(⟨some 34,none,some 23,none,some 10⟩,.early 7 2 53 8 2 0),
    (⟨some 34,none,some 23,none,some 12⟩,.early 7 2 55 8 2 0),
    (⟨some 34,none,some 23,none,some 26⟩,.stop 2 2 25 3),
    (⟨some 34,none,some 23,none,some 28⟩,.early 2 3 4 2 2 23),
    (⟨some 34,none,some 23,none,some 33⟩,.stop 2 2 24 2),
    (⟨some 34,none,some 23,none,some 2⟩,.stop 2 2 20 (-1)),
    (⟨some 34,none,some 23,none,some 70⟩,.drift 2 2 19 false 1 0)])
  (.leaf [(⟨some 36,none,some 23,none,some 10⟩,.early 7 2 51 8 2 0),
    (⟨some 36,none,some 23,none,some 12⟩,.early 7 2 53 8 2 0),
    (⟨some 36,none,some 23,none,some 26⟩,.early 7 2 55 8 2 0),
    (⟨some 36,none,some 23,none,some 27⟩,.early 7 2 17 7 2 5),
    (⟨some 36,none,some 23,none,some 28⟩,.early 2 3 4 2 2 21),
    (⟨some 36,none,some 23,none,some 33⟩,.stop 2 2 22 2),
    (⟨some 36,none,some 23,none,some 2⟩,.stop 2 2 18 (-1)),
    (⟨some 36,none,some 23,none,some 70⟩,.drift 2 2 17 false 1 0)]))
  (.fork .g 40
  (.leaf [(⟨some 38,none,some 23,none,some 6⟩,.early 3 2 2 2 2 25),
    (⟨some 38,none,some 23,none,some 7⟩,.early 2 2 27 4 2 17),
    (⟨some 38,none,some 23,none,some 10⟩,.early 2 2 41 2 3 0),
    (⟨some 38,none,some 23,none,some 12⟩,.early 2 2 43 2 3 0),
    (⟨some 38,none,some 23,none,some 15⟩,.early 2 2 27 4 2 17),
    (⟨some 38,none,some 23,none,some 18⟩,.early 2 2 39 5 2 0),
    (⟨some 38,none,some 23,none,some 26⟩,.early 2 2 45 2 3 0),
    (⟨some 38,none,some 23,none,some 28⟩,.early 7 2 23 8 2 0),
    (⟨some 38,none,some 23,none,some 31⟩,.early 3 2 4 2 2 25),
    (⟨some 38,none,some 23,none,some 65⟩,.early 2 2 41 5 2 0),
    (⟨some 38,none,some 23,none,some 66⟩,.early 2 2 25 4 2 17)])
  (.leaf [(⟨some 40,none,some 23,none,some 6⟩,.early 3 2 2 2 2 27),
    (⟨some 40,none,some 23,none,some 7⟩,.early 2 2 29 4 2 17),
    (⟨some 40,none,some 23,none,some 10⟩,.early 2 2 43 2 3 0),
    (⟨some 40,none,some 23,none,some 12⟩,.early 2 2 45 2 3 0),
    (⟨some 40,none,some 23,none,some 15⟩,.early 2 2 29 4 2 17),
    (⟨some 40,none,some 23,none,some 17⟩,.early 2 2 39 4 2 9),
    (⟨some 40,none,some 23,none,some 18⟩,.early 2 2 43 5 2 0),
    (⟨some 40,none,some 23,none,some 26⟩,.early 2 2 47 2 3 0),
    (⟨some 40,none,some 23,none,some 28⟩,.early 7 2 25 8 2 0),
    (⟨some 40,none,some 23,none,some 31⟩,.early 3 2 4 2 2 27),
    (⟨some 40,none,some 23,none,some 65⟩,.early 2 2 45 5 2 0),
    (⟨some 40,none,some 23,none,some 66⟩,.early 2 2 27 4 2 17)])))
  (.fork .g 46
  (.fork .g 45
  (.leaf [(⟨some 43,none,some 23,none,some 6⟩,.early 3 4 2 2 5 8),
    (⟨some 43,none,some 23,none,some 7⟩,.early 2 2 19 3 2 0),
    (⟨some 43,none,some 23,none,some 10⟩,.early 2 2 24 2 2 0),
    (⟨some 43,none,some 23,none,some 12⟩,.early 2 2 26 2 2 0),
    (⟨some 43,none,some 23,none,some 13⟩,.early 2 3 21 4 2 0),
    (⟨some 43,none,some 23,none,some 15⟩,.early 2 2 19 3 2 0),
    (⟨some 43,none,some 23,none,some 18⟩,.drift 2 2 0 false 13 4),
    (⟨some 43,none,some 23,none,some 23⟩,.drift 2 2 0 false 15 4),
    (⟨some 43,none,some 23,none,some 26⟩,.early 2 2 28 2 2 0),
    (⟨some 43,none,some 23,none,some 31⟩,.early 3 4 4 2 5 8),
    (⟨some 43,none,some 23,none,some 35⟩,.early 2 2 26 2 2 0),
    (⟨some 43,none,some 23,none,some 62⟩,.early 2 2 24 2 2 0),
    (⟨some 43,none,some 23,none,some 65⟩,.drift 2 2 0 false 15 4),
    (⟨some 43,none,some 23,none,some 66⟩,.early 2 2 17 3 2 0),
    (⟨some 43,none,some 23,none,some 67⟩,.early 2 3 4 2 2 37),
    (⟨some 43,none,some 23,none,some 70⟩,.early 2 2 26 2 2 0),
    (⟨some 43,none,some 23,none,some 56⟩,.stop 2 2 17 (-7)),
    (⟨some 43,none,some 23,none,some 64⟩,.stop 2 2 17 (-7)),
    (⟨some 43,none,some 23,none,some 34⟩,.early 2 3 17 4 2 0),
    (⟨some 43,none,some 23,none,some 36⟩,.early 2 3 15 4 2 0),
    (⟨some 43,none,some 23,none,some 38⟩,.early 2 3 13 4 2 0),
    (⟨some 43,none,some 23,none,some 55⟩,.stop 2 2 17 (-7)),
    (⟨some 43,none,some 23,none,some 63⟩,.stop 2 2 17 (-7)),
    (⟨some 43,none,some 23,none,some 68⟩,.early 2 2 15 3 2 0),
    (⟨some 43,none,some 23,none,some 71⟩,.stop 2 2 21 (-7))])
  (.leaf [(⟨some 45,none,some 23,none,some 2⟩,.stop 2 2 10 (-1)),
    (⟨some 45,none,some 23,none,some 33⟩,.stop 2 2 14 2),
    (⟨some 45,none,some 23,none,some 34⟩,.stop 2 2 14 2),
    (⟨some 45,none,some 23,none,some 35⟩,.stop 2 2 14 3),
    (⟨some 45,none,some 23,none,some 36⟩,.stop 2 2 22 3),
    (⟨some 45,none,some 23,none,some 38⟩,.stop 2 2 20 3),
    (⟨some 45,none,some 23,none,some 62⟩,.stop 2 2 12 3),
    (⟨some 45,none,some 23,none,some 68⟩,.stop 2 2 15 4),
    (⟨some 45,none,some 23,none,some 70⟩,.drift 2 2 9 false 1 0),
    (⟨some 45,none,some 23,none,some 56⟩,.stop 2 2 19 (-4)),
    (⟨some 45,none,some 23,none,some 64⟩,.stop 2 2 19 (-4)),
    (⟨some 45,none,some 23,none,some 54⟩,.stop 2 2 12 3),
    (⟨some 45,none,some 23,none,some 55⟩,.early 2 2 11 1 2 0),
    (⟨some 45,none,some 23,none,some 63⟩,.early 2 2 11 1 2 0),
    (⟨some 45,none,some 23,none,some 71⟩,.early 2 2 15 1 2 0)]))
  (.fork .g 47
  (.leaf [(⟨some 46,none,some 23,none,some 2⟩,.stop 2 2 10 (-1)),
    (⟨some 46,none,some 23,none,some 26⟩,.drift 2 2 7 false 4 1),
    (⟨some 46,none,some 23,none,some 27⟩,.early 2 2 11 2 2 7),
    (⟨some 46,none,some 23,none,some 33⟩,.stop 2 2 14 2),
    (⟨some 46,none,some 23,none,some 34⟩,.stop 2 2 14 2),
    (⟨some 46,none,some 23,none,some 35⟩,.stop 7 2 48 8),
    (⟨some 46,none,some 23,none,some 36⟩,.early 2 4 14 1 7 0),
    (⟨some 46,none,some 23,none,some 38⟩,.early 2 4 12 1 7 0),
    (⟨some 46,none,some 23,none,some 62⟩,.stop 7 2 44 8),
    (⟨some 46,none,some 23,none,some 70⟩,.drift 2 2 9 false 1 0),
    (⟨some 46,none,some 23,none,some 56⟩,.drift 2 4 21 true 11 3),
    (⟨some 46,none,some 23,none,some 64⟩,.drift 2 4 21 true 11 3)])
  (.fork .g 52
  (.leaf [(⟨some 47,none,some 23,none,some 5⟩,.stop 7 2 27 (-3))])
  (.leaf [(⟨some 52,none,some 23,none,some 26⟩,.drift 2 2 7 false 6 0),
    (⟨some 52,none,some 23,none,some 27⟩,.early 2 2 13 2 2 7),
    (⟨some 52,none,some 23,none,some 2⟩,.stop 2 2 12 (-1)),
    (⟨some 52,none,some 23,none,some 33⟩,.stop 2 2 16 2),
    (⟨some 52,none,some 23,none,some 34⟩,.stop 2 2 16 2),
    (⟨some 52,none,some 23,none,some 36⟩,.early 2 4 16 1 7 0),
    (⟨some 52,none,some 23,none,some 38⟩,.early 2 4 14 1 7 0),
    (⟨some 52,none,some 23,none,some 70⟩,.drift 2 2 11 false 1 0)])))))

theorem midSet03p5OK : test .mid midSet03p5=true := by decide +kernel

def midSet03p6 : Tree :=
  (.both (.fork .g 71
  (.fork .g 59
  (.leaf [(⟨some 53,none,some 23,none,some 5⟩,.stop 7 2 37 (-7)),
    (⟨some 53,none,some 23,none,some 7⟩,.early 5 4 0 2 7 54),
    (⟨some 53,none,some 23,none,some 10⟩,.stop 2 7 48 6),
    (⟨some 53,none,some 23,none,some 12⟩,.stop 2 7 50 6),
    (⟨some 53,none,some 23,none,some 13⟩,.early 6 3 0 2 7 58),
    (⟨some 53,none,some 23,none,some 15⟩,.early 5 4 0 2 7 54),
    (⟨some 53,none,some 23,none,some 17⟩,.stop 7 2 50 (-6)),
    (⟨some 53,none,some 23,none,some 18⟩,.stop 7 2 28 (-5)),
    (⟨some 53,none,some 23,none,some 23⟩,.early 4 5 0 2 7 48),
    (⟨some 53,none,some 23,none,some 26⟩,.stop 2 7 52 6),
    (⟨some 53,none,some 23,none,some 27⟩,.stop 7 2 35 (-7)),
    (⟨some 53,none,some 23,none,some 28⟩,.stop 2 7 66 9),
    (⟨some 53,none,some 23,none,some 65⟩,.stop 7 2 30 (-5)),
    (⟨some 53,none,some 23,none,some 66⟩,.early 5 4 0 2 7 52)])
  (.leaf [(⟨some 59,none,some 23,none,some 27⟩,.stop 2 7 46 (-14)),
    (⟨some 59,none,some 23,none,some 36⟩,.early 6 3 0 2 7 50),
    (⟨some 59,none,some 23,none,some 38⟩,.early 6 3 0 2 7 48),
    (⟨some 59,none,some 23,none,some 40⟩,.early 1 8 0 2 7 40),
    (⟨some 59,none,some 23,none,some 70⟩,.stop 2 7 48 6),
    (⟨some 59,none,some 23,none,some 17⟩,.stop 7 2 46 (-6)),
    (⟨some 59,none,some 23,none,some 18⟩,.stop 7 2 26 (-5)),
    (⟨some 59,none,some 23,none,some 23⟩,.early 4 5 0 2 7 46),
    (⟨some 59,none,some 23,none,some 65⟩,.stop 7 2 28 (-5)),
    (⟨some 59,none,some 23,none,some 2⟩,.stop 2 7 62 9),
    (⟨some 59,none,some 23,none,some 5⟩,.stop 7 2 35 (-7)),
    (⟨some 59,none,some 23,none,some 10⟩,.stop 2 7 46 6),
    (⟨some 59,none,some 23,none,some 12⟩,.stop 2 7 48 6),
    (⟨some 59,none,some 23,none,some 13⟩,.early 6 3 0 2 7 56),
    (⟨some 59,none,some 23,none,some 26⟩,.stop 2 7 50 6),
    (⟨some 59,none,some 23,none,some 28⟩,.stop 2 7 60 9),
    (⟨some 59,none,some 23,none,some 34⟩,.early 6 3 0 2 7 52),
    (⟨some 59,none,some 23,none,some 35⟩,.stop 2 7 48 6),
    (⟨some 59,none,some 23,none,some 62⟩,.stop 2 7 46 6),
    (⟨some 59,none,some 23,none,some 66⟩,.early 5 4 0 2 7 50),
    (⟨some 59,none,some 23,none,some 68⟩,.early 5 4 0 2 7 48),
    (⟨some 59,none,some 23,none,some 7⟩,.early 5 4 0 2 7 52),
    (⟨some 59,none,some 23,none,some 15⟩,.early 5 4 0 2 7 52),
    (⟨some 59,none,some 23,none,some 56⟩,.stop 2 7 60 9),
    (⟨some 59,none,some 23,none,some 55⟩,.stop 2 7 46 (-14)),
    (⟨some 59,none,some 23,none,some 64⟩,.stop 2 7 60 9),
    (⟨some 59,none,some 23,none,some 72⟩,.early 1 8 0 2 7 44),
    (⟨some 59,none,some 23,none,some 54⟩,.stop 2 7 62 9),
    (⟨some 59,none,some 23,none,some 63⟩,.stop 2 7 46 (-14)),
    (⟨some 59,none,some 23,none,some 71⟩,.stop 2 7 50 (-14))]))
  (.fork .l 22
  (.leaf [(⟨some 71,none,some 7,none,some 48⟩,.stop 2 2 48 7)])
  (.fork .l 23
  (.leaf [(⟨some 71,none,some 22,none,some 32⟩,.drift 2 2 6 true 12 1),
    (⟨some 71,none,some 22,none,some 46⟩,.drift 2 2 6 true 10 1),
    (⟨some 71,none,some 22,none,some 48⟩,.drift 2 2 6 true 13 1)])
  (.leaf [(⟨some 71,none,some 23,none,some 7⟩,.early 5 4 0 2 7 56),
    (⟨some 71,none,some 23,none,some 15⟩,.early 5 4 0 2 7 56),
    (⟨some 71,none,some 23,none,some 23⟩,.early 4 5 0 2 7 50),
    (⟨some 71,none,some 23,none,some 66⟩,.early 5 4 0 2 7 54)])))) (.leaf [(⟨some 13,none,some 8,some 23,some 45⟩,.drift 2 6 30 false 4 0),
    (⟨some 13,none,some 8,some 23,some 47⟩,.early 5 3 18 2 5 33),
    (⟨some 13,none,some 8,some 23,some 48⟩,.early 2 6 33 5 3 41),
    (⟨some 13,none,some 8,some 23,some 23⟩,.drift 2 2 3 false 112 4)]))

theorem midSet03p6OK : test .mid midSet03p6=true := by decide +kernel

def midSet03p7 : Tree :=
  (.fork .l 23
  (.fork .l 8
  (.fork .l 7
  (.fork .m 46
  (.fork .m 45
  (.leaf [(⟨some 23,none,some 5,some 43,some 51⟩,.stop 2 2 15 (-3))])
  (.leaf [(⟨some 23,none,some 5,some 45,some 51⟩,.drift 2 2 0 false 17 4)]))
  (.fork .m 52
  (.leaf [(⟨some 23,none,some 5,some 46,some 51⟩,.early 2 2 8 2 2 2)])
  (.leaf [(⟨some 23,none,some 5,some 52,some 51⟩,.early 2 2 10 2 2 2)])))
  (.fork .g 30
  (.fork .m 23
  (.leaf [(⟨some 23,none,some 7,some 17,some 30⟩,.stop 2 2 26 1),
    (⟨some 23,none,some 7,some 17,some 32⟩,.stop 2 2 24 1),
    (⟨some 23,none,some 7,some 17,some 39⟩,.stop 7 2 49 (-5)),
    (⟨some 23,none,some 7,some 17,some 46⟩,.stop 2 2 22 1),
    (⟨some 23,none,some 7,some 17,some 51⟩,.stop 2 2 28 1),
    (⟨some 23,none,some 7,some 17,some 72⟩,.early 5 2 37 7 2 53)])
  (.leaf [(⟨some 23,none,some 7,some 23,some 32⟩,.drift 2 2 20 false 13 0),
    (⟨some 23,none,some 7,some 23,some 46⟩,.drift 2 2 18 false 9 0)]))
  (.fork .g 32
  (.leaf [(⟨some 30,none,some 7,some 23,some 32⟩,.early 2 4 4 2 3 29),
    (⟨some 30,none,some 7,some 23,some 46⟩,.early 2 4 4 2 3 27),
    (⟨some 30,none,some 7,some 23,some 60⟩,.early 5 3 53 2 7 4)])
  (.leaf [(⟨some 32,none,some 7,some 23,some 32⟩,.early 2 4 4 2 3 27),
    (⟨some 32,none,some 7,some 23,some 46⟩,.early 2 4 4 2 3 25),
    (⟨some 32,none,some 7,some 23,some 60⟩,.early 5 3 53 2 7 4)]))))
  (.fork .l 22
  (.fork .l 17
  (.fork .g 30
  (.leaf [(⟨some 23,none,some 8,some 19,some 30⟩,.stop 2 2 45 3),
    (⟨some 23,none,some 8,some 19,some 32⟩,.stop 2 2 43 3),
    (⟨some 23,none,some 8,some 19,some 46⟩,.stop 2 2 41 3)])
  (.leaf [(⟨some 30,none,some 8,some 23,some 45⟩,.drift 2 3 20 false 4 0),
    (⟨some 30,none,some 8,some 23,some 48⟩,.early 2 6 29 5 3 37)]))
  (.fork .l 19
  (.leaf [(⟨some 23,none,some 17,some 43,some 2⟩,.early 5 2 63 6 4 0),
    (⟨some 23,none,some 17,some 43,some 24⟩,.early 5 2 51 7 3 0),
    (⟨some 23,none,some 17,some 43,some 28⟩,.early 5 2 55 6 4 0)])
  (.leaf [(⟨some 23,none,some 19,some 43,some 2⟩,.early 5 2 53 4 4 0),
    (⟨some 23,none,some 19,some 43,some 20⟩,.early 5 2 49 6 2 0),
    (⟨some 23,none,some 19,some 43,some 24⟩,.early 5 2 49 5 3 0),
    (⟨some 23,none,some 19,some 43,some 28⟩,.early 5 2 49 4 4 0),
    (⟨some 23,none,some 19,some 43,some 39⟩,.stop 5 2 46 (-6)),
    (⟨some 23,none,some 19,some 43,some 49⟩,.stop 2 2 16 4),
    (⟨some 23,none,some 19,some 43,some 50⟩,.stop 2 2 16 4),
    (⟨some 23,none,some 19,some 43,some 51⟩,.stop 2 2 13 (-5)),
    (⟨some 23,none,some 19,some 43,some 52⟩,.early 2 4 13 4 2 9),
    (⟨some 23,none,some 19,some 43,some 72⟩,.stop 2 2 82 (-8))])))
  (.fork .m 23
  (.fork .m 17
  (.leaf [(⟨some 23,none,some 22,some 5,some 47⟩,.drift 5 2 0 false 29 6),
    (⟨some 23,none,some 22,some 5,some 48⟩,.stop 2 4 55 7)])
  (.leaf [(⟨some 23,none,some 22,some 17,some 47⟩,.early 5 2 51 7 3 0),
    (⟨some 23,none,some 22,some 17,some 72⟩,.early 5 2 37 7 2 59)]))
  (.fork .g 23
  (.leaf [(⟨some 13,none,some 22,some 23,some 23⟩,.early 7 2 75 8 2 0),
    (⟨some 13,none,some 22,some 23,some 48⟩,.drift 2 6 30 false 3 0)])
  (.fork .g 30
  (.leaf [(⟨some 23,none,some 22,some 23,some 48⟩,.stop 2 4 53 7)])
  (.leaf [(⟨some 30,none,some 22,some 23,some 48⟩,.drift 2 3 20 false 3 0)]))))))
  (.fork .l 47
  (.fork .l 30
  (.fork .g 25
  (.fork .g 23
  (.leaf [(⟨some 13,none,some 23,some 43,some 35⟩,.early 5 2 53 6 2 0),
    (⟨some 13,none,some 23,some 43,some 62⟩,.early 5 2 51 6 2 0)])
  (.leaf [(⟨some 23,none,some 23,some 43,some 2⟩,.early 5 2 31 4 4 0)]))
  (.fork .g 30
  (.leaf [(⟨some 25,none,some 23,some 45,some 26⟩,.drift 5 2 16 false 1 0)])
  (.leaf [(⟨some 30,none,some 23,some 43,some 2⟩,.stop 2 3 24 (-1)),
    (⟨some 30,none,some 23,some 43,some 18⟩,.drift 5 2 0 false 34 6),
    (⟨some 30,none,some 23,some 43,some 23⟩,.early 2 6 60 2 8 0),
    (⟨some 30,none,some 23,some 43,some 33⟩,.stop 2 3 28 2),
    (⟨some 30,none,some 23,some 43,some 65⟩,.drift 5 2 0 false 36 6),
    (⟨some 30,none,some 23,some 43,some 70⟩,.drift 2 3 23 false 1 0)])))
  (.fork .l 32
  (.leaf [(⟨some 23,none,some 30,some 5,some 48⟩,.early 5 2 27 6 2 0)])
  (.fork .l 44
  (.fork .m 23
  (.leaf [(⟨some 23,none,some 32,some 5,some 47⟩,.early 2 4 18 2 4 2),
    (⟨some 23,none,some 32,some 5,some 48⟩,.early 5 2 25 6 2 0)])
  (.leaf [(⟨some 23,none,some 32,some 23,some 32⟩,.drift 2 2 0 false 34 4),
    (⟨some 23,none,some 32,some 23,some 46⟩,.drift 2 2 0 false 30 4)]))
  (.leaf [(⟨some 23,none,some 44,some 5,some 47⟩,.early 2 2 10 2 2 2)]))))
  (.fork .l 50
  (.fork .l 49
  (.fork .g 23
  (.leaf [(⟨some 13,none,some 47,some 23,some 33⟩,.stop 2 2 30 2)])
  (.fork .m 19
  (.leaf [(⟨some 23,none,some 47,some 5,some 47⟩,.stop 2 2 15 (-3)),
    (⟨some 23,none,some 47,some 5,some 48⟩,.drift 2 2 20 true 1 0)])
  (.leaf [(⟨some 23,none,some 47,some 19,some 30⟩,.stop 2 2 20 4),
    (⟨some 23,none,some 47,some 19,some 32⟩,.stop 2 2 18 4),
    (⟨some 23,none,some 47,some 19,some 45⟩,.stop 2 2 16 4),
    (⟨some 23,none,some 47,some 19,some 46⟩,.stop 2 2 16 4),
    (⟨some 23,none,some 47,some 19,some 47⟩,.stop 2 2 13 (-5)),
    (⟨some 23,none,some 47,some 19,some 48⟩,.early 2 4 13 4 2 9)])))
  (.fork .m 23
  (.leaf [(⟨some 23,none,some 49,some 5,some 47⟩,.drift 2 2 0 false 17 4)])
  (.leaf [(⟨some 23,none,some 49,some 23,some 47⟩,.drift 2 2 0 false 15 4)])))
  (.fork .m 23
  (.fork .l 58
  (.leaf [(⟨some 23,none,some 50,some 5,some 47⟩,.early 2 2 8 2 2 2)])
  (.leaf [(⟨some 23,none,some 58,some 5,some 47⟩,.stop 5 2 23 (-5))]))
  (.fork .g 30
  (.leaf [(⟨some 13,none,some 58,some 23,some 48⟩,.early 2 6 33 5 3 41),
    (⟨some 13,none,some 58,some 23,some 23⟩,.drift 2 2 3 false 94 4)])
  (.leaf [(⟨some 30,none,some 58,some 23,some 48⟩,.early 2 6 27 5 3 39)]))))))

theorem midSet03p7OK : test .mid midSet03p7=true := by decide +kernel

def midSet03 : Tree := (.both (.both (.both midSet03p0 midSet03p1) (.both midSet03p2 midSet03p3)) (.both (.both midSet03p4 midSet03p5) (.both midSet03p6 midSet03p7)))

theorem midSet03OK : test .mid midSet03=true :=
  (combine (combine (combine midSet03p0OK midSet03p1OK) (combine midSet03p2OK midSet03p3OK)) (combine (combine midSet03p4OK midSet03p5OK) (combine midSet03p6OK midSet03p7OK)))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.midSet03p0OK
#print axioms Goldbach18.Tree65.midSet03p1OK
#print axioms Goldbach18.Tree65.midSet03p2OK
#print axioms Goldbach18.Tree65.midSet03p3OK
#print axioms Goldbach18.Tree65.midSet03p4OK
#print axioms Goldbach18.Tree65.midSet03p5OK
#print axioms Goldbach18.Tree65.midSet03p6OK
#print axioms Goldbach18.Tree65.midSet03p7OK
#print axioms Goldbach18.Tree65.midSet03OK
