import Tree65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 RMask64

def midSet04p0 : Tree :=
  (.fork .g 36
  (.fork .m 43
  (.fork .g 34
  (.fork .l 22
  (.leaf [(⟨some 32,none,some 8,some 23,some 45⟩,.drift 2 3 18 false 4 0),
    (⟨some 32,none,some 8,some 23,some 48⟩,.early 2 6 27 5 3 35)])
  (.fork .l 58
  (.leaf [(⟨some 32,none,some 22,some 23,some 48⟩,.drift 2 3 18 false 3 0)])
  (.leaf [(⟨some 32,none,some 58,some 23,some 48⟩,.early 2 6 25 5 3 37)])))
  (.fork .l 47
  (.fork .l 22
  (.leaf [(⟨some 34,none,some 8,some 23,some 45⟩,.drift 2 6 26 false 4 0),
    (⟨some 34,none,some 8,some 23,some 47⟩,.early 5 3 15 2 5 30),
    (⟨some 34,none,some 8,some 23,some 48⟩,.early 2 6 29 5 3 37),
    (⟨some 34,none,some 8,some 23,some 23⟩,.drift 2 2 3 false 108 4)])
  (.leaf [(⟨some 34,none,some 22,some 23,some 23⟩,.early 7 2 71 8 2 0),
    (⟨some 34,none,some 22,some 23,some 48⟩,.drift 2 6 26 false 3 0)]))
  (.fork .l 58
  (.leaf [(⟨some 34,none,some 47,some 23,some 33⟩,.stop 2 2 26 2)])
  (.leaf [(⟨some 34,none,some 58,some 23,some 48⟩,.early 2 6 29 5 3 37),
    (⟨some 34,none,some 58,some 23,some 23⟩,.drift 2 2 3 false 90 4)]))))
  (.fork .m 45
  (.fork .g 34
  (.leaf [(⟨some 32,none,some 23,some 43,some 2⟩,.stop 2 3 22 (-1)),
    (⟨some 32,none,some 23,some 43,some 18⟩,.drift 5 2 0 false 32 6),
    (⟨some 32,none,some 23,some 43,some 23⟩,.early 2 6 58 2 8 0),
    (⟨some 32,none,some 23,some 43,some 33⟩,.stop 2 3 26 2),
    (⟨some 32,none,some 23,some 43,some 65⟩,.drift 5 2 0 false 34 6),
    (⟨some 32,none,some 23,some 43,some 70⟩,.drift 2 3 21 false 1 0)])
  (.leaf [(⟨some 34,none,some 23,some 43,some 35⟩,.early 5 2 49 6 2 0),
    (⟨some 34,none,some 23,some 43,some 62⟩,.early 5 2 47 6 2 0)]))
  (.fork .m 46
  (.leaf [(⟨some 34,none,some 23,some 45,some 27⟩,.stop 5 2 21 4)])
  (.fork .m 52
  (.leaf [(⟨some 34,none,some 23,some 46,some 27⟩,.stop 5 2 21 7)])
  (.leaf [(⟨some 34,none,some 23,some 52,some 27⟩,.stop 5 2 23 7)])))))
  (.fork .l 32
  (.fork .g 38
  (.fork .l 22
  (.leaf [(⟨some 36,none,some 8,some 23,some 45⟩,.drift 2 6 24 false 4 0),
    (⟨some 36,none,some 8,some 23,some 47⟩,.early 5 3 15 2 5 30),
    (⟨some 36,none,some 8,some 23,some 48⟩,.early 2 6 27 5 3 35),
    (⟨some 36,none,some 8,some 23,some 23⟩,.drift 2 2 3 false 106 4)])
  (.fork .l 23
  (.leaf [(⟨some 36,none,some 22,some 23,some 23⟩,.early 7 2 69 8 2 0),
    (⟨some 36,none,some 22,some 23,some 48⟩,.drift 2 6 24 false 3 0)])
  (.leaf [(⟨some 36,none,some 23,some 43,some 35⟩,.early 5 2 47 6 2 0),
    (⟨some 36,none,some 23,some 43,some 62⟩,.early 5 2 45 6 2 0)])))
  (.fork .l 8
  (.fork .g 40
  (.leaf [(⟨some 38,none,some 7,some 23,some 47⟩,.early 1 7 0 5 3 48),
    (⟨some 38,none,some 7,some 23,some 48⟩,.early 1 8 0 7 2 46),
    (⟨some 38,none,some 7,some 23,some 60⟩,.early 5 3 51 2 7 6)])
  (.leaf [(⟨some 40,none,some 7,some 23,some 48⟩,.early 1 8 0 7 2 48),
    (⟨some 40,none,some 7,some 23,some 60⟩,.early 5 3 51 2 7 6)]))
  (.fork .l 23
  (.leaf [(⟨some 38,none,some 8,some 23,some 45⟩,.early 2 6 67 5 6 0),
    (⟨some 38,none,some 8,some 23,some 47⟩,.early 5 3 15 2 5 26),
    (⟨some 38,none,some 8,some 23,some 48⟩,.early 2 6 4 5 3 18)])
  (.leaf [(⟨some 38,none,some 23,some 43,some 2⟩,.early 5 2 23 6 2 0),
    (⟨some 38,none,some 23,some 43,some 5⟩,.early 2 6 42 4 6 0),
    (⟨some 38,none,some 23,some 43,some 23⟩,.early 2 6 42 2 8 0),
    (⟨some 38,none,some 23,some 43,some 35⟩,.early 5 2 41 6 2 0),
    (⟨some 38,none,some 23,some 43,some 62⟩,.early 5 2 39 6 2 0),
    (⟨some 38,none,some 23,some 43,some 70⟩,.early 5 2 41 6 2 0)]))))
  (.fork .l 49
  (.fork .g 38
  (.leaf [(⟨some 36,none,some 47,some 23,some 33⟩,.stop 2 2 24 2)])
  (.fork .l 44
  (.leaf [(⟨some 38,none,some 32,some 23,some 32⟩,.early 2 6 70 8 6 0),
    (⟨some 38,none,some 32,some 23,some 46⟩,.early 2 6 66 8 6 0),
    (⟨some 38,none,some 32,some 23,some 60⟩,.early 5 3 55 2 7 36)])
  (.leaf [(⟨some 38,none,some 44,some 23,some 60⟩,.early 5 3 47 2 7 36)])))
  (.fork .l 58
  (.fork .l 50
  (.leaf [(⟨some 38,none,some 49,some 23,some 47⟩,.early 2 6 42 2 8 0)])
  (.leaf [(⟨some 38,none,some 50,some 23,some 60⟩,.early 5 3 45 2 7 36)]))
  (.fork .g 38
  (.leaf [(⟨some 36,none,some 58,some 23,some 48⟩,.early 2 6 27 5 3 35),
    (⟨some 36,none,some 58,some 23,some 23⟩,.drift 2 2 3 false 88 4)])
  (.leaf [(⟨some 38,none,some 58,some 23,some 45⟩,.drift 5 2 0 false 36 6),
    (⟨some 38,none,some 58,some 23,some 48⟩,.early 2 6 4 5 3 20)]))))))

theorem midSet04p0OK : test .mid midSet04p0=true := by decide +kernel

def midSet04p1 : Tree :=
  (.fork .g 45
  (.fork .l 32
  (.fork .g 44
  (.fork .l 23
  (.fork .l 22
  (.leaf [(⟨some 40,none,some 8,some 23,some 45⟩,.early 2 6 71 5 6 0),
    (⟨some 40,none,some 8,some 23,some 47⟩,.early 5 3 15 2 5 26),
    (⟨some 40,none,some 8,some 23,some 48⟩,.early 2 6 4 5 3 18)])
  (.leaf [(⟨some 40,none,some 22,some 23,some 48⟩,.early 5 3 28 2 5 33)]))
  (.fork .g 43
  (.leaf [(⟨some 40,none,some 23,some 43,some 2⟩,.early 5 2 25 6 2 0),
    (⟨some 40,none,some 23,some 43,some 23⟩,.early 2 6 44 2 8 0),
    (⟨some 40,none,some 23,some 43,some 35⟩,.early 5 2 43 6 2 0),
    (⟨some 40,none,some 23,some 43,some 62⟩,.early 5 2 41 6 2 0),
    (⟨some 40,none,some 23,some 43,some 70⟩,.early 5 2 43 6 2 0)])
  (.leaf [(⟨some 43,none,some 23,some 19,some 52⟩,.early 2 4 13 4 2 9)])))
  (.fork .l 23
  (.fork .l 22
  (.leaf [(⟨some 44,none,some 8,some 23,some 45⟩,.drift 2 2 10 false 4 0),
    (⟨some 44,none,some 8,some 23,some 48⟩,.early 2 6 4 5 3 18)])
  (.leaf [(⟨some 44,none,some 22,some 23,some 48⟩,.drift 2 2 10 false 3 0)]))
  (.fork .m 46
  (.leaf [(⟨some 44,none,some 23,some 43,some 2⟩,.stop 2 2 14 (-1)),
    (⟨some 44,none,some 23,some 43,some 26⟩,.drift 2 2 7 false 8 0),
    (⟨some 44,none,some 23,some 43,some 27⟩,.early 2 2 15 2 2 7),
    (⟨some 44,none,some 23,some 43,some 33⟩,.stop 2 2 18 2),
    (⟨some 44,none,some 23,some 43,some 35⟩,.stop 5 2 50 6),
    (⟨some 44,none,some 23,some 43,some 62⟩,.stop 5 2 46 6),
    (⟨some 44,none,some 23,some 43,some 70⟩,.drift 2 2 13 false 1 0)])
  (.fork .m 52
  (.leaf [(⟨some 44,none,some 23,some 46,some 27⟩,.drift 2 2 7 false 7 0)])
  (.leaf [(⟨some 44,none,some 23,some 52,some 27⟩,.drift 2 2 7 false 9 0)])))))
  (.fork .g 43
  (.fork .l 49
  (.fork .l 44
  (.leaf [(⟨some 40,none,some 32,some 23,some 32⟩,.early 2 6 74 8 6 0),
    (⟨some 40,none,some 32,some 23,some 46⟩,.early 2 6 70 8 6 0),
    (⟨some 40,none,some 32,some 23,some 60⟩,.early 5 3 57 2 7 38)])
  (.leaf [(⟨some 40,none,some 44,some 23,some 60⟩,.early 5 3 49 2 7 38)]))
  (.fork .l 50
  (.leaf [(⟨some 40,none,some 49,some 23,some 47⟩,.early 2 6 44 2 8 0)])
  (.fork .l 58
  (.leaf [(⟨some 40,none,some 50,some 23,some 60⟩,.early 5 3 47 2 7 38)])
  (.leaf [(⟨some 40,none,some 58,some 23,some 45⟩,.drift 5 2 0 false 38 6),
    (⟨some 40,none,some 58,some 23,some 48⟩,.early 2 6 4 5 3 20)]))))
  (.fork .g 44
  (.fork .l 47
  (.leaf [(⟨some 43,none,some 44,some 23,some 27⟩,.early 5 2 15 5 2 7)])
  (.fork .l 50
  (.leaf [(⟨some 43,none,some 47,some 23,some 10⟩,.early 2 2 26 2 2 0),
    (⟨some 43,none,some 47,some 23,some 12⟩,.early 2 2 28 2 2 0),
    (⟨some 43,none,some 47,some 23,some 18⟩,.drift 2 2 0 false 15 4),
    (⟨some 43,none,some 47,some 23,some 23⟩,.drift 2 2 0 false 17 4),
    (⟨some 43,none,some 47,some 23,some 26⟩,.early 2 2 30 2 2 0),
    (⟨some 43,none,some 47,some 23,some 35⟩,.early 2 2 28 2 2 0),
    (⟨some 43,none,some 47,some 23,some 62⟩,.early 2 2 26 2 2 0),
    (⟨some 43,none,some 47,some 23,some 65⟩,.drift 2 2 0 false 17 4),
    (⟨some 43,none,some 47,some 23,some 70⟩,.early 2 2 28 2 2 0)])
  (.leaf [(⟨some 43,none,some 50,some 23,some 27⟩,.early 2 2 15 2 2 9)])))
  (.fork .l 58
  (.leaf [(⟨some 44,none,some 32,some 23,some 32⟩,.drift 2 2 0 false 21 4),
    (⟨some 44,none,some 32,some 23,some 46⟩,.drift 2 2 0 false 19 4)])
  (.leaf [(⟨some 44,none,some 58,some 23,some 48⟩,.early 2 6 4 5 3 20)])))))
  (.fork .g 46
  (.fork .l 44
  (.fork .l 22
  (.leaf [(⟨some 45,none,some 5,some 23,some 48⟩,.drift 5 2 18 false 7 0)])
  (.fork .l 23
  (.leaf [(⟨some 45,none,some 22,some 23,some 27⟩,.stop 5 2 26 (-4)),
    (⟨some 45,none,some 22,some 23,some 48⟩,.early 5 2 29 4 2 0)])
  (.leaf [(⟨some 45,none,some 23,some 19,some 52⟩,.stop 2 2 24 3)])))
  (.fork .l 47
  (.leaf [(⟨some 45,none,some 44,some 23,some 60⟩,.stop 2 2 30 (-4))])
  (.fork .l 50
  (.leaf [(⟨some 45,none,some 47,some 23,some 26⟩,.drift 2 2 7 false 7 1),
    (⟨some 45,none,some 47,some 23,some 33⟩,.stop 2 2 16 2),
    (⟨some 45,none,some 47,some 23,some 35⟩,.stop 2 2 16 3),
    (⟨some 45,none,some 47,some 23,some 62⟩,.stop 2 2 14 3),
    (⟨some 45,none,some 47,some 23,some 70⟩,.drift 2 2 11 false 1 0)])
  (.leaf [(⟨some 45,none,some 50,some 23,some 27⟩,.drift 2 2 7 false 5 0),
    (⟨some 45,none,some 50,some 23,some 60⟩,.stop 2 2 28 (-4))]))))
  (.fork .l 23
  (.fork .l 8
  (.fork .g 47
  (.leaf [(⟨some 46,none,some 5,some 23,some 48⟩,.drift 5 2 18 false 7 0)])
  (.leaf [(⟨some 47,none,some 7,some 23,some 2⟩,.stop 5 2 49 (-9)),
    (⟨some 47,none,some 7,some 23,some 17⟩,.drift 2 2 0 false 26 4),
    (⟨some 47,none,some 7,some 23,some 27⟩,.early 3 2 4 2 2 24),
    (⟨some 47,none,some 7,some 23,some 28⟩,.stop 5 2 45 (-9)),
    (⟨some 47,none,some 7,some 23,some 32⟩,.drift 2 2 20 false 15 0),
    (⟨some 47,none,some 7,some 23,some 46⟩,.drift 2 2 18 false 11 0),
    (⟨some 47,none,some 7,some 23,some 48⟩,.early 2 3 34 2 3 0)]))
  (.fork .l 22
  (.leaf [(⟨some 47,none,some 8,some 23,some 45⟩,.drift 2 2 0 false 33 4)])
  (.leaf [(⟨some 47,none,some 22,some 23,some 2⟩,.early 2 4 41 5 2 27),
    (⟨some 47,none,some 22,some 23,some 5⟩,.drift 5 2 0 false 29 6),
    (⟨some 47,none,some 22,some 23,some 17⟩,.early 2 4 30 4 4 0),
    (⟨some 47,none,some 22,some 23,some 27⟩,.early 3 3 4 2 3 28),
    (⟨some 47,none,some 22,some 23,some 28⟩,.early 2 4 31 5 2 23),
    (⟨some 47,none,some 22,some 23,some 48⟩,.stop 5 3 57 4)])))
  (.fork .l 44
  (.fork .m 43
  (.fork .m 17
  (.leaf [(⟨some 46,none,some 23,some 5,some 68⟩,.stop 5 2 23 7)])
  (.fork .m 19
  (.leaf [(⟨some 46,none,some 23,some 17,some 68⟩,.stop 5 2 30 5)])
  (.leaf [(⟨some 46,none,some 23,some 19,some 28⟩,.stop 7 2 26 8),
    (⟨some 46,none,some 23,some 19,some 68⟩,.stop 5 2 43 7)])))
  (.fork .m 46
  (.leaf [(⟨some 46,none,some 23,some 43,some 28⟩,.drift 2 2 6 false 7 0)])
  (.fork .m 52
  (.leaf [(⟨some 46,none,some 23,some 46,some 28⟩,.drift 2 2 7 false 6 1)])
  (.leaf [(⟨some 46,none,some 23,some 52,some 28⟩,.drift 2 2 5 false 8 0)]))))
  (.fork .l 47
  (.leaf [(⟨some 46,none,some 44,some 23,some 27⟩,.drift 2 2 7 false 7 1)])
  (.fork .l 50
  (.leaf [(⟨some 46,none,some 47,some 23,some 26⟩,.drift 2 2 7 false 6 1),
    (⟨some 46,none,some 47,some 23,some 27⟩,.early 2 2 13 2 2 7),
    (⟨some 46,none,some 47,some 23,some 33⟩,.stop 2 2 16 2),
    (⟨some 46,none,some 47,some 23,some 70⟩,.drift 2 2 11 false 1 0)])
  (.leaf [(⟨some 46,none,some 50,some 23,some 27⟩,.drift 2 2 7 false 5 0)])))))))

theorem midSet04p1OK : test .mid midSet04p1=true := by decide +kernel

def midSet04p2 : Tree :=
  (.fork .g 49
  (.fork .l 30
  (.fork .m 43
  (.fork .m 23
  (.leaf [(⟨some 47,none,some 23,some 17,some 2⟩,.stop 2 2 18 (-3)),
    (⟨some 47,none,some 23,some 17,some 6⟩,.stop 2 2 24 (-3)),
    (⟨some 47,none,some 23,some 17,some 7⟩,.drift 2 2 0 false 26 4),
    (⟨some 47,none,some 23,some 17,some 10⟩,.stop 2 2 41 3),
    (⟨some 47,none,some 23,some 17,some 12⟩,.stop 2 2 43 3),
    (⟨some 47,none,some 23,some 17,some 13⟩,.stop 2 2 24 (-3)),
    (⟨some 47,none,some 23,some 17,some 15⟩,.drift 2 2 0 false 26 4),
    (⟨some 47,none,some 23,some 17,some 18⟩,.early 2 4 30 5 3 0),
    (⟨some 47,none,some 23,some 17,some 19⟩,.early 3 2 4 2 2 19),
    (⟨some 47,none,some 23,some 17,some 26⟩,.drift 2 2 3 false 15 1),
    (⟨some 47,none,some 23,some 17,some 35⟩,.stop 2 2 22 (-5)),
    (⟨some 47,none,some 23,some 17,some 36⟩,.early 4 2 5 2 3 18),
    (⟨some 47,none,some 23,some 17,some 38⟩,.early 4 2 7 2 3 18),
    (⟨some 47,none,some 23,some 17,some 54⟩,.stop 2 2 20 (-5)),
    (⟨some 47,none,some 23,some 17,some 55⟩,.stop 5 2 24 (-7)),
    (⟨some 47,none,some 23,some 17,some 56⟩,.stop 5 2 24 (-7)),
    (⟨some 47,none,some 23,some 17,some 62⟩,.stop 2 2 20 (-5)),
    (⟨some 47,none,some 23,some 17,some 63⟩,.stop 5 2 24 (-7)),
    (⟨some 47,none,some 23,some 17,some 64⟩,.stop 5 2 24 (-7)),
    (⟨some 47,none,some 23,some 17,some 65⟩,.drift 2 2 0 false 24 4),
    (⟨some 47,none,some 23,some 17,some 66⟩,.drift 2 2 0 false 24 4),
    (⟨some 47,none,some 23,some 17,some 68⟩,.drift 2 2 0 false 37 4),
    (⟨some 47,none,some 23,some 17,some 70⟩,.early 4 2 10 2 3 23),
    (⟨some 47,none,some 23,some 17,some 71⟩,.stop 2 2 31 (-8))])
  (.leaf [(⟨some 47,none,some 23,some 23,some 2⟩,.stop 5 2 25 (-5)),
    (⟨some 47,none,some 23,some 23,some 27⟩,.early 2 6 21 5 3 19),
    (⟨some 47,none,some 23,some 23,some 28⟩,.early 2 6 3 2 3 56)]))
  (.fork .m 46
  (.leaf [(⟨some 47,none,some 23,some 43,some 2⟩,.stop 5 2 29 (-5)),
    (⟨some 47,none,some 23,some 43,some 10⟩,.early 2 2 26 2 2 0),
    (⟨some 47,none,some 23,some 43,some 12⟩,.early 2 2 28 2 2 0),
    (⟨some 47,none,some 23,some 43,some 18⟩,.drift 2 2 0 false 15 4),
    (⟨some 47,none,some 23,some 43,some 23⟩,.drift 2 2 0 false 17 4),
    (⟨some 47,none,some 23,some 43,some 26⟩,.early 2 2 30 2 2 0),
    (⟨some 47,none,some 23,some 43,some 27⟩,.early 2 6 28 5 3 22),
    (⟨some 47,none,some 23,some 43,some 28⟩,.early 2 6 3 2 3 68),
    (⟨some 47,none,some 23,some 43,some 35⟩,.early 2 2 28 2 2 0),
    (⟨some 47,none,some 23,some 43,some 62⟩,.early 2 2 26 2 2 0),
    (⟨some 47,none,some 23,some 43,some 65⟩,.drift 2 2 0 false 17 4),
    (⟨some 47,none,some 23,some 43,some 70⟩,.early 2 2 28 2 2 0)])
  (.fork .m 52
  (.leaf [(⟨some 47,none,some 23,some 46,some 27⟩,.early 2 2 15 2 2 9),
    (⟨some 47,none,some 23,some 46,some 28⟩,.drift 2 2 9 false 8 2)])
  (.leaf [(⟨some 47,none,some 23,some 52,some 27⟩,.early 2 2 17 2 2 9),
    (⟨some 47,none,some 23,some 52,some 28⟩,.drift 2 2 9 false 12 0)]))))
  (.fork .l 44
  (.fork .l 32
  (.leaf [(⟨some 47,none,some 30,some 23,some 28⟩,.drift 5 2 8 false 31 2)])
  (.leaf [(⟨some 47,none,some 32,some 23,some 5⟩,.early 2 4 20 2 4 4),
    (⟨some 47,none,some 32,some 23,some 17⟩,.early 2 4 30 5 3 0),
    (⟨some 47,none,some 32,some 23,some 27⟩,.early 2 6 14 5 3 28),
    (⟨some 47,none,some 32,some 23,some 28⟩,.early 2 6 14 5 3 28),
    (⟨some 47,none,some 32,some 23,some 32⟩,.drift 2 2 0 false 36 4),
    (⟨some 47,none,some 32,some 23,some 46⟩,.drift 2 2 0 false 32 4)]))
  (.fork .l 49
  (.leaf [(⟨some 47,none,some 44,some 23,some 5⟩,.early 2 2 12 2 2 4),
    (⟨some 47,none,some 44,some 23,some 27⟩,.early 2 6 14 5 3 20),
    (⟨some 47,none,some 44,some 23,some 28⟩,.early 2 6 14 5 3 20)])
  (.fork .l 50
  (.leaf [(⟨some 47,none,some 49,some 23,some 5⟩,.drift 2 2 0 false 19 4),
    (⟨some 47,none,some 49,some 23,some 27⟩,.early 3 2 4 2 2 24),
    (⟨some 47,none,some 49,some 23,some 28⟩,.early 5 2 29 4 4 0),
    (⟨some 47,none,some 49,some 23,some 47⟩,.drift 2 2 0 false 17 4)])
  (.leaf [(⟨some 47,none,some 50,some 23,some 5⟩,.early 2 2 11 2 2 5)])))))
  (.fork .g 50
  (.fork .l 23
  (.fork .l 17
  (.leaf [(⟨some 49,none,some 8,some 23,some 45⟩,.drift 2 2 8 false 4 0),
    (⟨some 49,none,some 8,some 23,some 48⟩,.early 3 2 2 2 2 11)])
  (.fork .l 22
  (.leaf [(⟨some 49,none,some 17,some 23,some 48⟩,.stop 2 2 15 1)])
  (.leaf [(⟨some 49,none,some 22,some 23,some 48⟩,.drift 2 2 8 false 3 0)])))
  (.fork .l 32
  (.fork .m 46
  (.leaf [(⟨some 49,none,some 23,some 43,some 2⟩,.stop 2 2 12 (-1)),
    (⟨some 49,none,some 23,some 43,some 33⟩,.stop 2 2 16 2),
    (⟨some 49,none,some 23,some 43,some 35⟩,.stop 2 2 16 3),
    (⟨some 49,none,some 23,some 43,some 62⟩,.stop 2 2 14 3),
    (⟨some 49,none,some 23,some 43,some 70⟩,.drift 2 2 11 false 1 0)])
  (.fork .m 52
  (.leaf [(⟨some 49,none,some 23,some 46,some 27⟩,.drift 2 2 7 false 5 0)])
  (.leaf [(⟨some 49,none,some 23,some 52,some 27⟩,.drift 2 2 4 false 12 0)])))
  (.fork .l 58
  (.leaf [(⟨some 49,none,some 32,some 23,some 32⟩,.drift 2 2 0 false 19 3),
    (⟨some 49,none,some 32,some 23,some 46⟩,.drift 2 2 0 false 17 3)])
  (.leaf [(⟨some 49,none,some 58,some 23,some 48⟩,.early 2 2 11 3 2 0)]))))
  (.fork .l 23
  (.fork .l 17
  (.fork .g 53
  (.leaf [(⟨some 50,none,some 8,some 23,some 45⟩,.drift 2 2 8 false 4 0),
    (⟨some 50,none,some 8,some 23,some 48⟩,.early 2 6 4 5 3 18)])
  (.leaf [(⟨some 53,none,some 7,some 23,some 19⟩,.stop 7 2 40 (-8)),
    (⟨some 53,none,some 7,some 23,some 32⟩,.stop 5 2 42 (-3)),
    (⟨some 53,none,some 7,some 23,some 46⟩,.stop 5 2 36 (-3)),
    (⟨some 53,none,some 7,some 23,some 47⟩,.stop 2 5 31 (-9)),
    (⟨some 53,none,some 7,some 23,some 48⟩,.stop 2 5 56 7),
    (⟨some 53,none,some 7,some 23,some 60⟩,.early 5 3 6 2 5 42)]))
  (.fork .l 22
  (.leaf [(⟨some 50,none,some 17,some 23,some 48⟩,.stop 2 2 15 1)])
  (.leaf [(⟨some 50,none,some 22,some 23,some 48⟩,.drift 2 2 8 false 3 0)])))
  (.fork .g 52
  (.fork .l 32
  (.leaf [(⟨some 50,none,some 23,some 43,some 2⟩,.stop 2 2 12 (-1)),
    (⟨some 50,none,some 23,some 43,some 26⟩,.drift 2 2 7 false 6 1),
    (⟨some 50,none,some 23,some 43,some 27⟩,.early 2 2 13 2 2 7),
    (⟨some 50,none,some 23,some 43,some 33⟩,.stop 2 2 16 2),
    (⟨some 50,none,some 23,some 43,some 70⟩,.drift 2 2 11 false 1 0)])
  (.fork .l 58
  (.leaf [(⟨some 50,none,some 32,some 23,some 32⟩,.drift 2 2 0 false 19 3),
    (⟨some 50,none,some 32,some 23,some 46⟩,.drift 2 2 0 false 17 3)])
  (.leaf [(⟨some 50,none,some 58,some 23,some 48⟩,.early 2 6 4 5 3 20)])))
  (.fork .m 43
  (.leaf [(⟨some 52,none,some 23,some 19,some 28⟩,.stop 7 2 28 8),
    (⟨some 52,none,some 23,some 19,some 35⟩,.stop 5 2 44 6),
    (⟨some 52,none,some 23,some 19,some 52⟩,.stop 5 2 54 6),
    (⟨some 52,none,some 23,some 19,some 54⟩,.stop 5 2 42 6),
    (⟨some 52,none,some 23,some 19,some 55⟩,.early 5 2 41 4 2 0),
    (⟨some 52,none,some 23,some 19,some 62⟩,.stop 5 2 42 6),
    (⟨some 52,none,some 23,some 19,some 63⟩,.early 5 2 41 4 2 0),
    (⟨some 52,none,some 23,some 19,some 68⟩,.stop 5 2 45 7),
    (⟨some 52,none,some 23,some 19,some 71⟩,.early 5 2 45 4 2 0)])
  (.leaf [(⟨some 52,none,some 23,some 43,some 28⟩,.drift 2 2 8 false 9 1),
    (⟨some 52,none,some 23,some 43,some 35⟩,.stop 5 2 48 6),
    (⟨some 52,none,some 23,some 43,some 62⟩,.stop 5 2 44 6)]))))))

theorem midSet04p2OK : test .mid midSet04p2=true := by decide +kernel

def midSet04p3 : Tree :=
  (.fork .l 23
  (.fork .g 59
  (.fork .l 22
  (.leaf [(⟨some 53,none,some 8,some 23,some 45⟩,.stop 5 2 44 (-5)),
    (⟨some 53,none,some 8,some 23,some 47⟩,.stop 5 4 54 4),
    (⟨some 53,none,some 8,some 23,some 48⟩,.early 1 12 0 2 11 66)])
  (.leaf [(⟨some 53,none,some 22,some 23,some 48⟩,.stop 5 4 51 5)]))
  (.fork .l 7
  (.leaf [(⟨some 59,none,some 5,some 23,some 48⟩,.stop 5 2 16 (-6))])
  (.leaf [(⟨some 59,none,some 7,some 22,some 17⟩,.stop 7 2 54 (-6)),
    (⟨some 59,none,some 7,some 22,some 2⟩,.stop 2 7 70 9),
    (⟨some 59,none,some 7,some 22,some 5⟩,.stop 7 2 43 (-7)),
    (⟨some 59,none,some 7,some 22,some 7⟩,.early 5 4 0 2 7 60),
    (⟨some 59,none,some 7,some 22,some 10⟩,.stop 2 7 54 6),
    (⟨some 59,none,some 7,some 22,some 12⟩,.stop 2 7 56 6),
    (⟨some 59,none,some 7,some 22,some 13⟩,.early 6 3 0 2 7 64),
    (⟨some 59,none,some 7,some 22,some 15⟩,.early 5 4 0 2 7 60),
    (⟨some 59,none,some 7,some 22,some 18⟩,.stop 7 2 34 (-5)),
    (⟨some 59,none,some 7,some 22,some 23⟩,.early 4 5 0 2 7 54),
    (⟨some 59,none,some 7,some 22,some 26⟩,.stop 2 7 58 6),
    (⟨some 59,none,some 7,some 22,some 27⟩,.stop 2 7 54 (-14)),
    (⟨some 59,none,some 7,some 22,some 28⟩,.stop 2 7 68 9),
    (⟨some 59,none,some 7,some 22,some 34⟩,.early 6 3 0 2 7 60),
    (⟨some 59,none,some 7,some 22,some 35⟩,.stop 2 7 56 6),
    (⟨some 59,none,some 7,some 22,some 36⟩,.early 6 3 0 2 7 58),
    (⟨some 59,none,some 7,some 22,some 38⟩,.early 6 3 0 2 7 56),
    (⟨some 59,none,some 7,some 22,some 40⟩,.early 1 8 0 2 7 48),
    (⟨some 59,none,some 7,some 22,some 48⟩,.stop 2 7 64 6),
    (⟨some 59,none,some 7,some 22,some 54⟩,.stop 2 7 70 9),
    (⟨some 59,none,some 7,some 22,some 55⟩,.stop 2 7 54 (-14)),
    (⟨some 59,none,some 7,some 22,some 56⟩,.stop 2 7 68 9),
    (⟨some 59,none,some 7,some 22,some 62⟩,.stop 2 7 54 6),
    (⟨some 59,none,some 7,some 22,some 63⟩,.stop 2 7 54 (-14)),
    (⟨some 59,none,some 7,some 22,some 64⟩,.stop 2 7 68 9),
    (⟨some 59,none,some 7,some 22,some 65⟩,.stop 7 2 36 (-5)),
    (⟨some 59,none,some 7,some 22,some 66⟩,.early 5 4 0 2 7 58),
    (⟨some 59,none,some 7,some 22,some 68⟩,.early 5 4 0 2 7 56),
    (⟨some 59,none,some 7,some 22,some 70⟩,.stop 2 7 56 6),
    (⟨some 59,none,some 7,some 22,some 71⟩,.stop 2 7 58 (-14)),
    (⟨some 59,none,some 7,some 22,some 72⟩,.early 1 8 0 2 7 52)])))
  (.fork .l 49
  (.fork .l 32
  (.leaf [(⟨some 53,none,some 23,some 43,some 2⟩,.stop 5 2 20 (-6)),
    (⟨some 53,none,some 23,some 43,some 35⟩,.stop 5 2 46 (-6)),
    (⟨some 53,none,some 23,some 43,some 62⟩,.stop 5 2 44 (-6)),
    (⟨some 53,none,some 23,some 43,some 70⟩,.stop 5 2 46 (-6))])
  (.leaf [(⟨some 53,none,some 32,some 23,some 60⟩,.early 5 2 160 8 4 0)]))
  (.fork .l 58
  (.leaf [(⟨some 53,none,some 49,some 23,some 47⟩,.early 4 3 0 2 5 46)])
  (.leaf [(⟨some 53,none,some 58,some 23,some 45⟩,.stop 5 2 34 (-5)),
    (⟨some 53,none,some 58,some 23,some 48⟩,.early 1 12 0 2 11 68)]))))

theorem midSet04p3OK : test .mid midSet04p3=true := by decide +kernel

def midSet04p4 : Tree :=
  (.fork .m 25
  (.fork .l 22
  (.fork .l 8
  (.leaf [(⟨some 59,none,some 7,some 23,some 47⟩,.stop 2 5 27 (-9)),
    (⟨some 59,none,some 7,some 23,some 32⟩,.stop 5 2 40 (-3)),
    (⟨some 59,none,some 7,some 23,some 46⟩,.stop 5 2 34 (-3)),
    (⟨some 59,none,some 7,some 23,some 48⟩,.stop 2 5 52 7),
    (⟨some 59,none,some 7,some 23,some 29⟩,.stop 2 7 58 8),
    (⟨some 59,none,some 7,some 23,some 36⟩,.stop 2 7 58 8),
    (⟨some 59,none,some 7,some 23,some 37⟩,.stop 2 7 56 8),
    (⟨some 59,none,some 7,some 23,some 38⟩,.stop 2 7 56 8),
    (⟨some 59,none,some 7,some 23,some 66⟩,.stop 2 7 60 7),
    (⟨some 59,none,some 7,some 23,some 68⟩,.stop 2 7 58 7),
    (⟨some 59,none,some 7,some 23,some 7⟩,.stop 2 7 62 7),
    (⟨some 59,none,some 7,some 23,some 15⟩,.stop 2 7 62 7),
    (⟨some 59,none,some 7,some 23,some 34⟩,.stop 2 7 60 8),
    (⟨some 59,none,some 7,some 23,some 60⟩,.early 5 3 6 2 5 40),
    (⟨some 59,none,some 7,some 23,some 19⟩,.stop 7 2 38 (-8)),
    (⟨some 59,none,some 7,some 23,some 51⟩,.stop 7 3 76 3)])
  (.leaf [(⟨some 59,none,some 8,some 23,some 47⟩,.stop 5 2 52 7),
    (⟨some 59,none,some 8,some 23,some 45⟩,.stop 5 2 42 (-5)),
    (⟨some 59,none,some 8,some 23,some 48⟩,.early 1 12 0 2 11 64)]))
  (.fork .l 23
  (.leaf [(⟨some 59,none,some 22,some 23,some 48⟩,.stop 5 2 49 8),
    (⟨some 59,none,some 22,some 23,some 29⟩,.stop 2 7 64 8),
    (⟨some 59,none,some 22,some 23,some 36⟩,.stop 2 7 64 8),
    (⟨some 59,none,some 22,some 23,some 37⟩,.stop 2 7 62 8),
    (⟨some 59,none,some 22,some 23,some 38⟩,.stop 2 7 62 8),
    (⟨some 59,none,some 22,some 23,some 66⟩,.stop 2 7 66 7),
    (⟨some 59,none,some 22,some 23,some 68⟩,.stop 2 7 64 7),
    (⟨some 59,none,some 22,some 23,some 7⟩,.stop 2 7 68 7),
    (⟨some 59,none,some 22,some 23,some 13⟩,.stop 2 7 70 8),
    (⟨some 59,none,some 22,some 23,some 15⟩,.stop 2 7 68 7),
    (⟨some 59,none,some 22,some 23,some 34⟩,.stop 2 7 66 8)])
  (.leaf [(⟨some 59,none,some 23,some 8,some 52⟩,.early 1 8 0 2 7 48),
    (⟨some 59,none,some 23,some 8,some 49⟩,.stop 7 2 46 (-5))])))
  (.fork .l 23
  (.fork .m 52
  (.leaf [(⟨some 59,none,some 22,some 46,some 27⟩,.early 7 2 35 6 2 0),
    (⟨some 59,none,some 22,some 46,some 53⟩,.early 2 25 397 27 2 0)])
  (.leaf [(⟨some 59,none,some 22,some 52,some 27⟩,.early 7 2 37 6 2 0),
    (⟨some 59,none,some 22,some 52,some 53⟩,.early 2 25 401 27 2 0)]))
  (.fork .m 32
  (.leaf [(⟨some 59,none,some 23,some 25,some 49⟩,.stop 7 2 38 2)])
  (.leaf [(⟨some 59,none,some 23,some 32,some 51⟩,.early 1 8 0 2 7 48)]))))

theorem midSet04p4OK : test .mid midSet04p4=true := by decide +kernel

def midSet04p5 : Tree :=
  (.both (.fork .l 30
  (.fork .m 45
  (.fork .l 23
  (.fork .l 22
  (.leaf [(⟨some 71,none,some 7,some 23,some 17⟩,.stop 5 2 45 2)])
  (.leaf [(⟨some 71,none,some 22,some 23,some 17⟩,.stop 7 2 56 (-6))]))
  (.fork .g 71
  (.leaf [(⟨some 59,none,some 25,some 23,some 60⟩,.early 2 6 0 5 3 34)])
  (.leaf [(⟨some 71,none,some 23,some 43,some 18⟩,.stop 5 2 34 (-7)),
    (⟨some 71,none,some 23,some 43,some 70⟩,.stop 5 2 48 (-6))])))
  (.fork .m 52
  (.fork .m 46
  (.leaf [(⟨some 59,none,some 23,some 45,some 51⟩,.early 4 5 0 2 7 48),
    (⟨some 59,none,some 23,some 45,some 39⟩,.stop 5 2 30 (-6))])
  (.leaf [(⟨some 59,none,some 23,some 46,some 6⟩,.early 3 4 2 2 5 20),
    (⟨some 59,none,some 23,some 46,some 31⟩,.early 3 4 4 2 5 20)]))
  (.fork .m 58
  (.leaf [(⟨some 59,none,some 23,some 52,some 6⟩,.early 3 4 2 2 5 22),
    (⟨some 59,none,some 23,some 52,some 31⟩,.early 3 4 4 2 5 22)])
  (.leaf [(⟨some 59,none,some 23,some 58,some 52⟩,.early 1 8 0 2 7 50),
    (⟨some 59,none,some 23,some 58,some 49⟩,.stop 7 2 36 (-5)),
    (⟨some 59,none,some 23,some 58,some 51⟩,.stop 2 7 37 (-13))]))))
  (.fork .l 49
  (.fork .l 44
  (.fork .l 32
  (.leaf [(⟨some 59,none,some 30,some 23,some 66⟩,.early 2 7 45 3 7 0),
    (⟨some 59,none,some 30,some 23,some 7⟩,.early 2 7 47 3 7 0),
    (⟨some 59,none,some 30,some 23,some 13⟩,.early 2 7 49 4 6 0),
    (⟨some 59,none,some 30,some 23,some 15⟩,.early 2 7 47 3 7 0)])
  (.leaf [(⟨some 59,none,some 32,some 23,some 66⟩,.early 2 7 43 3 7 0),
    (⟨some 59,none,some 32,some 23,some 7⟩,.early 2 7 45 3 7 0),
    (⟨some 59,none,some 32,some 23,some 13⟩,.early 2 7 47 4 6 0),
    (⟨some 59,none,some 32,some 23,some 15⟩,.early 2 7 45 3 7 0),
    (⟨some 59,none,some 32,some 23,some 32⟩,.stop 7 2 81 9),
    (⟨some 59,none,some 32,some 23,some 46⟩,.stop 7 2 79 9),
    (⟨some 59,none,some 32,some 23,some 60⟩,.early 5 2 158 8 4 0)]))
  (.fork .l 47
  (.leaf [(⟨some 59,none,some 44,some 23,some 66⟩,.early 2 7 35 3 7 0),
    (⟨some 59,none,some 44,some 23,some 7⟩,.early 2 7 37 3 7 0),
    (⟨some 59,none,some 44,some 23,some 13⟩,.early 2 7 39 4 6 0),
    (⟨some 59,none,some 44,some 23,some 15⟩,.early 2 7 37 3 7 0)])
  (.leaf [(⟨some 59,none,some 47,some 23,some 5⟩,.stop 7 2 37 (-7)),
    (⟨some 59,none,some 47,some 23,some 36⟩,.early 6 3 0 2 7 52),
    (⟨some 59,none,some 47,some 23,some 38⟩,.early 6 3 0 2 7 50),
    (⟨some 59,none,some 47,some 23,some 66⟩,.early 5 4 0 2 7 52),
    (⟨some 59,none,some 47,some 23,some 68⟩,.early 5 4 0 2 7 50),
    (⟨some 59,none,some 47,some 23,some 7⟩,.early 5 4 0 2 7 54),
    (⟨some 59,none,some 47,some 23,some 13⟩,.early 6 3 0 2 7 58),
    (⟨some 59,none,some 47,some 23,some 15⟩,.early 5 4 0 2 7 54),
    (⟨some 59,none,some 47,some 23,some 34⟩,.early 6 3 0 2 7 54)])))
  (.fork .l 50
  (.fork .g 71
  (.leaf [(⟨some 59,none,some 49,some 23,some 47⟩,.early 4 3 0 2 5 44)])
  (.leaf [(⟨some 71,none,some 49,some 23,some 47⟩,.early 4 3 0 2 5 48)]))
  (.fork .l 58
  (.leaf [(⟨some 59,none,some 50,some 23,some 66⟩,.early 2 7 33 3 7 0),
    (⟨some 59,none,some 50,some 23,some 7⟩,.early 2 7 35 3 7 0),
    (⟨some 59,none,some 50,some 23,some 13⟩,.early 2 7 37 4 6 0),
    (⟨some 59,none,some 50,some 23,some 15⟩,.early 2 7 35 3 7 0)])
  (.fork .l 71
  (.leaf [(⟨some 59,none,some 58,some 23,some 45⟩,.stop 5 2 32 (-5)),
    (⟨some 59,none,some 58,some 23,some 48⟩,.early 1 12 0 2 11 66)])
  (.leaf [(⟨some 59,none,some 71,some 23,some 47⟩,.stop 2 5 21 (-11)),
    (⟨some 59,none,some 71,some 23,some 48⟩,.stop 2 5 21 (-11))])))))) (.fork .g 59
  (.leaf [(⟨some 23,some 64,none,none,some 19⟩,.drift 2 2 0 false 27 4),
    (⟨some 23,some 64,none,none,some 25⟩,.stop 2 2 18 (-6)),
    (⟨some 23,some 64,none,none,some 29⟩,.stop 2 2 28 (-7)),
    (⟨some 23,some 64,none,none,some 33⟩,.drift 2 2 0 false 27 4),
    (⟨some 23,some 64,none,none,some 37⟩,.stop 2 2 26 (-7)),
    (⟨some 23,some 64,none,none,some 41⟩,.drift 2 2 0 false 25 4),
    (⟨some 23,some 64,none,none,some 42⟩,.early 4 2 10 2 3 11),
    (⟨some 23,some 64,none,none,some 43⟩,.early 1 3 0 2 2 24)])
  (.leaf [(⟨some 59,some 71,none,none,some 18⟩,.early 2 5 4 3 3 49),
    (⟨some 59,some 71,none,none,some 23⟩,.early 3 3 37 2 3 14),
    (⟨some 59,some 71,none,none,some 25⟩,.early 2 3 11 2 2 7),
    (⟨some 59,some 71,none,none,some 27⟩,.stop 2 3 68 8),
    (⟨some 59,some 71,none,none,some 29⟩,.early 2 3 20 2 2 4),
    (⟨some 59,some 71,none,none,some 36⟩,.early 2 4 9 2 3 11),
    (⟨some 59,some 71,none,none,some 38⟩,.early 2 4 11 2 3 11),
    (⟨some 59,some 71,none,none,some 40⟩,.stop 2 3 40 5),
    (⟨some 59,some 71,none,none,some 43⟩,.drift 2 3 9 true 2 0),
    (⟨some 59,some 71,none,none,some 44⟩,.drift 2 3 9 true 2 0),
    (⟨some 59,some 71,none,none,some 65⟩,.stop 3 2 18 (-5)),
    (⟨some 59,some 71,none,none,some 70⟩,.early 2 4 14 2 3 16),
    (⟨some 59,some 71,none,none,some 56⟩,.stop 2 3 44 6)])))

theorem midSet04p5OK : test .mid midSet04p5=true := by decide +kernel

def midSet04p6 : Tree :=
  (.both (.fork .g 71
  (.leaf [(⟨some 59,some 72,none,none,some 2⟩,.early 2 3 48 6 2 0),
    (⟨some 59,some 72,none,none,some 6⟩,.drift 2 3 6 true 5 0),
    (⟨some 59,some 72,none,none,some 10⟩,.early 2 4 13 2 3 13),
    (⟨some 59,some 72,none,none,some 12⟩,.early 2 4 13 2 3 15),
    (⟨some 59,some 72,none,none,some 26⟩,.early 2 4 7 2 3 11),
    (⟨some 59,some 72,none,none,some 28⟩,.early 2 3 46 6 2 0),
    (⟨some 59,some 72,none,none,some 31⟩,.drift 2 3 8 true 3 1),
    (⟨some 59,some 72,none,none,some 35⟩,.early 2 4 13 2 3 15),
    (⟨some 59,some 72,none,none,some 43⟩,.drift 2 3 9 true 2 0),
    (⟨some 59,some 72,none,none,some 44⟩,.drift 2 3 9 true 2 0),
    (⟨some 59,some 72,none,none,some 62⟩,.early 2 4 13 2 3 13),
    (⟨some 59,some 72,none,none,some 70⟩,.early 2 4 10 2 3 12),
    (⟨some 59,some 72,none,none,some 39⟩,.stop 2 3 14 (-10)),
    (⟨some 59,some 72,none,none,some 64⟩,.early 2 3 46 6 2 0),
    (⟨some 59,some 72,none,none,some 72⟩,.drift 2 3 10 true 1 0),
    (⟨some 59,some 72,none,none,some 8⟩,.stop 2 3 17 (-9)),
    (⟨some 59,some 72,none,none,some 22⟩,.stop 2 3 23 (-9)),
    (⟨some 59,some 72,none,none,some 58⟩,.stop 2 3 19 (-9))])
  (.leaf [(⟨some 71,some 64,none,none,some 19⟩,.stop 3 2 17 (-11)),
    (⟨some 71,some 64,none,none,some 31⟩,.stop 2 2 48 6),
    (⟨some 71,some 64,none,none,some 67⟩,.early 2 2 44 5 2 0)])) (.fork .g 25
  (.fork .m 19
  (.fork .m 17
  (.leaf [(⟨some 23,some 64,none,some 5,some 49⟩,.stop 3 5 59 (-6)),
    (⟨some 23,some 64,none,some 5,some 40⟩,.early 2 6 0 3 5 44),
    (⟨some 23,some 64,none,some 5,some 44⟩,.early 2 6 0 3 5 46),
    (⟨some 23,some 64,none,some 5,some 50⟩,.drift 2 2 0 false 41 4)])
  (.leaf [(⟨some 23,some 64,none,some 17,some 49⟩,.stop 2 2 15 (-3)),
    (⟨some 23,some 64,none,some 17,some 50⟩,.stop 2 2 15 (-3)),
    (⟨some 23,some 64,none,some 17,some 52⟩,.stop 2 2 28 (-7)),
    (⟨some 23,some 64,none,some 17,some 39⟩,.stop 5 2 78 9)]))
  (.fork .g 23
  (.leaf [(⟨some 13,some 64,none,some 23,some 5⟩,.stop 5 2 68 (-7)),
    (⟨some 13,some 64,none,some 23,some 17⟩,.stop 2 6 37 (-3)),
    (⟨some 13,some 64,none,some 23,some 18⟩,.stop 2 6 44 (-4)),
    (⟨some 13,some 64,none,some 23,some 28⟩,.early 5 2 49 5 3 0),
    (⟨some 13,some 64,none,some 23,some 65⟩,.stop 2 6 45 (-4)),
    (⟨some 13,some 64,none,some 23,some 30⟩,.stop 2 6 36 (-3))])
  (.leaf [(⟨some 23,some 64,none,some 19,some 40⟩,.early 3 5 49 2 5 53),
    (⟨some 23,some 64,none,some 19,some 44⟩,.early 3 5 51 2 5 55),
    (⟨some 23,some 64,none,some 19,some 72⟩,.early 3 5 53 2 5 57)])))
  (.fork .g 32
  (.fork .g 30
  (.leaf [(⟨some 25,some 64,none,some 23,some 5⟩,.stop 3 5 40 (-12)),
    (⟨some 25,some 64,none,some 23,some 17⟩,.stop 5 2 50 (-6)),
    (⟨some 25,some 64,none,some 23,some 18⟩,.stop 5 2 26 (-5)),
    (⟨some 25,some 64,none,some 23,some 23⟩,.early 4 3 0 2 5 46),
    (⟨some 25,some 64,none,some 23,some 27⟩,.stop 3 5 40 (-12)),
    (⟨some 25,some 64,none,some 23,some 28⟩,.stop 5 2 18 (-6)),
    (⟨some 25,some 64,none,some 23,some 41⟩,.stop 5 2 40 (-5)),
    (⟨some 25,some 64,none,some 23,some 65⟩,.stop 5 2 28 (-5)),
    (⟨some 25,some 64,none,some 23,some 10⟩,.stop 5 2 44 (-6)),
    (⟨some 25,some 64,none,some 23,some 12⟩,.stop 5 2 46 (-6)),
    (⟨some 25,some 64,none,some 23,some 26⟩,.stop 5 2 48 (-6)),
    (⟨some 25,some 64,none,some 23,some 2⟩,.stop 5 2 20 (-6)),
    (⟨some 25,some 64,none,some 23,some 35⟩,.stop 5 2 46 (-6)),
    (⟨some 25,some 64,none,some 23,some 62⟩,.stop 5 2 44 (-6)),
    (⟨some 25,some 64,none,some 23,some 70⟩,.stop 5 2 46 (-6)),
    (⟨some 25,some 64,none,some 23,some 33⟩,.stop 5 2 42 (-5)),
    (⟨some 25,some 64,none,some 23,some 32⟩,.early 7 6 8 2 11 32),
    (⟨some 25,some 64,none,some 23,some 46⟩,.early 7 6 10 2 11 32)])
  (.leaf [(⟨some 30,some 64,none,some 23,some 17⟩,.stop 2 3 27 (-3)),
    (⟨some 30,some 64,none,some 23,some 19⟩,.early 2 6 72 2 8 0),
    (⟨some 30,some 64,none,some 23,some 27⟩,.early 2 6 72 2 8 0),
    (⟨some 30,some 64,none,some 23,some 30⟩,.stop 2 3 26 (-3))]))
  (.fork .g 34
  (.leaf [(⟨some 32,some 64,none,some 23,some 17⟩,.stop 2 3 25 (-3)),
    (⟨some 32,some 64,none,some 23,some 19⟩,.early 2 6 70 2 8 0),
    (⟨some 32,some 64,none,some 23,some 27⟩,.early 2 6 0 3 5 46),
    (⟨some 32,some 64,none,some 23,some 30⟩,.stop 2 3 24 (-3))])
  (.leaf [(⟨some 34,some 64,none,some 23,some 5⟩,.stop 5 2 64 (-7)),
    (⟨some 34,some 64,none,some 23,some 17⟩,.stop 2 6 33 (-3)),
    (⟨some 34,some 64,none,some 23,some 18⟩,.stop 2 6 40 (-4)),
    (⟨some 34,some 64,none,some 23,some 27⟩,.stop 5 2 34 (-7)),
    (⟨some 34,some 64,none,some 23,some 65⟩,.stop 2 6 41 (-4)),
    (⟨some 34,some 64,none,some 23,some 30⟩,.stop 2 6 32 (-3))])))))

theorem midSet04p6OK : test .mid midSet04p6=true := by decide +kernel

def midSet04p7 : Tree :=
  (.fork .g 44
  (.fork .g 40
  (.fork .g 38
  (.leaf [(⟨some 36,some 64,none,some 23,some 5⟩,.stop 5 2 62 (-7)),
    (⟨some 36,some 64,none,some 23,some 17⟩,.stop 2 6 31 (-3)),
    (⟨some 36,some 64,none,some 23,some 18⟩,.stop 2 6 38 (-4)),
    (⟨some 36,some 64,none,some 23,some 65⟩,.stop 2 6 39 (-4)),
    (⟨some 36,some 64,none,some 23,some 30⟩,.stop 2 6 30 (-3))])
  (.leaf [(⟨some 38,some 64,none,some 23,some 17⟩,.stop 5 2 60 (-6)),
    (⟨some 38,some 64,none,some 23,some 19⟩,.early 2 6 54 2 8 0),
    (⟨some 38,some 64,none,some 23,some 27⟩,.early 2 6 0 3 5 42),
    (⟨some 38,some 64,none,some 23,some 41⟩,.drift 5 2 0 false 40 6),
    (⟨some 38,some 64,none,some 23,some 33⟩,.early 2 6 63 5 6 0)]))
  (.fork .g 43
  (.leaf [(⟨some 40,some 64,none,some 23,some 5⟩,.early 2 6 0 3 5 44),
    (⟨some 40,some 64,none,some 23,some 19⟩,.early 2 6 56 2 8 0),
    (⟨some 40,some 64,none,some 23,some 27⟩,.early 2 6 0 3 5 44),
    (⟨some 40,some 64,none,some 23,some 41⟩,.early 2 6 65 5 6 0),
    (⟨some 40,some 64,none,some 23,some 33⟩,.early 2 6 67 5 6 0)])
  (.leaf [(⟨some 43,some 64,none,some 23,some 5⟩,.stop 5 2 40 4),
    (⟨some 43,some 64,none,some 23,some 17⟩,.stop 5 2 24 (-7))])))
  (.fork .g 49
  (.fork .g 47
  (.leaf [(⟨some 44,some 64,none,some 23,some 5⟩,.early 2 6 0 3 5 46),
    (⟨some 44,some 64,none,some 23,some 17⟩,.stop 2 2 17 (-3)),
    (⟨some 44,some 64,none,some 23,some 18⟩,.stop 2 2 24 (-4)),
    (⟨some 44,some 64,none,some 23,some 19⟩,.early 2 4 42 2 6 12),
    (⟨some 44,some 64,none,some 23,some 23⟩,.early 2 4 47 2 6 13),
    (⟨some 44,some 64,none,some 23,some 28⟩,.early 5 2 41 5 3 0),
    (⟨some 44,some 64,none,some 23,some 41⟩,.stop 2 2 70 (-10)),
    (⟨some 44,some 64,none,some 23,some 65⟩,.stop 2 2 25 (-4)),
    (⟨some 44,some 64,none,some 23,some 10⟩,.early 2 4 46 2 6 12),
    (⟨some 44,some 64,none,some 23,some 12⟩,.early 2 4 46 2 6 12),
    (⟨some 44,some 64,none,some 23,some 30⟩,.stop 2 2 16 (-3)),
    (⟨some 44,some 64,none,some 23,some 60⟩,.early 2 4 56 2 6 34)])
  (.leaf [(⟨some 47,some 64,none,some 23,some 19⟩,.drift 2 2 0 false 29 4),
    (⟨some 47,some 64,none,some 23,some 41⟩,.drift 2 2 0 false 27 4),
    (⟨some 47,some 64,none,some 23,some 33⟩,.drift 2 2 0 false 29 4)]))
  (.fork .g 50
  (.leaf [(⟨some 49,some 64,none,some 23,some 5⟩,.stop 2 2 43 2),
    (⟨some 49,some 64,none,some 23,some 17⟩,.stop 2 2 15 (-3)),
    (⟨some 49,some 64,none,some 23,some 18⟩,.stop 2 2 22 (-4)),
    (⟨some 49,some 64,none,some 23,some 23⟩,.early 3 2 25 3 3 0),
    (⟨some 49,some 64,none,some 23,some 27⟩,.early 3 2 27 3 3 0),
    (⟨some 49,some 64,none,some 23,some 28⟩,.stop 2 2 25 4),
    (⟨some 49,some 64,none,some 23,some 41⟩,.stop 2 2 20 (-4)),
    (⟨some 49,some 64,none,some 23,some 65⟩,.stop 2 2 23 (-4)),
    (⟨some 49,some 64,none,some 23,some 10⟩,.early 3 2 36 3 2 0),
    (⟨some 49,some 64,none,some 23,some 12⟩,.early 3 2 38 3 2 0),
    (⟨some 49,some 64,none,some 23,some 26⟩,.stop 2 2 33 (-9)),
    (⟨some 49,some 64,none,some 23,some 30⟩,.stop 2 2 14 (-3))])
  (.fork .g 53
  (.leaf [(⟨some 50,some 64,none,some 23,some 5⟩,.stop 2 2 52 6),
    (⟨some 50,some 64,none,some 23,some 17⟩,.stop 2 2 15 (-3)),
    (⟨some 50,some 64,none,some 23,some 18⟩,.stop 2 2 22 (-4)),
    (⟨some 50,some 64,none,some 23,some 19⟩,.early 2 4 40 2 6 10),
    (⟨some 50,some 64,none,some 23,some 23⟩,.early 2 4 45 2 6 11),
    (⟨some 50,some 64,none,some 23,some 28⟩,.drift 5 2 0 false 39 6),
    (⟨some 50,some 64,none,some 23,some 41⟩,.stop 2 2 68 (-10)),
    (⟨some 50,some 64,none,some 23,some 65⟩,.stop 2 2 23 (-4)),
    (⟨some 50,some 64,none,some 23,some 10⟩,.early 4 2 9 3 2 19),
    (⟨some 50,some 64,none,some 23,some 12⟩,.early 4 2 9 3 2 21),
    (⟨some 50,some 64,none,some 23,some 30⟩,.stop 2 2 14 (-3)),
    (⟨some 50,some 64,none,some 23,some 60⟩,.stop 3 2 34 (-8))])
  (.leaf [(⟨some 53,some 64,none,some 23,some 41⟩,.stop 5 2 38 (-5)),
    (⟨some 53,some 64,none,some 23,some 5⟩,.stop 2 5 37 (-11)),
    (⟨some 53,some 64,none,some 23,some 27⟩,.stop 2 5 35 (-11)),
    (⟨some 53,some 64,none,some 23,some 33⟩,.stop 5 2 40 (-5)),
    (⟨some 53,some 64,none,some 23,some 19⟩,.stop 5 4 83 5)])))))

theorem midSet04p7OK : test .mid midSet04p7=true := by decide +kernel

def midSet04 : Tree := (.both (.both (.both midSet04p0 midSet04p1) (.both midSet04p2 midSet04p3)) (.both (.both midSet04p4 midSet04p5) (.both midSet04p6 midSet04p7)))

theorem midSet04OK : test .mid midSet04=true :=
  (combine (combine (combine midSet04p0OK midSet04p1OK) (combine midSet04p2OK midSet04p3OK)) (combine (combine midSet04p4OK midSet04p5OK) (combine midSet04p6OK midSet04p7OK)))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.midSet04p0OK
#print axioms Goldbach18.Tree65.midSet04p1OK
#print axioms Goldbach18.Tree65.midSet04p2OK
#print axioms Goldbach18.Tree65.midSet04p3OK
#print axioms Goldbach18.Tree65.midSet04p4OK
#print axioms Goldbach18.Tree65.midSet04p5OK
#print axioms Goldbach18.Tree65.midSet04p6OK
#print axioms Goldbach18.Tree65.midSet04p7OK
#print axioms Goldbach18.Tree65.midSet04OK
