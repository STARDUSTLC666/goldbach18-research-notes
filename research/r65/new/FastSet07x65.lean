import Tree65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 RMask64

def fastSet07p0 : Tree :=
  (.fork .l 49
  (.leaf [(⟨some 13,some 64,some 47,some 23,some 8⟩,.stop 3 2 84 (-10)),
    (⟨some 13,some 64,some 47,some 23,some 22⟩,.early 5 2 47 2 2 27),
    (⟨some 13,some 64,some 47,some 23,some 54⟩,.stop 3 2 76 (-10)),
    (⟨some 13,some 64,some 47,some 23,some 56⟩,.stop 3 2 74 (-10)),
    (⟨some 13,some 64,some 47,some 23,some 14⟩,.early 2 2 85 7 3 167),
    (⟨some 13,some 64,some 47,some 23,some 18⟩,.drift 7 2 8 false 118 0),
    (⟨some 13,some 64,some 47,some 23,some 41⟩,.drift 7 2 8 false 132 0),
    (⟨some 13,some 64,some 47,some 23,some 58⟩,.stop 2 2 104 (-9))])
  (.fork .l 50
  (.leaf [(⟨some 13,some 64,some 49,some 23,some 56⟩,.stop 3 2 82 (-11)),
    (⟨some 13,some 64,some 49,some 23,some 8⟩,.early 2 2 177 3 10 0),
    (⟨some 13,some 64,some 49,some 23,some 14⟩,.drift 7 2 8 false 119 0),
    (⟨some 13,some 64,some 49,some 23,some 18⟩,.early 2 2 105 2 9 0),
    (⟨some 13,some 64,some 49,some 23,some 41⟩,.early 2 2 109 3 8 0),
    (⟨some 13,some 64,some 49,some 23,some 54⟩,.early 2 2 147 11 2 0),
    (⟨some 13,some 64,some 49,some 23,some 58⟩,.early 2 2 155 4 9 0)])
  (.leaf [(⟨some 13,some 64,some 50,some 23,some 56⟩,.stop 3 2 80 (-11)),
    (⟨some 13,some 64,some 50,some 23,some 14⟩,.early 7 2 102 14 3 0),
    (⟨some 13,some 64,some 50,some 23,some 22⟩,.early 7 2 162 14 3 0)])))

theorem fastSet07p0OK : test .fast fastSet07p0=true := by decide +kernel

def fastSet07p1 : Tree :=
  (.fork .m 23
  (.fork .l 8
  (.fork .l 7
  (.leaf [(⟨some 23,some 64,some 5,some 19,some 45⟩,.stop 3 7 42 4)])
  (.fork .m 17
  (.leaf [(⟨some 23,some 64,some 7,some 5,some 46⟩,.early 2 5 67 2 12 0),
    (⟨some 23,some 64,some 7,some 5,some 52⟩,.early 2 5 71 2 12 0)])
  (.leaf [(⟨some 23,some 64,some 7,some 17,some 25⟩,.stop 7 2 51 (-5))])))
  (.fork .l 17
  (.fork .m 19
  (.leaf [(⟨some 23,some 64,some 8,some 5,some 43⟩,.stop 2 2 60 (-8)),
    (⟨some 23,some 64,some 8,some 5,some 46⟩,.early 7 2 57 7 3 0),
    (⟨some 23,some 64,some 8,some 5,some 52⟩,.early 7 2 59 7 3 0)])
  (.leaf [(⟨some 23,some 64,some 8,some 19,some 43⟩,.stop 2 2 80 (-8))]))
  (.leaf [(⟨some 23,some 64,some 17,some 17,some 27⟩,.stop 2 2 27 (-3))])))
  (.fork .m 45
  (.fork .g 23
  (.leaf [(⟨some 13,some 64,some 58,some 23,some 8⟩,.stop 3 2 82 (-10)),
    (⟨some 13,some 64,some 58,some 23,some 22⟩,.early 7 2 70 1 9 0),
    (⟨some 13,some 64,some 58,some 23,some 54⟩,.stop 3 2 82 (-10)),
    (⟨some 13,some 64,some 58,some 23,some 56⟩,.stop 3 2 80 (-10)),
    (⟨some 13,some 64,some 58,some 23,some 58⟩,.stop 3 2 84 (-10)),
    (⟨some 13,some 64,some 58,some 23,some 14⟩,.early 2 4 153 5 3 0),
    (⟨some 13,some 64,some 58,some 23,some 16⟩,.early 2 4 151 5 3 0),
    (⟨some 13,some 64,some 58,some 23,some 41⟩,.drift 2 2 3 false 106 4),
    (⟨some 13,some 64,some 58,some 23,some 43⟩,.stop 2 2 102 (-9))])
  (.fork .l 8
  (.leaf [(⟨some 23,some 64,some 5,some 43,some 8⟩,.stop 2 2 58 (-8)),
    (⟨some 23,some 64,some 5,some 43,some 44⟩,.early 2 2 45 2 9 0),
    (⟨some 23,some 64,some 5,some 43,some 49⟩,.stop 3 5 75 (-12)),
    (⟨some 23,some 64,some 5,some 43,some 50⟩,.early 2 2 43 2 9 0),
    (⟨some 23,some 64,some 5,some 43,some 58⟩,.stop 2 2 62 (-8))])
  (.leaf [(⟨some 23,some 64,some 8,some 23,some 43⟩,.stop 2 2 58 (-8))])))
  (.fork .m 46
  (.leaf [(⟨some 23,some 64,some 5,some 45,some 44⟩,.early 3 5 57 7 2 0),
    (⟨some 23,some 64,some 5,some 45,some 49⟩,.stop 3 5 67 (-12)),
    (⟨some 23,some 64,some 5,some 45,some 50⟩,.early 3 5 55 7 2 0),
    (⟨some 23,some 64,some 5,some 45,some 47⟩,.drift 2 2 0 false 43 4)])
  (.fork .m 52
  (.leaf [(⟨some 23,some 64,some 5,some 46,some 44⟩,.early 2 3 44 2 11 0),
    (⟨some 23,some 64,some 5,some 46,some 47⟩,.early 2 2 43 2 9 0),
    (⟨some 23,some 64,some 5,some 46,some 49⟩,.early 3 5 47 3 6 0),
    (⟨some 23,some 64,some 5,some 46,some 50⟩,.early 2 3 42 2 11 0)])
  (.leaf [(⟨some 23,some 64,some 5,some 52,some 44⟩,.early 2 3 46 2 11 0),
    (⟨some 23,some 64,some 5,some 52,some 47⟩,.early 2 2 45 2 9 0),
    (⟨some 23,some 64,some 5,some 52,some 49⟩,.early 3 5 49 3 6 0),
    (⟨some 23,some 64,some 5,some 52,some 50⟩,.early 2 3 44 2 11 0)])))))

theorem fastSet07p1OK : test .fast fastSet07p1=true := by decide +kernel

def fastSet07p2 : Tree :=
  (.fork .l 23
  (.fork .l 22
  (.fork .l 19
  (.leaf [(⟨some 23,some 64,some 17,some 43,some 2⟩,.stop 2 2 38 (-7)),
    (⟨some 23,some 64,some 17,some 43,some 8⟩,.stop 2 3 57 (-6)),
    (⟨some 23,some 64,some 17,some 43,some 24⟩,.stop 5 2 78 9),
    (⟨some 23,some 64,some 17,some 43,some 25⟩,.stop 5 2 80 9),
    (⟨some 23,some 64,some 17,some 43,some 27⟩,.stop 2 2 29 (-3)),
    (⟨some 23,some 64,some 17,some 43,some 28⟩,.stop 2 2 36 (-7)),
    (⟨some 23,some 64,some 17,some 43,some 30⟩,.stop 2 3 29 (-3)),
    (⟨some 23,some 64,some 17,some 43,some 32⟩,.stop 2 3 27 (-3)),
    (⟨some 23,some 64,some 17,some 43,some 42⟩,.early 5 2 63 7 3 0),
    (⟨some 23,some 64,some 17,some 43,some 44⟩,.stop 2 2 19 (-3)),
    (⟨some 23,some 64,some 17,some 43,some 48⟩,.early 5 2 65 7 3 0),
    (⟨some 23,some 64,some 17,some 43,some 49⟩,.stop 2 2 17 (-3)),
    (⟨some 23,some 64,some 17,some 43,some 50⟩,.stop 2 2 17 (-3)),
    (⟨some 23,some 64,some 17,some 43,some 53⟩,.stop 5 2 78 9),
    (⟨some 23,some 64,some 17,some 43,some 58⟩,.stop 2 3 59 (-6)),
    (⟨some 23,some 64,some 17,some 43,some 59⟩,.stop 5 2 76 9),
    (⟨some 23,some 64,some 17,some 43,some 70⟩,.stop 2 4 48 (-6))])
  (.leaf [(⟨some 23,some 64,some 19,some 43,some 10⟩,.early 3 5 49 2 5 51),
    (⟨some 23,some 64,some 19,some 43,some 12⟩,.early 3 5 51 2 5 53),
    (⟨some 23,some 64,some 19,some 43,some 25⟩,.stop 5 2 46 (-6)),
    (⟨some 23,some 64,some 19,some 43,some 39⟩,.early 3 5 48 2 5 50),
    (⟨some 23,some 64,some 19,some 43,some 42⟩,.early 5 2 61 5 3 0),
    (⟨some 23,some 64,some 19,some 43,some 48⟩,.early 5 2 63 5 3 0),
    (⟨some 23,some 64,some 19,some 43,some 51⟩,.early 3 5 53 2 5 55),
    (⟨some 23,some 64,some 19,some 43,some 62⟩,.early 3 5 48 2 5 50),
    (⟨some 23,some 64,some 19,some 43,some 64⟩,.early 3 5 51 2 5 53)]))
  (.fork .m 17
  (.leaf [(⟨some 23,some 64,some 22,some 5,some 45⟩,.stop 3 5 51 7)])
  (.leaf [(⟨some 23,some 64,some 22,some 17,some 27⟩,.stop 7 2 60 (-8))])))
  (.fork .l 32
  (.fork .l 30
  (.fork .m 43
  (.leaf [(⟨some 23,some 64,some 23,some 5,some 45⟩,.drift 2 2 0 false 72 4)])
  (.leaf [(⟨some 23,some 64,some 23,some 43,some 8⟩,.stop 2 2 56 (-8)),
    (⟨some 23,some 64,some 23,some 43,some 58⟩,.stop 2 2 60 (-8))]))
  (.leaf [(⟨some 23,some 64,some 30,some 5,some 45⟩,.stop 5 2 34 (-9))]))
  (.fork .l 44
  (.leaf [(⟨some 23,some 64,some 32,some 5,some 46⟩,.early 3 5 25 2 5 14),
    (⟨some 23,some 64,some 32,some 5,some 52⟩,.early 3 5 27 2 5 16)])
  (.fork .l 47
  (.leaf [(⟨some 23,some 64,some 44,some 5,some 43⟩,.early 2 2 45 2 9 0),
    (⟨some 23,some 64,some 44,some 5,some 45⟩,.early 3 7 33 2 7 10),
    (⟨some 23,some 64,some 44,some 5,some 46⟩,.early 3 7 33 2 7 10),
    (⟨some 23,some 64,some 44,some 5,some 52⟩,.early 2 3 46 2 11 0)])
  (.leaf [(⟨some 23,some 64,some 47,some 5,some 46⟩,.early 2 2 43 2 9 0),
    (⟨some 23,some 64,some 47,some 5,some 52⟩,.early 2 2 45 2 9 0),
    (⟨some 23,some 64,some 47,some 5,some 45⟩,.drift 2 2 0 false 43 4)])))))

theorem fastSet07p2OK : test .fast fastSet07p2=true := by decide +kernel

def fastSet07p3 : Tree :=
  (.fork .l 58
  (.fork .g 25
  (.fork .l 49
  (.leaf [(⟨some 23,some 64,some 47,some 17,some 10⟩,.early 2 4 70 2 6 56),
    (⟨some 23,some 64,some 47,some 17,some 12⟩,.early 2 4 73 2 6 57),
    (⟨some 23,some 64,some 47,some 17,some 27⟩,.stop 2 2 29 (-3)),
    (⟨some 23,some 64,some 47,some 17,some 39⟩,.early 2 4 75 2 6 59),
    (⟨some 23,some 64,some 47,some 17,some 45⟩,.stop 2 2 17 (-3)),
    (⟨some 23,some 64,some 47,some 17,some 46⟩,.stop 2 2 17 (-3)),
    (⟨some 23,some 64,some 47,some 17,some 51⟩,.early 2 4 74 2 6 56),
    (⟨some 23,some 64,some 47,some 17,some 52⟩,.stop 2 2 19 (-3)),
    (⟨some 23,some 64,some 47,some 17,some 62⟩,.early 2 4 71 2 6 57),
    (⟨some 23,some 64,some 47,some 17,some 64⟩,.early 2 4 72 2 6 56)])
  (.fork .l 50
  (.leaf [(⟨some 23,some 64,some 49,some 5,some 43⟩,.stop 3 5 75 (-12)),
    (⟨some 23,some 64,some 49,some 5,some 45⟩,.stop 3 5 67 (-12)),
    (⟨some 23,some 64,some 49,some 5,some 46⟩,.early 3 5 47 3 6 0),
    (⟨some 23,some 64,some 49,some 5,some 52⟩,.early 3 5 49 3 6 0)])
  (.leaf [(⟨some 23,some 64,some 50,some 5,some 43⟩,.early 2 2 43 2 9 0),
    (⟨some 23,some 64,some 50,some 5,some 45⟩,.early 3 7 33 2 7 10),
    (⟨some 23,some 64,some 50,some 5,some 46⟩,.early 2 3 42 2 11 0),
    (⟨some 23,some 64,some 50,some 5,some 52⟩,.early 2 3 44 2 11 0)])))
  (.fork .l 8
  (.leaf [(⟨some 25,some 64,some 7,some 23,some 4⟩,.stop 7 2 72 9),
    (⟨some 25,some 64,some 7,some 23,some 33⟩,.stop 7 2 40 (-8)),
    (⟨some 25,some 64,some 7,some 23,some 41⟩,.stop 7 2 38 (-8)),
    (⟨some 25,some 64,some 7,some 23,some 46⟩,.early 1 8 0 2 7 74),
    (⟨some 25,some 64,some 7,some 23,some 52⟩,.early 1 8 0 2 7 78)])
  (.leaf [(⟨some 25,some 64,some 8,some 23,some 43⟩,.early 1 12 0 2 11 72),
    (⟨some 25,some 64,some 8,some 23,some 45⟩,.stop 5 2 93 8),
    (⟨some 25,some 64,some 8,some 23,some 54⟩,.early 2 25 224 27 2 0),
    (⟨some 25,some 64,some 8,some 23,some 56⟩,.early 2 25 222 27 2 0)])))
  (.fork .l 69
  (.fork .m 19
  (.leaf [(⟨some 23,some 64,some 58,some 5,some 43⟩,.stop 2 2 64 (-8))])
  (.fork .m 23
  (.leaf [(⟨some 23,some 64,some 58,some 19,some 43⟩,.stop 2 2 84 (-8))])
  (.leaf [(⟨some 23,some 64,some 58,some 23,some 43⟩,.stop 2 2 62 (-8))])))
  (.fork .l 72
  (.fork .m 17
  (.leaf [(⟨some 23,some 64,some 69,some 5,some 52⟩,.early 2 2 53 2 11 0)])
  (.leaf [(⟨some 23,some 64,some 69,some 17,some 27⟩,.stop 2 2 49 (-7))]))
  (.fork .m 19
  (.leaf [(⟨some 23,some 64,some 72,some 5,some 46⟩,.early 3 5 58 3 5 0),
    (⟨some 23,some 64,some 72,some 5,some 52⟩,.early 3 5 60 3 5 0)])
  (.leaf [(⟨some 23,some 64,some 72,some 19,some 46⟩,.drift 2 2 11 false 26 6),
    (⟨some 23,some 64,some 72,some 19,some 52⟩,.drift 2 2 13 false 26 6)])))))

theorem fastSet07p3OK : test .fast fastSet07p3=true := by decide +kernel

def fastSet07p4 : Tree :=
  (.fork .m 43
  (.fork .l 30
  (.fork .l 23
  (.leaf [(⟨some 25,some 64,some 22,some 23,some 4⟩,.stop 2 7 76 9),
    (⟨some 25,some 64,some 22,some 23,some 8⟩,.stop 2 7 74 9),
    (⟨some 25,some 64,some 22,some 23,some 33⟩,.stop 2 7 66 7),
    (⟨some 25,some 64,some 22,some 23,some 41⟩,.stop 2 7 64 7),
    (⟨some 25,some 64,some 22,some 23,some 43⟩,.stop 2 5 62 7),
    (⟨some 25,some 64,some 22,some 23,some 54⟩,.stop 2 7 74 9),
    (⟨some 25,some 64,some 22,some 23,some 56⟩,.stop 2 7 72 9),
    (⟨some 25,some 64,some 22,some 23,some 58⟩,.stop 2 7 76 9)])
  (.leaf [(⟨some 25,some 64,some 23,some 23,some 45⟩,.stop 5 2 75 (-13))]))
  (.fork .l 32
  (.leaf [(⟨some 25,some 64,some 30,some 23,some 41⟩,.early 2 7 59 2 8 0),
    (⟨some 25,some 64,some 30,some 23,some 46⟩,.early 3 5 46 2 7 43),
    (⟨some 25,some 64,some 30,some 23,some 52⟩,.early 3 5 48 2 7 43),
    (⟨some 25,some 64,some 30,some 23,some 56⟩,.early 5 5 42 7 2 61)])
  (.fork .l 44
  (.leaf [(⟨some 25,some 64,some 32,some 23,some 41⟩,.early 2 7 57 2 8 0),
    (⟨some 25,some 64,some 32,some 23,some 56⟩,.early 5 5 42 7 2 59)])
  (.leaf [(⟨some 25,some 64,some 44,some 23,some 56⟩,.early 7 2 85 10 2 0)]))))
  (.fork .m 46
  (.fork .m 45
  (.leaf [(⟨some 25,some 64,some 23,some 43,some 16⟩,.stop 2 5 52 7),
    (⟨some 25,some 64,some 23,some 43,some 17⟩,.stop 5 2 35 (-6)),
    (⟨some 25,some 64,some 23,some 43,some 18⟩,.early 4 3 0 2 5 46),
    (⟨some 25,some 64,some 23,some 43,some 19⟩,.stop 5 2 46 (-6)),
    (⟨some 25,some 64,some 23,some 43,some 22⟩,.stop 2 5 62 7),
    (⟨some 25,some 64,some 23,some 43,some 45⟩,.stop 5 2 81 (-13)),
    (⟨some 25,some 64,some 23,some 43,some 65⟩,.early 4 3 0 2 5 48),
    (⟨some 25,some 64,some 23,some 43,some 67⟩,.stop 2 5 52 7),
    (⟨some 25,some 64,some 23,some 43,some 8⟩,.early 1 12 0 2 11 72),
    (⟨some 25,some 64,some 23,some 43,some 58⟩,.early 1 12 0 2 11 74)])
  (.leaf [(⟨some 25,some 64,some 23,some 45,some 45⟩,.stop 5 2 69 (-13)),
    (⟨some 25,some 64,some 23,some 45,some 47⟩,.stop 5 2 73 (-13)),
    (⟨some 25,some 64,some 23,some 45,some 58⟩,.stop 5 4 79 5),
    (⟨some 25,some 64,some 23,some 45,some 60⟩,.stop 5 2 30 (-7)),
    (⟨some 25,some 64,some 23,some 45,some 67⟩,.early 4 3 0 2 5 52),
    (⟨some 25,some 64,some 23,some 45,some 8⟩,.stop 5 2 93 8)]))
  (.fork .m 52
  (.leaf [(⟨some 25,some 64,some 23,some 46,some 7⟩,.early 1 8 0 2 7 74),
    (⟨some 25,some 64,some 23,some 46,some 30⟩,.early 3 5 44 2 7 43),
    (⟨some 25,some 64,some 23,some 46,some 60⟩,.early 3 5 43 2 5 68)])
  (.leaf [(⟨some 25,some 64,some 23,some 52,some 7⟩,.early 1 8 0 2 7 78),
    (⟨some 25,some 64,some 23,some 52,some 30⟩,.early 3 5 46 2 7 43),
    (⟨some 25,some 64,some 23,some 52,some 60⟩,.early 3 5 47 2 5 74)]))))

theorem fastSet07p4OK : test .fast fastSet07p4=true := by decide +kernel

def fastSet07p5 : Tree :=
  (.fork .l 49
  (.fork .g 30
  (.leaf [(⟨some 25,some 64,some 47,some 23,some 33⟩,.early 5 4 0 2 7 56),
    (⟨some 25,some 64,some 47,some 23,some 41⟩,.early 5 4 0 2 7 54),
    (⟨some 25,some 64,some 47,some 23,some 54⟩,.early 2 25 184 27 2 0),
    (⟨some 25,some 64,some 47,some 23,some 56⟩,.early 2 25 182 27 2 0)])
  (.fork .l 8
  (.leaf [(⟨some 30,some 64,some 7,some 23,some 22⟩,.stop 3 2 77 7)])
  (.leaf [(⟨some 30,some 64,some 8,some 23,some 22⟩,.early 3 3 7 3 2 31),
    (⟨some 30,some 64,some 8,some 23,some 58⟩,.stop 2 3 75 (-10)),
    (⟨some 30,some 64,some 8,some 23,some 8⟩,.stop 2 2 97 (-11)),
    (⟨some 30,some 64,some 8,some 23,some 14⟩,.early 2 3 199 11 2 0),
    (⟨some 30,some 64,some 8,some 23,some 16⟩,.early 2 4 167 5 3 0),
    (⟨some 30,some 64,some 8,some 23,some 43⟩,.stop 2 2 101 (-11)),
    (⟨some 30,some 64,some 8,some 23,some 67⟩,.early 2 4 167 5 3 0)])))
  (.fork .l 50
  (.leaf [(⟨some 25,some 64,some 49,some 23,some 8⟩,.early 5 4 0 2 7 58),
    (⟨some 25,some 64,some 49,some 23,some 58⟩,.early 5 4 0 2 7 60),
    (⟨some 25,some 64,some 49,some 23,some 54⟩,.stop 7 2 120 (-15)),
    (⟨some 25,some 64,some 49,some 23,some 56⟩,.stop 7 2 114 (-15))])
  (.fork .l 58
  (.leaf [(⟨some 25,some 64,some 50,some 23,some 56⟩,.early 7 2 83 10 2 0)])
  (.leaf [(⟨some 25,some 64,some 58,some 23,some 45⟩,.stop 5 4 79 5),
    (⟨some 25,some 64,some 58,some 23,some 43⟩,.early 1 12 0 2 11 74),
    (⟨some 25,some 64,some 58,some 23,some 54⟩,.early 2 25 226 27 2 0),
    (⟨some 25,some 64,some 58,some 23,some 56⟩,.early 2 25 224 27 2 0)]))))

theorem fastSet07p5OK : test .fast fastSet07p5=true := by decide +kernel

def fastSet07p6 : Tree :=
  (.fork .m 43
  (.fork .l 23
  (.leaf [(⟨some 30,some 64,some 22,some 23,some 8⟩,.early 3 5 7 5 2 31),
    (⟨some 30,some 64,some 22,some 23,some 14⟩,.stop 3 2 57 7),
    (⟨some 30,some 64,some 22,some 23,some 16⟩,.stop 3 2 55 7),
    (⟨some 30,some 64,some 22,some 23,some 22⟩,.stop 3 2 65 7),
    (⟨some 30,some 64,some 22,some 23,some 43⟩,.stop 3 2 67 7),
    (⟨some 30,some 64,some 22,some 23,some 46⟩,.early 3 2 39 2 2 19),
    (⟨some 30,some 64,some 22,some 23,some 52⟩,.early 3 2 41 2 2 19),
    (⟨some 30,some 64,some 22,some 23,some 54⟩,.early 3 5 7 5 2 31),
    (⟨some 30,some 64,some 22,some 23,some 56⟩,.early 3 5 7 5 2 29),
    (⟨some 30,some 64,some 22,some 23,some 58⟩,.early 3 5 7 5 2 33),
    (⟨some 30,some 64,some 22,some 23,some 67⟩,.stop 3 2 55 7)])
  (.leaf [(⟨some 30,some 64,some 23,some 23,some 22⟩,.stop 3 2 67 7),
    (⟨some 30,some 64,some 23,some 23,some 58⟩,.stop 2 3 79 (-10)),
    (⟨some 30,some 64,some 23,some 23,some 8⟩,.stop 2 2 101 (-11)),
    (⟨some 30,some 64,some 23,some 23,some 14⟩,.early 2 3 181 11 2 0),
    (⟨some 30,some 64,some 23,some 23,some 45⟩,.early 3 2 112 2 2 104)]))
  (.fork .m 46
  (.leaf [(⟨some 30,some 64,some 23,some 43,some 17⟩,.stop 2 3 29 (-3)),
    (⟨some 30,some 64,some 23,some 43,some 22⟩,.stop 3 2 69 7),
    (⟨some 30,some 64,some 23,some 43,some 41⟩,.early 2 6 72 2 8 0),
    (⟨some 30,some 64,some 23,some 43,some 58⟩,.stop 2 3 83 (-10)),
    (⟨some 30,some 64,some 23,some 43,some 65⟩,.stop 2 3 35 (-4)),
    (⟨some 30,some 64,some 23,some 43,some 8⟩,.stop 2 2 105 (-11)),
    (⟨some 30,some 64,some 23,some 43,some 14⟩,.early 2 3 183 11 2 0),
    (⟨some 30,some 64,some 23,some 43,some 45⟩,.early 3 2 114 2 2 108)])
  (.fork .m 52
  (.leaf [(⟨some 30,some 64,some 23,some 46,some 14⟩,.early 5 2 81 11 3 0),
    (⟨some 30,some 64,some 23,some 46,some 45⟩,.early 2 6 57 2 5 66),
    (⟨some 30,some 64,some 23,some 46,some 60⟩,.early 2 4 43 2 3 40)])
  (.leaf [(⟨some 30,some 64,some 23,some 52,some 14⟩,.early 5 2 83 11 3 0),
    (⟨some 30,some 64,some 23,some 52,some 45⟩,.early 2 6 59 2 5 66)]))))

theorem fastSet07p6OK : test .fast fastSet07p6=true := by decide +kernel

def fastSet07p7 : Tree :=
  (.fork .g 32
  (.fork .l 58
  (.leaf [(⟨some 30,some 64,some 47,some 23,some 22⟩,.stop 3 2 69 7),
    (⟨some 30,some 64,some 47,some 23,some 58⟩,.stop 2 3 81 (-10)),
    (⟨some 30,some 64,some 47,some 23,some 8⟩,.stop 2 2 105 (-11)),
    (⟨some 30,some 64,some 47,some 23,some 14⟩,.early 2 3 183 11 2 0),
    (⟨some 30,some 64,some 47,some 23,some 16⟩,.early 2 4 163 5 3 0)])
  (.fork .l 69
  (.leaf [(⟨some 30,some 64,some 58,some 23,some 14⟩,.early 2 6 76 3 5 72),
    (⟨some 30,some 64,some 58,some 23,some 16⟩,.early 2 6 74 3 5 70),
    (⟨some 30,some 64,some 58,some 23,some 22⟩,.early 3 3 7 3 2 33),
    (⟨some 30,some 64,some 58,some 23,some 43⟩,.stop 2 3 81 (-10)),
    (⟨some 30,some 64,some 58,some 23,some 58⟩,.stop 2 3 77 (-10)),
    (⟨some 30,some 64,some 58,some 23,some 67⟩,.early 2 6 74 3 5 70),
    (⟨some 30,some 64,some 58,some 23,some 8⟩,.stop 2 2 101 (-11))])
  (.leaf [(⟨some 30,some 64,some 69,some 23,some 8⟩,.early 2 2 89 3 3 26),
    (⟨some 30,some 64,some 69,some 23,some 58⟩,.stop 7 2 129 4)])))
  (.fork .l 8
  (.leaf [(⟨some 32,some 64,some 7,some 23,some 22⟩,.stop 3 2 75 7)])
  (.leaf [(⟨some 32,some 64,some 8,some 23,some 22⟩,.early 3 3 7 3 2 29),
    (⟨some 32,some 64,some 8,some 23,some 58⟩,.stop 2 3 73 (-10)),
    (⟨some 32,some 64,some 8,some 23,some 8⟩,.stop 2 2 95 (-11)),
    (⟨some 32,some 64,some 8,some 23,some 14⟩,.early 2 3 195 11 2 0),
    (⟨some 32,some 64,some 8,some 23,some 16⟩,.early 2 4 165 5 3 0),
    (⟨some 32,some 64,some 8,some 23,some 43⟩,.stop 2 2 99 (-11)),
    (⟨some 32,some 64,some 8,some 23,some 67⟩,.early 2 4 165 5 3 0)])))

theorem fastSet07p7OK : test .fast fastSet07p7=true := by decide +kernel

def fastSet07 : Tree := (.both (.both (.both fastSet07p0 fastSet07p1) (.both fastSet07p2 fastSet07p3)) (.both (.both fastSet07p4 fastSet07p5) (.both fastSet07p6 fastSet07p7)))

theorem fastSet07OK : test .fast fastSet07=true :=
  (combine (combine (combine fastSet07p0OK fastSet07p1OK) (combine fastSet07p2OK fastSet07p3OK)) (combine (combine fastSet07p4OK fastSet07p5OK) (combine fastSet07p6OK fastSet07p7OK)))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.fastSet07p0OK
#print axioms Goldbach18.Tree65.fastSet07p1OK
#print axioms Goldbach18.Tree65.fastSet07p2OK
#print axioms Goldbach18.Tree65.fastSet07p3OK
#print axioms Goldbach18.Tree65.fastSet07p4OK
#print axioms Goldbach18.Tree65.fastSet07p5OK
#print axioms Goldbach18.Tree65.fastSet07p6OK
#print axioms Goldbach18.Tree65.fastSet07p7OK
#print axioms Goldbach18.Tree65.fastSet07OK
