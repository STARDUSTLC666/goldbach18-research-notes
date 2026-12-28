import Tree65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 RMask64

def fastSet10p0 : Tree :=
  (.fork .m 23
  (.fork .m 17
  (.leaf [(⟨some 46,some 64,some 23,some 5,some 5⟩,.drift 2 2 10 false 21 0),
    (⟨some 46,some 64,some 23,some 5,some 7⟩,.drift 5 2 26 false 33 2),
    (⟨some 46,some 64,some 23,some 5,some 8⟩,.early 2 4 4 3 2 30),
    (⟨some 46,some 64,some 23,some 5,some 14⟩,.early 5 2 63 11 3 0),
    (⟨some 46,some 64,some 23,some 5,some 32⟩,.early 3 5 25 2 5 14),
    (⟨some 46,some 64,some 23,some 5,some 44⟩,.early 3 7 33 2 7 10),
    (⟨some 46,some 64,some 23,some 5,some 45⟩,.drift 3 2 20 false 19 0),
    (⟨some 46,some 64,some 23,some 5,some 47⟩,.drift 2 2 10 false 23 0),
    (⟨some 46,some 64,some 23,some 5,some 49⟩,.stop 2 2 42 7),
    (⟨some 46,some 64,some 23,some 5,some 50⟩,.early 3 7 33 2 7 10),
    (⟨some 46,some 64,some 23,some 5,some 60⟩,.early 2 6 33 3 5 47)])
  (.fork .m 19
  (.leaf [(⟨some 46,some 64,some 23,some 17,some 5⟩,.stop 3 2 29 (-3)),
    (⟨some 46,some 64,some 23,some 17,some 47⟩,.stop 2 2 17 (-3)),
    (⟨some 46,some 64,some 23,some 17,some 60⟩,.stop 5 2 38 (-8)),
    (⟨some 46,some 64,some 23,some 17,some 67⟩,.early 2 6 56 5 2 71),
    (⟨some 46,some 64,some 23,some 17,some 14⟩,.drift 5 2 6 false 206 0)])
  (.leaf [(⟨some 46,some 64,some 23,some 19,some 5⟩,.stop 2 2 35 6),
    (⟨some 46,some 64,some 23,some 19,some 14⟩,.early 5 2 83 11 3 0),
    (⟨some 46,some 64,some 23,some 19,some 47⟩,.early 4 2 9 3 2 23)])))
  (.fork .m 43
  (.fork .l 23
  (.leaf [(⟨some 46,some 64,some 5,some 23,some 5⟩,.drift 2 2 8 false 21 0),
    (⟨some 46,some 64,some 5,some 23,some 8⟩,.early 2 6 4 5 2 30),
    (⟨some 46,some 64,some 5,some 23,some 14⟩,.drift 2 2 9 false 21 1),
    (⟨some 46,some 64,some 5,some 23,some 16⟩,.early 2 3 60 4 9 0),
    (⟨some 46,some 64,some 5,some 23,some 17⟩,.stop 3 2 29 (-3)),
    (⟨some 46,some 64,some 5,some 23,some 19⟩,.stop 2 2 33 6),
    (⟨some 46,some 64,some 5,some 23,some 22⟩,.early 3 2 63 5 2 41),
    (⟨some 46,some 64,some 5,some 23,some 33⟩,.stop 3 2 28 1),
    (⟨some 46,some 64,some 5,some 23,some 43⟩,.drift 2 2 6 false 23 0),
    (⟨some 46,some 64,some 5,some 23,some 45⟩,.drift 2 2 7 false 22 0),
    (⟨some 46,some 64,some 5,some 23,some 46⟩,.drift 2 2 7 false 22 0),
    (⟨some 46,some 64,some 5,some 23,some 52⟩,.drift 2 2 5 false 24 0),
    (⟨some 46,some 64,some 5,some 23,some 54⟩,.early 2 3 30 6 7 0),
    (⟨some 46,some 64,some 5,some 23,some 58⟩,.early 2 6 4 5 2 32),
    (⟨some 46,some 64,some 5,some 23,some 65⟩,.stop 3 2 35 (-4)),
    (⟨some 46,some 64,some 5,some 23,some 67⟩,.early 2 3 44 5 8 0),
    (⟨some 46,some 64,some 5,some 23,some 70⟩,.drift 3 2 23 false 1 0),
    (⟨some 46,some 64,some 5,some 23,some 41⟩,.early 2 2 195 3 14 0)])
  (.leaf [(⟨some 46,some 64,some 23,some 23,some 5⟩,.drift 2 2 8 false 23 0),
    (⟨some 46,some 64,some 23,some 23,some 8⟩,.stop 2 3 85 (-10)),
    (⟨some 46,some 64,some 23,some 23,some 58⟩,.stop 2 3 67 (-10))]))
  (.fork .m 45
  (.leaf [(⟨some 46,some 64,some 23,some 43,some 5⟩,.early 2 4 6 3 2 24),
    (⟨some 46,some 64,some 23,some 43,some 58⟩,.stop 2 3 69 (-10)),
    (⟨some 46,some 64,some 23,some 43,some 8⟩,.stop 2 2 106 (-9))])
  (.leaf [(⟨some 46,some 64,some 23,some 45,some 60⟩,.early 2 6 33 3 5 37),
    (⟨some 46,some 64,some 23,some 45,some 5⟩,.early 3 11 44 2 3 63),
    (⟨some 46,some 64,some 23,some 45,some 47⟩,.early 2 3 174 2 11 14)]))))

theorem fastSet10p0OK : test .fast fastSet10p0=true := by decide +kernel

def fastSet10p1 : Tree :=
  (.fork .l 44
  (.fork .g 47
  (.fork .m 52
  (.leaf [(⟨some 46,some 64,some 23,some 46,some 5⟩,.drift 2 2 7 false 24 1),
    (⟨some 46,some 64,some 23,some 46,some 14⟩,.early 5 2 61 11 3 0),
    (⟨some 46,some 64,some 23,some 46,some 60⟩,.early 2 6 33 3 5 43)])
  (.leaf [(⟨some 46,some 64,some 23,some 52,some 5⟩,.drift 2 2 5 false 26 0),
    (⟨some 46,some 64,some 23,some 52,some 14⟩,.early 5 2 63 11 3 0),
    (⟨some 46,some 64,some 23,some 52,some 60⟩,.early 2 6 33 3 5 47)]))
  (.fork .l 23
  (.leaf [(⟨some 47,some 64,some 22,some 23,some 43⟩,.early 2 4 38 2 6 12),
    (⟨some 47,some 64,some 22,some 23,some 46⟩,.early 2 4 51 2 6 13),
    (⟨some 47,some 64,some 22,some 23,some 52⟩,.early 2 4 53 2 6 15)])
  (.fork .m 43
  (.leaf [(⟨some 47,some 64,some 23,some 17,some 18⟩,.stop 2 2 40 (-3)),
    (⟨some 47,some 64,some 23,some 17,some 22⟩,.early 2 4 19 3 2 39),
    (⟨some 47,some 64,some 23,some 17,some 29⟩,.drift 2 2 0 false 38 4),
    (⟨some 47,some 64,some 23,some 17,some 33⟩,.stop 5 2 43 (-7)),
    (⟨some 47,some 64,some 23,some 17,some 47⟩,.stop 2 2 38 (-3))])
  (.leaf [(⟨some 47,some 64,some 23,some 43,some 8⟩,.early 2 6 25 3 2 29),
    (⟨some 47,some 64,some 23,some 43,some 22⟩,.early 2 4 38 2 6 12),
    (⟨some 47,some 64,some 23,some 43,some 33⟩,.drift 2 2 0 false 31 4),
    (⟨some 47,some 64,some 23,some 43,some 41⟩,.drift 2 2 0 false 29 4),
    (⟨some 47,some 64,some 23,some 43,some 58⟩,.early 2 6 27 3 2 29)]))))
  (.fork .l 69
  (.fork .l 47
  (.leaf [(⟨some 46,some 64,some 44,some 23,some 5⟩,.early 3 7 33 2 7 8),
    (⟨some 46,some 64,some 44,some 23,some 14⟩,.early 7 2 80 14 3 0),
    (⟨some 46,some 64,some 44,some 23,some 56⟩,.early 2 6 17 3 7 29),
    (⟨some 46,some 64,some 44,some 23,some 22⟩,.early 7 2 143 15 3 0)])
  (.fork .l 50
  (.leaf [(⟨some 46,some 64,some 47,some 23,some 5⟩,.early 2 4 8 3 2 24),
    (⟨some 46,some 64,some 47,some 23,some 17⟩,.stop 2 2 17 (-3)),
    (⟨some 46,some 64,some 47,some 23,some 18⟩,.early 2 4 46 2 6 12),
    (⟨some 46,some 64,some 47,some 23,some 19⟩,.early 4 2 9 3 2 23),
    (⟨some 46,some 64,some 47,some 23,some 22⟩,.early 2 4 51 2 6 13),
    (⟨some 46,some 64,some 47,some 23,some 41⟩,.early 2 4 42 2 6 12),
    (⟨some 46,some 64,some 47,some 23,some 58⟩,.stop 2 3 71 (-10)),
    (⟨some 46,some 64,some 47,some 23,some 65⟩,.stop 2 2 23 (-4)),
    (⟨some 46,some 64,some 47,some 23,some 14⟩,.early 2 3 151 11 2 0)])
  (.leaf [(⟨some 46,some 64,some 50,some 23,some 5⟩,.early 3 7 33 2 7 8),
    (⟨some 46,some 64,some 50,some 23,some 14⟩,.early 7 2 76 14 3 0),
    (⟨some 46,some 64,some 50,some 23,some 56⟩,.early 2 6 15 3 7 27),
    (⟨some 46,some 64,some 50,some 23,some 22⟩,.early 7 2 139 15 3 0)])))
  (.fork .m 19
  (.leaf [(⟨some 46,some 64,some 69,some 17,some 20⟩,.stop 2 7 45 (-3)),
    (⟨some 46,some 64,some 69,some 17,some 28⟩,.stop 2 2 17 (-3)),
    (⟨some 46,some 64,some 69,some 17,some 31⟩,.stop 5 2 40 (-9)),
    (⟨some 46,some 64,some 69,some 17,some 41⟩,.stop 7 2 43 (-3)),
    (⟨some 46,some 64,some 69,some 17,some 42⟩,.stop 5 2 37 6),
    (⟨some 46,some 64,some 69,some 17,some 49⟩,.stop 2 2 15 (-3)),
    (⟨some 46,some 64,some 69,some 17,some 50⟩,.stop 2 2 15 (-3)),
    (⟨some 46,some 64,some 69,some 17,some 51⟩,.stop 2 2 15 (-3)),
    (⟨some 46,some 64,some 69,some 17,some 55⟩,.stop 5 2 38 (-7)),
    (⟨some 46,some 64,some 69,some 17,some 63⟩,.stop 5 2 38 (-7)),
    (⟨some 46,some 64,some 69,some 17,some 64⟩,.stop 5 2 38 (-9)),
    (⟨some 46,some 64,some 69,some 17,some 72⟩,.stop 2 2 50 (-6)),
    (⟨some 46,some 64,some 69,some 17,some 43⟩,.stop 2 2 179 (-12))])
  (.fork .m 23
  (.leaf [(⟨some 46,some 64,some 69,some 19,some 43⟩,.early 5 2 59 5 3 0),
    (⟨some 46,some 64,some 69,some 19,some 49⟩,.stop 2 2 15 (-3))])
  (.leaf [(⟨some 46,some 64,some 69,some 23,some 41⟩,.stop 7 2 48 (-4))])))))

theorem fastSet10p1OK : test .fast fastSet10p1=true := by decide +kernel

def fastSet10p2 : Tree :=
  (.fork .g 49
  (.fork .l 30
  (.fork .m 46
  (.leaf [(⟨some 47,some 64,some 23,some 45,some 5⟩,.stop 2 2 30 (-5)),
    (⟨some 47,some 64,some 23,some 45,some 41⟩,.stop 2 2 33 (-3)),
    (⟨some 47,some 64,some 23,some 45,some 60⟩,.early 3 5 63 7 2 0),
    (⟨some 47,some 64,some 23,some 45,some 14⟩,.drift 2 2 3 false 79 1)])
  (.fork .m 52
  (.leaf [(⟨some 47,some 64,some 23,some 46,some 5⟩,.stop 2 2 30 (-5)),
    (⟨some 47,some 64,some 23,some 46,some 14⟩,.early 5 2 63 11 3 0),
    (⟨some 47,some 64,some 23,some 46,some 15⟩,.early 2 6 12 3 2 36),
    (⟨some 47,some 64,some 23,some 46,some 30⟩,.early 3 5 44 2 7 9),
    (⟨some 47,some 64,some 23,some 46,some 60⟩,.early 2 6 35 3 5 43)])
  (.leaf [(⟨some 47,some 64,some 23,some 52,some 5⟩,.stop 2 2 32 (-5)),
    (⟨some 47,some 64,some 23,some 52,some 14⟩,.early 5 2 67 11 3 0),
    (⟨some 47,some 64,some 23,some 52,some 15⟩,.early 2 6 14 3 2 36),
    (⟨some 47,some 64,some 23,some 52,some 30⟩,.early 3 5 46 2 7 9),
    (⟨some 47,some 64,some 23,some 52,some 60⟩,.early 2 6 37 3 5 47)])))
  (.fork .l 69
  (.leaf [(⟨some 47,some 64,some 30,some 23,some 46⟩,.early 3 5 46 2 7 11),
    (⟨some 47,some 64,some 30,some 23,some 52⟩,.early 3 5 48 2 7 11)])
  (.leaf [(⟨some 47,some 64,some 69,some 17,some 19⟩,.drift 2 2 0 false 38 4),
    (⟨some 47,some 64,some 69,some 17,some 20⟩,.stop 2 5 44 (-3)),
    (⟨some 47,some 64,some 69,some 17,some 25⟩,.stop 5 2 33 (-6)),
    (⟨some 47,some 64,some 69,some 17,some 29⟩,.stop 5 2 43 (-7)),
    (⟨some 47,some 64,some 69,some 17,some 30⟩,.stop 2 2 30 (-3)),
    (⟨some 47,some 64,some 69,some 17,some 33⟩,.drift 2 2 0 false 38 4),
    (⟨some 47,some 64,some 69,some 17,some 37⟩,.stop 5 2 41 (-7)),
    (⟨some 47,some 64,some 69,some 17,some 41⟩,.drift 2 2 0 false 36 4),
    (⟨some 47,some 64,some 69,some 17,some 42⟩,.early 2 2 22 4 2 10),
    (⟨some 47,some 64,some 69,some 17,some 43⟩,.early 2 2 35 1 4 0),
    (⟨some 47,some 64,some 69,some 17,some 44⟩,.early 5 2 47 5 3 0),
    (⟨some 47,some 64,some 69,some 17,some 49⟩,.stop 2 2 26 (-3)),
    (⟨some 47,some 64,some 69,some 17,some 50⟩,.stop 2 2 26 (-3)),
    (⟨some 47,some 64,some 69,some 17,some 51⟩,.stop 2 2 34 (-3)),
    (⟨some 47,some 64,some 69,some 17,some 52⟩,.stop 5 2 43 (-7)),
    (⟨some 47,some 64,some 69,some 17,some 54⟩,.early 3 2 7 2 2 20),
    (⟨some 47,some 64,some 69,some 17,some 56⟩,.early 3 2 7 2 2 18),
    (⟨some 47,some 64,some 69,some 17,some 64⟩,.early 3 2 6 2 2 17),
    (⟨some 47,some 64,some 69,some 17,some 67⟩,.stop 2 2 40 (-3))])))
  (.fork .l 19
  (.fork .l 7
  (.leaf [(⟨some 49,some 64,some 5,some 23,some 3⟩,.stop 5 2 38 (-6)),
    (⟨some 49,some 64,some 5,some 23,some 22⟩,.stop 3 7 55 7),
    (⟨some 49,some 64,some 5,some 23,some 41⟩,.drift 2 2 10 false 19 5),
    (⟨some 49,some 64,some 5,some 23,some 43⟩,.early 4 2 10 3 2 27),
    (⟨some 49,some 64,some 5,some 23,some 45⟩,.drift 2 2 6 false 22 0),
    (⟨some 49,some 64,some 5,some 23,some 46⟩,.drift 2 2 6 false 22 0),
    (⟨some 49,some 64,some 5,some 23,some 52⟩,.drift 2 2 4 false 26 0)])
  (.fork .l 17
  (.leaf [(⟨some 49,some 64,some 7,some 23,some 3⟩,.stop 5 4 58 4),
    (⟨some 49,some 64,some 7,some 23,some 41⟩,.stop 2 2 40 5)])
  (.leaf [(⟨some 49,some 64,some 17,some 23,some 3⟩,.stop 5 2 47 (-6)),
    (⟨some 49,some 64,some 17,some 23,some 41⟩,.stop 3 2 27 (-3)),
    (⟨some 49,some 64,some 17,some 23,some 43⟩,.stop 2 2 17 (-3)),
    (⟨some 49,some 64,some 17,some 23,some 45⟩,.stop 2 2 16 (-3)),
    (⟨some 49,some 64,some 17,some 23,some 46⟩,.stop 2 2 16 (-3)),
    (⟨some 49,some 64,some 17,some 23,some 52⟩,.stop 2 2 18 (-3))])))
  (.fork .l 22
  (.leaf [(⟨some 49,some 64,some 19,some 23,some 3⟩,.stop 2 7 56 6),
    (⟨some 49,some 64,some 19,some 23,some 41⟩,.stop 3 2 26 4),
    (⟨some 49,some 64,some 19,some 23,some 22⟩,.early 11 3 135 13 3 81)])
  (.fork .l 23
  (.leaf [(⟨some 49,some 64,some 22,some 23,some 3⟩,.stop 2 5 74 7),
    (⟨some 49,some 64,some 22,some 23,some 46⟩,.early 7 2 74 2 2 57),
    (⟨some 49,some 64,some 22,some 23,some 52⟩,.early 7 2 78 2 2 65)])
  (.leaf [(⟨some 49,some 64,some 23,some 23,some 41⟩,.stop 2 2 29 (-3))])))))

theorem fastSet10p2OK : test .fast fastSet10p2=true := by decide +kernel

def fastSet10p3 : Tree :=
  (.fork .l 30
  (.fork .g 50
  (.fork .m 46
  (.fork .m 45
  (.leaf [(⟨some 49,some 64,some 23,some 43,some 5⟩,.early 4 2 10 3 2 27),
    (⟨some 49,some 64,some 23,some 43,some 14⟩,.early 4 2 10 3 2 76),
    (⟨some 49,some 64,some 23,some 43,some 17⟩,.stop 2 2 17 (-3)),
    (⟨some 49,some 64,some 23,some 43,some 18⟩,.early 3 2 25 3 3 0),
    (⟨some 49,some 64,some 23,some 43,some 41⟩,.stop 2 2 33 (-3)),
    (⟨some 49,some 64,some 23,some 43,some 56⟩,.early 3 2 7 2 2 16),
    (⟨some 49,some 64,some 23,some 43,some 65⟩,.stop 2 2 23 (-4))])
  (.leaf [(⟨some 49,some 64,some 23,some 45,some 5⟩,.stop 2 2 47 5),
    (⟨some 49,some 64,some 23,some 45,some 41⟩,.stop 2 2 38 (-3)),
    (⟨some 49,some 64,some 23,some 45,some 60⟩,.early 7 2 65 7 3 0),
    (⟨some 49,some 64,some 23,some 45,some 67⟩,.drift 2 2 0 false 53 3)]))
  (.fork .m 52
  (.leaf [(⟨some 49,some 64,some 23,some 46,some 5⟩,.drift 2 2 6 false 20 0),
    (⟨some 49,some 64,some 23,some 46,some 14⟩,.drift 2 2 6 false 20 0),
    (⟨some 49,some 64,some 23,some 46,some 30⟩,.early 5 2 16 2 2 33),
    (⟨some 49,some 64,some 23,some 46,some 45⟩,.early 5 2 18 2 2 39),
    (⟨some 49,some 64,some 23,some 46,some 60⟩,.early 2 4 50 3 5 0)])
  (.leaf [(⟨some 49,some 64,some 23,some 52,some 5⟩,.drift 2 2 4 false 24 0),
    (⟨some 49,some 64,some 23,some 52,some 14⟩,.drift 2 2 4 false 24 0),
    (⟨some 49,some 64,some 23,some 52,some 30⟩,.early 5 2 18 2 2 35),
    (⟨some 49,some 64,some 23,some 52,some 45⟩,.early 5 2 20 2 2 41),
    (⟨some 49,some 64,some 23,some 52,some 60⟩,.early 2 4 52 3 5 0)])))
  (.fork .l 8
  (.fork .l 7
  (.leaf [(⟨some 50,some 64,some 5,some 23,some 8⟩,.early 7 2 65 7 3 0),
    (⟨some 50,some 64,some 5,some 23,some 14⟩,.early 7 2 71 13 3 0),
    (⟨some 50,some 64,some 5,some 23,some 43⟩,.early 2 3 56 5 8 0),
    (⟨some 50,some 64,some 5,some 23,some 45⟩,.drift 2 2 6 false 22 0)])
  (.leaf [(⟨some 50,some 64,some 7,some 23,some 14⟩,.early 7 2 142 8 2 0)]))
  (.fork .l 17
  (.leaf [(⟨some 50,some 64,some 8,some 23,some 8⟩,.stop 2 3 83 (-10)),
    (⟨some 50,some 64,some 8,some 23,some 58⟩,.stop 2 3 63 (-10)),
    (⟨some 50,some 64,some 8,some 23,some 14⟩,.early 2 3 163 11 2 0),
    (⟨some 50,some 64,some 8,some 23,some 43⟩,.stop 2 2 108 (-9))])
  (.fork .l 19
  (.leaf [(⟨some 50,some 64,some 17,some 23,some 43⟩,.stop 2 2 17 (-3)),
    (⟨some 50,some 64,some 17,some 23,some 45⟩,.stop 2 2 16 (-3)),
    (⟨some 50,some 64,some 17,some 23,some 14⟩,.drift 7 2 8 false 160 0)])
  (.leaf [(⟨some 50,some 64,some 19,some 23,some 43⟩,.early 4 2 9 3 2 23),
    (⟨some 50,some 64,some 19,some 23,some 14⟩,.early 7 2 91 13 3 0)])))))
  (.fork .l 58
  (.fork .l 47
  (.fork .l 32
  (.leaf [(⟨some 49,some 64,some 30,some 23,some 46⟩,.early 5 2 16 2 2 33),
    (⟨some 49,some 64,some 30,some 23,some 52⟩,.early 5 2 18 2 2 35)])
  (.leaf [(⟨some 49,some 64,some 32,some 23,some 3⟩,.early 5 2 49 5 3 0),
    (⟨some 49,some 64,some 32,some 23,some 41⟩,.drift 2 2 0 false 30 3)]))
  (.fork .l 49
  (.leaf [(⟨some 49,some 64,some 47,some 23,some 41⟩,.stop 2 2 31 (-3))])
  (.leaf [(⟨some 49,some 64,some 49,some 23,some 3⟩,.stop 5 2 36 (-6)),
    (⟨some 49,some 64,some 49,some 23,some 41⟩,.stop 2 2 67 6)])))
  (.fork .l 71
  (.fork .l 69
  (.leaf [(⟨some 49,some 64,some 58,some 23,some 41⟩,.stop 2 2 32 5),
    (⟨some 49,some 64,some 58,some 23,some 45⟩,.drift 7 2 102 false 74 0)])
  (.leaf [(⟨some 49,some 64,some 69,some 23,some 41⟩,.stop 2 2 58 7)]))
  (.fork .l 72
  (.leaf [(⟨some 49,some 64,some 71,some 23,some 41⟩,.early 3 2 23 2 2 0)])
  (.leaf [(⟨some 49,some 64,some 72,some 23,some 41⟩,.early 3 2 23 2 2 12)])))))

theorem fastSet10p3OK : test .fast fastSet10p3=true := by decide +kernel

def fastSet10p4 : Tree :=
  (.fork .l 44
  (.fork .l 30
  (.fork .g 52
  (.fork .l 23
  (.leaf [(⟨some 50,some 64,some 22,some 23,some 8⟩,.early 2 6 33 2 7 82),
    (⟨some 50,some 64,some 22,some 23,some 43⟩,.early 2 4 51 2 6 13),
    (⟨some 50,some 64,some 22,some 23,some 58⟩,.stop 2 3 67 (-10))])
  (.fork .m 43
  (.leaf [(⟨some 50,some 64,some 23,some 23,some 8⟩,.stop 2 3 85 (-10)),
    (⟨some 50,some 64,some 23,some 23,some 58⟩,.stop 2 3 67 (-10)),
    (⟨some 50,some 64,some 23,some 23,some 45⟩,.early 2 3 172 2 11 12)])
  (.leaf [(⟨some 50,some 64,some 23,some 43,some 5⟩,.early 2 3 56 5 8 0),
    (⟨some 50,some 64,some 23,some 43,some 17⟩,.stop 2 2 17 (-3)),
    (⟨some 50,some 64,some 23,some 43,some 18⟩,.early 2 4 46 2 6 12),
    (⟨some 50,some 64,some 23,some 43,some 19⟩,.early 4 2 9 3 2 23),
    (⟨some 50,some 64,some 23,some 43,some 22⟩,.early 2 4 51 2 6 13),
    (⟨some 50,some 64,some 23,some 43,some 41⟩,.early 2 4 42 2 6 12),
    (⟨some 50,some 64,some 23,some 43,some 58⟩,.stop 2 3 71 (-10)),
    (⟨some 50,some 64,some 23,some 43,some 65⟩,.stop 2 2 23 (-4)),
    (⟨some 50,some 64,some 23,some 43,some 8⟩,.stop 2 2 108 (-9)),
    (⟨some 50,some 64,some 23,some 43,some 14⟩,.early 2 3 149 11 2 0),
    (⟨some 50,some 64,some 23,some 43,some 45⟩,.early 2 3 174 2 11 14)])))
  (.leaf [(⟨some 52,some 64,some 23,some 19,some 5⟩,.stop 3 2 34 9),
    (⟨some 52,some 64,some 23,some 19,some 14⟩,.early 3 2 58 6 2 0),
    (⟨some 52,some 64,some 23,some 19,some 16⟩,.early 3 2 56 6 2 0),
    (⟨some 52,some 64,some 23,some 19,some 54⟩,.stop 3 2 29 (-11)),
    (⟨some 52,some 64,some 23,some 19,some 56⟩,.stop 3 2 27 (-11)),
    (⟨some 52,some 64,some 23,some 19,some 60⟩,.stop 3 2 29 (-11)),
    (⟨some 52,some 64,some 23,some 19,some 67⟩,.early 3 3 17 3 2 25),
    (⟨some 52,some 64,some 23,some 19,some 72⟩,.drift 2 2 13 false 26 6)]))
  (.fork .l 32
  (.leaf [(⟨some 50,some 64,some 30,some 23,some 14⟩,.early 7 2 81 13 3 0)])
  (.leaf [(⟨some 50,some 64,some 32,some 23,some 14⟩,.early 7 2 79 13 3 0)])))
  (.fork .l 58
  (.fork .l 47
  (.leaf [(⟨some 50,some 64,some 44,some 23,some 14⟩,.early 7 2 71 13 3 0)])
  (.fork .l 50
  (.leaf [(⟨some 50,some 64,some 47,some 23,some 58⟩,.stop 2 3 69 (-10))])
  (.leaf [(⟨some 50,some 64,some 50,some 23,some 14⟩,.early 7 2 69 13 3 0)])))
  (.fork .l 71
  (.fork .l 69
  (.leaf [(⟨some 50,some 64,some 58,some 23,some 8⟩,.stop 2 3 85 (-10)),
    (⟨some 50,some 64,some 58,some 23,some 43⟩,.stop 2 3 69 (-10)),
    (⟨some 50,some 64,some 58,some 23,some 45⟩,.early 2 4 45 2 6 11),
    (⟨some 50,some 64,some 58,some 23,some 58⟩,.stop 2 3 65 (-10))])
  (.leaf [(⟨some 50,some 64,some 69,some 23,some 14⟩,.stop 3 7 47 (-7)),
    (⟨some 50,some 64,some 69,some 23,some 54⟩,.early 2 2 77 3 3 26)]))
  (.fork .l 72
  (.leaf [(⟨some 50,some 64,some 71,some 23,some 58⟩,.stop 3 7 53 (-15))])
  (.leaf [(⟨some 50,some 64,some 72,some 23,some 54⟩,.early 3 2 7 2 2 26)])))))

theorem fastSet10p4OK : test .fast fastSet10p4=true := by decide +kernel

def fastSet10p5 : Tree :=
  (.fork .m 43
  (.fork .l 23
  (.fork .l 22
  (.leaf [(⟨some 53,some 64,some 8,some 23,some 43⟩,.early 1 12 0 2 11 70)])
  (.leaf [(⟨some 53,some 64,some 22,some 23,some 8⟩,.stop 2 7 72 9),
    (⟨some 53,some 64,some 22,some 23,some 33⟩,.stop 2 7 64 7),
    (⟨some 53,some 64,some 22,some 23,some 41⟩,.stop 2 7 62 7),
    (⟨some 53,some 64,some 22,some 23,some 43⟩,.stop 2 5 60 7),
    (⟨some 53,some 64,some 22,some 23,some 58⟩,.stop 2 7 74 9)]))
  (.fork .g 53
  (.leaf [(⟨some 52,some 64,some 69,some 19,some 5⟩,.early 2 5 42 2 11 0),
    (⟨some 52,some 64,some 69,some 19,some 13⟩,.early 2 5 42 2 11 0),
    (⟨some 52,some 64,some 69,some 19,some 31⟩,.early 3 5 4 3 2 42),
    (⟨some 52,some 64,some 69,some 19,some 43⟩,.early 3 2 60 1 7 0),
    (⟨some 52,some 64,some 69,some 19,some 49⟩,.stop 2 2 17 (-3)),
    (⟨some 52,some 64,some 69,some 19,some 56⟩,.early 3 5 7 3 2 43),
    (⟨some 52,some 64,some 69,some 19,some 60⟩,.drift 2 2 27 false 26 7),
    (⟨some 52,some 64,some 69,some 19,some 64⟩,.early 3 5 6 3 2 42)])
  (.leaf [(⟨some 53,some 64,some 23,some 23,some 45⟩,.stop 5 2 73 (-13))])))
  (.fork .g 53
  (.fork .m 45
  (.leaf [(⟨some 52,some 64,some 23,some 43,some 5⟩,.drift 2 2 8 false 39 0),
    (⟨some 52,some 64,some 23,some 43,some 22⟩,.early 3 5 40 3 2 24),
    (⟨some 52,some 64,some 23,some 43,some 58⟩,.stop 2 3 71 (-10)),
    (⟨some 52,some 64,some 23,some 43,some 8⟩,.stop 2 2 108 (-9)),
    (⟨some 52,some 64,some 23,some 43,some 14⟩,.early 3 2 109 15 2 0)])
  (.leaf [(⟨some 52,some 64,some 23,some 45,some 60⟩,.early 2 6 35 3 5 39),
    (⟨some 52,some 64,some 23,some 45,some 47⟩,.early 2 3 176 2 11 16),
    (⟨some 52,some 64,some 23,some 45,some 5⟩,.early 3 25 290 3 35 128)]))
  (.fork .m 46
  (.fork .m 45
  (.leaf [(⟨some 53,some 64,some 23,some 43,some 22⟩,.stop 2 5 60 7),
    (⟨some 53,some 64,some 23,some 43,some 45⟩,.stop 5 2 79 (-13)),
    (⟨some 53,some 64,some 23,some 43,some 8⟩,.early 1 12 0 2 11 70),
    (⟨some 53,some 64,some 23,some 43,some 58⟩,.early 1 12 0 2 11 72)])
  (.leaf [(⟨some 53,some 64,some 23,some 45,some 45⟩,.stop 5 2 67 (-13)),
    (⟨some 53,some 64,some 23,some 45,some 47⟩,.stop 5 2 71 (-13))]))
  (.fork .m 52
  (.leaf [(⟨some 53,some 64,some 23,some 46,some 30⟩,.early 3 5 44 2 7 41),
    (⟨some 53,some 64,some 23,some 46,some 60⟩,.early 3 5 43 2 5 66)])
  (.leaf [(⟨some 53,some 64,some 23,some 52,some 30⟩,.early 3 5 46 2 7 41),
    (⟨some 53,some 64,some 23,some 52,some 60⟩,.early 3 5 47 2 5 72)])))))

theorem fastSet10p5OK : test .fast fastSet10p5=true := by decide +kernel

def fastSet10p6 : Tree :=
  (.fork .k 24
  (.fork .l 32
  (.fork .l 23
  (.fork .l 8
  (.leaf [(⟨some 59,some 2,some 7,some 23,some 8⟩,.stop 7 2 68 9),
    (⟨some 59,some 2,some 7,some 23,some 43⟩,.stop 5 2 56 7),
    (⟨some 59,some 2,some 7,some 23,some 58⟩,.stop 7 2 70 9)])
  (.fork .l 22
  (.leaf [(⟨some 59,some 2,some 8,some 23,some 43⟩,.early 1 12 0 2 11 82)])
  (.leaf [(⟨some 59,some 2,some 22,some 23,some 8⟩,.stop 7 2 63 (-1)),
    (⟨some 59,some 2,some 22,some 23,some 43⟩,.stop 5 2 51 (-1)),
    (⟨some 59,some 2,some 22,some 23,some 58⟩,.stop 7 2 65 (-1))])))
  (.fork .m 46
  (.leaf [(⟨some 59,some 2,some 23,some 43,some 7⟩,.stop 5 2 56 7),
    (⟨some 59,some 2,some 23,some 43,some 22⟩,.stop 5 2 51 (-1)),
    (⟨some 59,some 2,some 23,some 43,some 8⟩,.early 1 12 0 2 11 82),
    (⟨some 59,some 2,some 23,some 43,some 58⟩,.early 1 12 0 2 11 84)])
  (.fork .m 52
  (.leaf [(⟨some 59,some 2,some 23,some 46,some 60⟩,.stop 3 5 44 (-1))])
  (.leaf [(⟨some 59,some 2,some 23,some 52,some 60⟩,.stop 3 5 48 (-1))]))))
  (.fork .l 49
  (.fork .l 44
  (.leaf [(⟨some 59,some 2,some 32,some 23,some 45⟩,.early 3 5 81 7 2 0)])
  (.leaf [(⟨some 59,some 2,some 44,some 23,some 45⟩,.stop 3 5 32 (-1))]))
  (.fork .l 58
  (.leaf [(⟨some 59,some 2,some 49,some 23,some 54⟩,.stop 7 2 118 (-15)),
    (⟨some 59,some 2,some 49,some 23,some 56⟩,.stop 7 2 110 (-15))])
  (.leaf [(⟨some 59,some 2,some 58,some 23,some 43⟩,.early 1 12 0 2 11 84)]))))
  (.fork .l 30
  (.fork .l 23
  (.fork .l 8
  (.leaf [(⟨some 59,some 24,some 7,some 23,some 43⟩,.stop 2 5 54 8)])
  (.fork .l 22
  (.leaf [(⟨some 59,some 24,some 8,some 23,some 45⟩,.stop 2 7 68 7)])
  (.leaf [(⟨some 59,some 24,some 22,some 23,some 43⟩,.stop 2 5 58 8),
    (⟨some 59,some 24,some 22,some 23,some 45⟩,.early 2 5 65 8 2 0)])))
  (.fork .m 46
  (.fork .m 45
  (.leaf [(⟨some 59,some 24,some 23,some 43,some 7⟩,.stop 2 5 54 8),
    (⟨some 59,some 24,some 23,some 43,some 22⟩,.stop 2 5 58 8),
    (⟨some 59,some 24,some 23,some 43,some 33⟩,.stop 5 2 32 (-6)),
    (⟨some 59,some 24,some 23,some 43,some 49⟩,.stop 5 2 36 (-6))])
  (.leaf [(⟨some 59,some 24,some 23,some 45,some 8⟩,.stop 2 7 68 7),
    (⟨some 59,some 24,some 23,some 45,some 22⟩,.early 2 5 65 8 2 0)]))
  (.fork .m 52
  (.leaf [(⟨some 59,some 24,some 23,some 46,some 30⟩,.early 3 7 7 2 5 48)])
  (.leaf [(⟨some 59,some 24,some 23,some 52,some 30⟩,.early 3 7 7 2 5 50)]))))
  (.fork .l 47
  (.fork .g 59
  (.fork .l 32
  (.leaf [(⟨some 53,some 64,some 30,some 23,some 46⟩,.early 3 5 46 2 7 41),
    (⟨some 53,some 64,some 30,some 23,some 52⟩,.early 3 5 48 2 7 41)])
  (.leaf [(⟨some 53,some 64,some 32,some 23,some 41⟩,.early 2 7 55 2 8 0)]))
  (.leaf [(⟨some 59,some 24,some 30,some 23,some 46⟩,.early 3 7 7 2 5 46),
    (⟨some 59,some 24,some 30,some 23,some 52⟩,.early 3 7 7 2 5 48)]))
  (.fork .l 49
  (.leaf [(⟨some 53,some 64,some 47,some 23,some 33⟩,.early 5 4 0 2 7 54),
    (⟨some 53,some 64,some 47,some 23,some 41⟩,.early 5 4 0 2 7 52)])
  (.fork .l 58
  (.leaf [(⟨some 53,some 64,some 49,some 23,some 54⟩,.stop 7 2 116 (-15)),
    (⟨some 53,some 64,some 49,some 23,some 56⟩,.stop 7 2 110 (-15))])
  (.leaf [(⟨some 53,some 64,some 58,some 23,some 43⟩,.early 1 12 0 2 11 72)]))))))

theorem fastSet10p6OK : test .fast fastSet10p6=true := by decide +kernel

def fastSet10p7 : Tree :=
  (.fork .l 23
  (.fork .l 8
  (.leaf [(⟨some 59,some 28,some 7,some 23,some 8⟩,.stop 7 2 66 9),
    (⟨some 59,some 28,some 7,some 23,some 43⟩,.stop 5 2 54 7),
    (⟨some 59,some 28,some 7,some 23,some 58⟩,.stop 7 2 68 9)])
  (.fork .l 22
  (.leaf [(⟨some 59,some 28,some 8,some 23,some 41⟩,.stop 5 2 35 (-5)),
    (⟨some 59,some 28,some 8,some 23,some 45⟩,.drift 3 7 66 false 4 0),
    (⟨some 59,some 28,some 8,some 23,some 43⟩,.early 1 12 0 2 11 80)])
  (.leaf [(⟨some 59,some 28,some 22,some 23,some 8⟩,.stop 2 7 70 9),
    (⟨some 59,some 28,some 22,some 23,some 41⟩,.stop 7 2 54 (-4)),
    (⟨some 59,some 28,some 22,some 23,some 43⟩,.stop 2 5 58 7),
    (⟨some 59,some 28,some 22,some 23,some 45⟩,.stop 3 5 49 7),
    (⟨some 59,some 28,some 22,some 23,some 58⟩,.stop 2 7 72 9),
    (⟨some 59,some 28,some 22,some 23,some 46⟩,.early 5 2 100 7 2 162),
    (⟨some 59,some 28,some 22,some 23,some 52⟩,.early 5 2 106 7 2 166)])))
  (.fork .m 43
  (.fork .m 41
  (.leaf [(⟨some 59,some 28,some 23,some 23,some 41⟩,.stop 5 2 32 (-3)),
    (⟨some 59,some 28,some 23,some 23,some 45⟩,.stop 5 2 71 (-13))])
  (.leaf [(⟨some 59,some 28,some 23,some 41,some 5⟩,.stop 5 2 56 (-14)),
    (⟨some 59,some 28,some 23,some 41,some 8⟩,.stop 5 2 33 (-5)),
    (⟨some 59,some 28,some 23,some 41,some 22⟩,.stop 7 2 50 (-4)),
    (⟨some 59,some 28,some 23,some 41,some 27⟩,.stop 5 2 35 (-4)),
    (⟨some 59,some 28,some 23,some 41,some 30⟩,.stop 5 2 34 (-4)),
    (⟨some 59,some 28,some 23,some 41,some 32⟩,.stop 5 2 41 (-6)),
    (⟨some 59,some 28,some 23,some 41,some 41⟩,.stop 5 2 28 (-3)),
    (⟨some 59,some 28,some 23,some 41,some 44⟩,.stop 5 2 36 (-4)),
    (⟨some 59,some 28,some 23,some 41,some 45⟩,.stop 5 2 45 (-9)),
    (⟨some 59,some 28,some 23,some 41,some 47⟩,.stop 5 2 30 (-3)),
    (⟨some 59,some 28,some 23,some 41,some 49⟩,.stop 5 2 48 (-10)),
    (⟨some 59,some 28,some 23,some 41,some 50⟩,.stop 5 2 34 (-4)),
    (⟨some 59,some 28,some 23,some 41,some 53⟩,.stop 5 2 46 (-9))]))
  (.fork .m 45
  (.leaf [(⟨some 59,some 28,some 23,some 43,some 7⟩,.stop 5 2 54 7),
    (⟨some 59,some 28,some 23,some 43,some 22⟩,.stop 2 5 58 7),
    (⟨some 59,some 28,some 23,some 43,some 41⟩,.stop 5 2 36 (-3)),
    (⟨some 59,some 28,some 23,some 43,some 45⟩,.stop 5 2 77 (-13)),
    (⟨some 59,some 28,some 23,some 43,some 49⟩,.stop 5 2 47 (-5)),
    (⟨some 59,some 28,some 23,some 43,some 8⟩,.early 1 12 0 2 11 80),
    (⟨some 59,some 28,some 23,some 43,some 58⟩,.early 1 12 0 2 11 82)])
  (.leaf [(⟨some 59,some 28,some 23,some 45,some 22⟩,.stop 3 5 49 7),
    (⟨some 59,some 28,some 23,some 45,some 27⟩,.stop 2 5 52 (-11)),
    (⟨some 59,some 28,some 23,some 45,some 30⟩,.stop 5 2 32 (-9)),
    (⟨some 59,some 28,some 23,some 45,some 32⟩,.early 3 5 79 7 2 0),
    (⟨some 59,some 28,some 23,some 45,some 41⟩,.stop 5 2 28 (-8)),
    (⟨some 59,some 28,some 23,some 45,some 44⟩,.early 3 7 31 2 7 32),
    (⟨some 59,some 28,some 23,some 45,some 45⟩,.stop 5 2 65 (-13)),
    (⟨some 59,some 28,some 23,some 45,some 47⟩,.stop 5 2 69 (-13)),
    (⟨some 59,some 28,some 23,some 45,some 49⟩,.stop 5 2 38 (-12)),
    (⟨some 59,some 28,some 23,some 45,some 50⟩,.early 3 7 31 2 7 30)]))))

theorem fastSet10p7OK : test .fast fastSet10p7=true := by decide +kernel

def fastSet10 : Tree := (.both (.both (.both fastSet10p0 fastSet10p1) (.both fastSet10p2 fastSet10p3)) (.both (.both fastSet10p4 fastSet10p5) (.both fastSet10p6 fastSet10p7)))

theorem fastSet10OK : test .fast fastSet10=true :=
  (combine (combine (combine fastSet10p0OK fastSet10p1OK) (combine fastSet10p2OK fastSet10p3OK)) (combine (combine fastSet10p4OK fastSet10p5OK) (combine fastSet10p6OK fastSet10p7OK)))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.fastSet10p0OK
#print axioms Goldbach18.Tree65.fastSet10p1OK
#print axioms Goldbach18.Tree65.fastSet10p2OK
#print axioms Goldbach18.Tree65.fastSet10p3OK
#print axioms Goldbach18.Tree65.fastSet10p4OK
#print axioms Goldbach18.Tree65.fastSet10p5OK
#print axioms Goldbach18.Tree65.fastSet10p6OK
#print axioms Goldbach18.Tree65.fastSet10p7OK
#print axioms Goldbach18.Tree65.fastSet10OK
