import Tree65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 RMask64

def fastSet09p0 : Tree :=
  (.fork .l 49
  (.leaf [(⟨some 36,some 64,some 47,some 23,some 8⟩,.stop 3 2 78 (-10)),
    (⟨some 36,some 64,some 47,some 23,some 22⟩,.early 5 2 41 2 2 21),
    (⟨some 36,some 64,some 47,some 23,some 54⟩,.stop 3 2 70 (-10)),
    (⟨some 36,some 64,some 47,some 23,some 56⟩,.stop 3 2 68 (-10)),
    (⟨some 36,some 64,some 47,some 23,some 58⟩,.stop 3 2 82 (-10)),
    (⟨some 36,some 64,some 47,some 23,some 14⟩,.early 2 2 73 7 3 161),
    (⟨some 36,some 64,some 47,some 23,some 18⟩,.drift 7 2 8 false 112 0),
    (⟨some 36,some 64,some 47,some 23,some 41⟩,.drift 7 2 8 false 126 0)])
  (.fork .l 50
  (.leaf [(⟨some 36,some 64,some 49,some 23,some 54⟩,.stop 3 2 80 (-11)),
    (⟨some 36,some 64,some 49,some 23,some 56⟩,.stop 3 2 76 (-11)),
    (⟨some 36,some 64,some 49,some 23,some 8⟩,.early 2 2 171 3 10 0),
    (⟨some 36,some 64,some 49,some 23,some 14⟩,.drift 7 2 8 false 113 0),
    (⟨some 36,some 64,some 49,some 23,some 18⟩,.early 2 2 99 2 9 0),
    (⟨some 36,some 64,some 49,some 23,some 41⟩,.early 2 2 103 3 8 0),
    (⟨some 36,some 64,some 49,some 23,some 58⟩,.early 2 2 149 4 9 0)])
  (.leaf [(⟨some 36,some 64,some 50,some 23,some 56⟩,.stop 3 2 74 (-11)),
    (⟨some 36,some 64,some 50,some 23,some 14⟩,.early 7 2 96 14 3 0),
    (⟨some 36,some 64,some 50,some 23,some 22⟩,.early 7 2 156 14 3 0)])))

theorem fastSet09p0OK : test .fast fastSet09p0=true := by decide +kernel

def fastSet09p1 : Tree :=
  (.fork .m 43
  (.fork .l 22
  (.fork .l 8
  (.leaf [(⟨some 38,some 64,some 7,some 23,some 22⟩,.stop 3 2 92 (-10))])
  (.leaf [(⟨some 38,some 64,some 8,some 23,some 8⟩,.stop 3 2 72 (-10)),
    (⟨some 38,some 64,some 8,some 23,some 22⟩,.early 7 2 60 1 9 0),
    (⟨some 38,some 64,some 8,some 23,some 43⟩,.stop 3 2 74 (-10)),
    (⟨some 38,some 64,some 8,some 23,some 54⟩,.stop 3 2 72 (-10)),
    (⟨some 38,some 64,some 8,some 23,some 56⟩,.stop 3 2 70 (-10)),
    (⟨some 38,some 64,some 8,some 23,some 58⟩,.stop 3 2 74 (-10))]))
  (.fork .g 38
  (.leaf [(⟨some 36,some 64,some 58,some 23,some 8⟩,.stop 3 2 76 (-10)),
    (⟨some 36,some 64,some 58,some 23,some 22⟩,.early 7 2 64 1 9 0),
    (⟨some 36,some 64,some 58,some 23,some 43⟩,.stop 3 2 80 (-10)),
    (⟨some 36,some 64,some 58,some 23,some 54⟩,.stop 3 2 76 (-10)),
    (⟨some 36,some 64,some 58,some 23,some 56⟩,.stop 3 2 74 (-10)),
    (⟨some 36,some 64,some 58,some 23,some 58⟩,.stop 3 2 78 (-10)),
    (⟨some 36,some 64,some 58,some 23,some 14⟩,.early 2 4 147 5 3 0),
    (⟨some 36,some 64,some 58,some 23,some 16⟩,.early 2 4 145 5 3 0),
    (⟨some 36,some 64,some 58,some 23,some 41⟩,.drift 2 2 3 false 100 4)])
  (.fork .l 23
  (.leaf [(⟨some 38,some 64,some 22,some 23,some 8⟩,.early 2 2 73 5 2 0),
    (⟨some 38,some 64,some 22,some 23,some 22⟩,.stop 3 2 80 (-10)),
    (⟨some 38,some 64,some 22,some 23,some 43⟩,.stop 3 2 82 (-10)),
    (⟨some 38,some 64,some 22,some 23,some 46⟩,.early 2 6 84 3 7 50),
    (⟨some 38,some 64,some 22,some 23,some 58⟩,.early 2 2 75 5 2 0)])
  (.leaf [(⟨some 38,some 64,some 23,some 23,some 8⟩,.stop 3 2 74 (-10)),
    (⟨some 38,some 64,some 23,some 23,some 22⟩,.stop 3 2 82 (-10)),
    (⟨some 38,some 64,some 23,some 23,some 58⟩,.stop 3 2 78 (-10))]))))
  (.fork .m 46
  (.fork .m 45
  (.leaf [(⟨some 38,some 64,some 23,some 43,some 8⟩,.stop 3 2 76 (-10)),
    (⟨some 38,some 64,some 23,some 43,some 22⟩,.stop 3 2 84 (-10)),
    (⟨some 38,some 64,some 23,some 43,some 33⟩,.early 2 6 56 2 8 0),
    (⟨some 38,some 64,some 23,some 43,some 41⟩,.early 2 6 54 2 8 0),
    (⟨some 38,some 64,some 23,some 43,some 58⟩,.stop 3 2 80 (-10))])
  (.leaf [(⟨some 38,some 64,some 23,some 45,some 14⟩,.early 2 6 78 8 8 0)]))
  (.fork .m 52
  (.leaf [(⟨some 38,some 64,some 23,some 46,some 14⟩,.early 5 2 63 11 3 0),
    (⟨some 38,some 64,some 23,some 46,some 30⟩,.early 2 6 34 3 5 44)])
  (.leaf [(⟨some 38,some 64,some 23,some 52,some 14⟩,.early 5 2 65 11 3 0),
    (⟨some 38,some 64,some 23,some 52,some 30⟩,.early 2 6 34 3 5 46)]))))

theorem fastSet09p1OK : test .fast fastSet09p1=true := by decide +kernel

def fastSet09p2 : Tree :=
  (.fork .l 44
  (.fork .g 40
  (.fork .l 32
  (.leaf [(⟨some 38,some 64,some 30,some 23,some 46⟩,.early 2 6 36 3 5 46),
    (⟨some 38,some 64,some 30,some 23,some 52⟩,.early 2 6 36 3 5 48),
    (⟨some 38,some 64,some 30,some 23,some 56⟩,.stop 3 2 84 (-11)),
    (⟨some 38,some 64,some 30,some 23,some 22⟩,.early 7 2 146 14 3 0)])
  (.leaf [(⟨some 38,some 64,some 32,some 23,some 56⟩,.stop 3 2 82 (-11)),
    (⟨some 38,some 64,some 32,some 23,some 22⟩,.early 7 2 144 14 3 0)]))
  (.fork .l 8
  (.leaf [(⟨some 40,some 64,some 7,some 23,some 22⟩,.early 5 2 76 7 2 56)])
  (.leaf [(⟨some 40,some 64,some 8,some 23,some 8⟩,.stop 2 3 83 (-10)),
    (⟨some 40,some 64,some 8,some 23,some 22⟩,.stop 7 2 68 6),
    (⟨some 40,some 64,some 8,some 23,some 43⟩,.stop 2 3 85 (-10)),
    (⟨some 40,some 64,some 8,some 23,some 58⟩,.stop 2 3 85 (-10))])))
  (.fork .l 49
  (.fork .l 47
  (.leaf [(⟨some 38,some 64,some 44,some 23,some 56⟩,.stop 3 2 74 (-11)),
    (⟨some 38,some 64,some 44,some 23,some 22⟩,.early 7 2 136 14 3 0)])
  (.leaf [(⟨some 38,some 64,some 47,some 23,some 8⟩,.stop 3 2 76 (-10)),
    (⟨some 38,some 64,some 47,some 23,some 22⟩,.stop 3 2 84 (-10)),
    (⟨some 38,some 64,some 47,some 23,some 54⟩,.stop 3 2 68 (-10)),
    (⟨some 38,some 64,some 47,some 23,some 56⟩,.stop 3 2 66 (-10)),
    (⟨some 38,some 64,some 47,some 23,some 58⟩,.stop 3 2 80 (-10))]))
  (.fork .l 50
  (.leaf [(⟨some 38,some 64,some 49,some 23,some 56⟩,.early 2 2 33 3 3 7),
    (⟨some 38,some 64,some 49,some 23,some 58⟩,.early 3 2 77 5 2 55),
    (⟨some 38,some 64,some 49,some 23,some 8⟩,.drift 2 2 17 false 140 0)])
  (.fork .l 58
  (.leaf [(⟨some 38,some 64,some 50,some 23,some 56⟩,.stop 3 2 72 (-11)),
    (⟨some 38,some 64,some 50,some 23,some 22⟩,.early 7 2 134 14 3 0)])
  (.leaf [(⟨some 38,some 64,some 58,some 23,some 8⟩,.stop 3 2 74 (-10)),
    (⟨some 38,some 64,some 58,some 23,some 22⟩,.early 7 2 62 1 9 0),
    (⟨some 38,some 64,some 58,some 23,some 43⟩,.stop 3 2 78 (-10)),
    (⟨some 38,some 64,some 58,some 23,some 54⟩,.stop 3 2 74 (-10)),
    (⟨some 38,some 64,some 58,some 23,some 56⟩,.stop 3 2 72 (-10)),
    (⟨some 38,some 64,some 58,some 23,some 58⟩,.stop 3 2 76 (-10))])))))

theorem fastSet09p2OK : test .fast fastSet09p2=true := by decide +kernel

def fastSet09p3 : Tree :=
  (.fork .m 43
  (.fork .l 30
  (.fork .l 23
  (.leaf [(⟨some 40,some 64,some 22,some 23,some 8⟩,.early 2 2 75 5 2 0),
    (⟨some 40,some 64,some 22,some 23,some 22⟩,.early 5 2 76 7 2 44),
    (⟨some 40,some 64,some 22,some 23,some 43⟩,.early 5 2 80 7 2 46),
    (⟨some 40,some 64,some 22,some 23,some 58⟩,.early 2 2 77 5 2 0)])
  (.leaf [(⟨some 40,some 64,some 23,some 23,some 8⟩,.stop 2 3 85 (-10)),
    (⟨some 40,some 64,some 23,some 23,some 22⟩,.early 5 2 76 7 2 46),
    (⟨some 40,some 64,some 23,some 23,some 58⟩,.stop 2 2 101 (-11))]))
  (.fork .l 47
  (.leaf [(⟨some 40,some 64,some 30,some 23,some 46⟩,.early 2 6 38 3 5 46),
    (⟨some 40,some 64,some 30,some 23,some 52⟩,.early 2 6 38 3 5 48)])
  (.fork .l 49
  (.leaf [(⟨some 40,some 64,some 47,some 23,some 22⟩,.early 5 2 76 7 2 48),
    (⟨some 40,some 64,some 47,some 23,some 8⟩,.stop 2 2 97 (-11)),
    (⟨some 40,some 64,some 47,some 23,some 58⟩,.stop 2 2 105 (-11))])
  (.leaf [(⟨some 40,some 64,some 49,some 23,some 56⟩,.early 2 2 35 3 3 7),
    (⟨some 40,some 64,some 49,some 23,some 8⟩,.drift 2 2 19 false 142 0),
    (⟨some 40,some 64,some 49,some 23,some 58⟩,.drift 2 2 19 false 132 0)]))))
  (.fork .m 46
  (.fork .m 45
  (.leaf [(⟨some 40,some 64,some 23,some 43,some 14⟩,.early 3 2 14 5 2 56),
    (⟨some 40,some 64,some 23,some 43,some 16⟩,.early 3 2 14 5 2 54),
    (⟨some 40,some 64,some 23,some 43,some 22⟩,.early 5 2 80 7 2 48),
    (⟨some 40,some 64,some 23,some 43,some 33⟩,.early 2 6 58 2 8 0),
    (⟨some 40,some 64,some 23,some 43,some 41⟩,.early 2 6 56 2 8 0),
    (⟨some 40,some 64,some 23,some 43,some 67⟩,.early 3 2 14 5 2 54),
    (⟨some 40,some 64,some 23,some 43,some 8⟩,.stop 2 2 97 (-11)),
    (⟨some 40,some 64,some 23,some 43,some 58⟩,.stop 2 2 105 (-11))])
  (.leaf [(⟨some 40,some 64,some 23,some 45,some 14⟩,.early 2 6 82 8 8 0),
    (⟨some 40,some 64,some 23,some 45,some 60⟩,.early 2 6 4 3 5 32)]))
  (.fork .m 52
  (.leaf [(⟨some 40,some 64,some 23,some 46,some 14⟩,.early 5 2 65 11 3 0),
    (⟨some 40,some 64,some 23,some 46,some 30⟩,.early 2 6 36 3 5 44)])
  (.leaf [(⟨some 40,some 64,some 23,some 52,some 14⟩,.early 5 2 67 11 3 0),
    (⟨some 40,some 64,some 23,some 52,some 30⟩,.early 2 6 36 3 5 46)]))))

theorem fastSet09p3OK : test .fast fastSet09p3=true := by decide +kernel

def fastSet09p4 : Tree :=
  (.fork .l 44
  (.fork .g 44
  (.fork .m 23
  (.fork .m 19
  (.leaf [(⟨some 43,some 64,some 23,some 5,some 8⟩,.stop 2 2 60 (-8)),
    (⟨some 43,some 64,some 23,some 5,some 49⟩,.stop 3 5 75 (-12)),
    (⟨some 43,some 64,some 23,some 5,some 58⟩,.stop 2 2 64 (-8))])
  (.leaf [(⟨some 43,some 64,some 23,some 19,some 8⟩,.stop 2 2 80 (-8)),
    (⟨some 43,some 64,some 23,some 19,some 58⟩,.stop 2 2 84 (-8))]))
  (.fork .m 43
  (.leaf [(⟨some 43,some 64,some 23,some 23,some 8⟩,.stop 2 2 56 (-8)),
    (⟨some 43,some 64,some 23,some 23,some 58⟩,.stop 2 2 60 (-8))])
  (.fork .m 45
  (.leaf [(⟨some 43,some 64,some 23,some 43,some 8⟩,.stop 2 2 58 (-8)),
    (⟨some 43,some 64,some 23,some 43,some 58⟩,.stop 2 2 62 (-8))])
  (.leaf [(⟨some 43,some 64,some 23,some 45,some 8⟩,.early 2 3 41 4 2 0),
    (⟨some 43,some 64,some 23,some 45,some 58⟩,.early 2 3 43 4 2 0)]))))
  (.fork .l 7
  (.leaf [(⟨some 44,some 64,some 5,some 23,some 8⟩,.early 7 2 67 7 3 0),
    (⟨some 44,some 64,some 5,some 23,some 14⟩,.early 7 2 75 13 3 0),
    (⟨some 44,some 64,some 5,some 23,some 43⟩,.early 2 4 74 2 6 28),
    (⟨some 44,some 64,some 5,some 23,some 45⟩,.early 3 5 57 7 2 0),
    (⟨some 44,some 64,some 5,some 23,some 46⟩,.early 2 4 75 2 6 29),
    (⟨some 44,some 64,some 5,some 23,some 52⟩,.early 2 4 77 2 6 31)])
  (.leaf [(⟨some 44,some 64,some 7,some 23,some 14⟩,.early 7 2 144 8 2 0)])))
  (.fork .l 49
  (.fork .l 47
  (.leaf [(⟨some 43,some 64,some 44,some 23,some 14⟩,.early 7 2 75 13 3 0),
    (⟨some 43,some 64,some 44,some 23,some 22⟩,.early 2 4 53 2 6 15),
    (⟨some 43,some 64,some 44,some 23,some 56⟩,.early 3 7 29 2 7 18)])
  (.leaf [(⟨some 43,some 64,some 47,some 23,some 8⟩,.stop 2 2 58 (-8)),
    (⟨some 43,some 64,some 47,some 23,some 17⟩,.early 2 2 37 1 4 0),
    (⟨some 43,some 64,some 47,some 23,some 22⟩,.early 2 4 38 2 6 12),
    (⟨some 43,some 64,some 47,some 23,some 33⟩,.drift 2 2 0 false 31 4),
    (⟨some 43,some 64,some 47,some 23,some 41⟩,.drift 2 2 0 false 29 4),
    (⟨some 43,some 64,some 47,some 23,some 58⟩,.stop 2 2 62 (-8))]))
  (.fork .g 43
  (.leaf [(⟨some 40,some 64,some 58,some 23,some 8⟩,.stop 2 3 85 (-10)),
    (⟨some 40,some 64,some 58,some 23,some 22⟩,.stop 7 2 70 6),
    (⟨some 40,some 64,some 58,some 23,some 43⟩,.stop 2 2 101 (-11)),
    (⟨some 40,some 64,some 58,some 23,some 58⟩,.stop 2 2 97 (-11))])
  (.fork .l 50
  (.leaf [(⟨some 43,some 64,some 49,some 23,some 3⟩,.stop 5 2 38 (-6)),
    (⟨some 43,some 64,some 49,some 23,some 5⟩,.stop 3 5 75 (-12)),
    (⟨some 43,some 64,some 49,some 23,some 41⟩,.stop 2 2 73 6),
    (⟨some 43,some 64,some 49,some 23,some 56⟩,.early 3 2 7 2 2 16),
    (⟨some 43,some 64,some 49,some 23,some 65⟩,.stop 2 2 23 (-4)),
    (⟨some 43,some 64,some 49,some 23,some 14⟩,.drift 2 2 3 false 79 1)])
  (.leaf [(⟨some 43,some 64,some 50,some 23,some 14⟩,.early 7 2 71 13 3 0),
    (⟨some 43,some 64,some 50,some 23,some 22⟩,.early 2 4 51 2 6 13),
    (⟨some 43,some 64,some 50,some 23,some 56⟩,.early 3 7 27 2 7 16)])))))

theorem fastSet09p4OK : test .fast fastSet09p4=true := by decide +kernel

def fastSet09p5 : Tree :=
  (.fork .l 23
  (.fork .l 19
  (.leaf [(⟨some 44,some 64,some 8,some 23,some 3⟩,.early 2 2 38 3 3 12),
    (⟨some 44,some 64,some 8,some 23,some 8⟩,.stop 2 3 85 (-10)),
    (⟨some 44,some 64,some 8,some 23,some 58⟩,.stop 2 3 65 (-10)),
    (⟨some 44,some 64,some 8,some 23,some 14⟩,.early 2 3 167 11 2 0),
    (⟨some 44,some 64,some 8,some 23,some 43⟩,.stop 2 2 110 (-9))])
  (.fork .l 22
  (.leaf [(⟨some 44,some 64,some 19,some 23,some 14⟩,.early 7 2 95 13 3 0)])
  (.leaf [(⟨some 44,some 64,some 22,some 23,some 3⟩,.early 2 2 75 5 2 0),
    (⟨some 44,some 64,some 22,some 23,some 8⟩,.early 2 6 35 2 7 84),
    (⟨some 44,some 64,some 22,some 23,some 43⟩,.early 2 4 53 2 6 15),
    (⟨some 44,some 64,some 22,some 23,some 46⟩,.early 2 6 60 3 7 50),
    (⟨some 44,some 64,some 22,some 23,some 52⟩,.early 2 6 62 3 7 56),
    (⟨some 44,some 64,some 22,some 23,some 58⟩,.stop 2 3 69 (-10))])))
  (.fork .m 43
  (.leaf [(⟨some 44,some 64,some 23,some 23,some 58⟩,.stop 2 3 69 (-10)),
    (⟨some 44,some 64,some 23,some 23,some 45⟩,.early 2 3 174 2 11 14)])
  (.fork .m 46
  (.leaf [(⟨some 44,some 64,some 23,some 43,some 5⟩,.early 2 4 74 2 6 28),
    (⟨some 44,some 64,some 23,some 43,some 17⟩,.stop 2 2 19 (-3)),
    (⟨some 44,some 64,some 23,some 43,some 18⟩,.early 2 4 48 2 6 14),
    (⟨some 44,some 64,some 23,some 43,some 22⟩,.early 2 4 53 2 6 15),
    (⟨some 44,some 64,some 23,some 43,some 41⟩,.early 2 4 44 2 6 14),
    (⟨some 44,some 64,some 23,some 43,some 58⟩,.stop 2 3 73 (-10)),
    (⟨some 44,some 64,some 23,some 43,some 65⟩,.stop 2 2 25 (-4)),
    (⟨some 44,some 64,some 23,some 43,some 8⟩,.stop 2 2 110 (-9)),
    (⟨some 44,some 64,some 23,some 43,some 14⟩,.early 2 3 153 11 2 0),
    (⟨some 44,some 64,some 23,some 43,some 45⟩,.early 2 3 176 2 11 16)])
  (.leaf [(⟨some 44,some 64,some 23,some 46,some 5⟩,.early 2 4 75 2 6 29),
    (⟨some 44,some 64,some 23,some 46,some 14⟩,.drift 2 2 8 false 22 0),
    (⟨some 44,some 64,some 23,some 46,some 30⟩,.early 2 6 4 3 5 38),
    (⟨some 44,some 64,some 23,some 46,some 45⟩,.early 2 4 53 2 6 15),
    (⟨some 44,some 64,some 23,some 46,some 60⟩,.early 3 5 43 2 5 36)]))))

theorem fastSet09p5OK : test .fast fastSet09p5=true := by decide +kernel

def fastSet09p6 : Tree :=
  (.fork .l 47
  (.fork .g 45
  (.fork .l 32
  (.fork .l 30
  (.leaf [(⟨some 44,some 64,some 23,some 52,some 5⟩,.early 2 4 77 2 6 31),
    (⟨some 44,some 64,some 23,some 52,some 14⟩,.drift 2 2 6 false 26 0),
    (⟨some 44,some 64,some 23,some 52,some 30⟩,.early 2 6 4 3 5 40),
    (⟨some 44,some 64,some 23,some 52,some 45⟩,.early 2 4 55 2 6 17),
    (⟨some 44,some 64,some 23,some 52,some 60⟩,.early 3 5 47 2 5 38)])
  (.leaf [(⟨some 44,some 64,some 30,some 23,some 14⟩,.early 7 2 83 13 3 0),
    (⟨some 44,some 64,some 30,some 23,some 46⟩,.early 2 6 4 3 5 38),
    (⟨some 44,some 64,some 30,some 23,some 52⟩,.early 2 6 4 3 5 40)]))
  (.fork .l 44
  (.leaf [(⟨some 44,some 64,some 32,some 23,some 14⟩,.early 7 2 81 13 3 0)])
  (.leaf [(⟨some 44,some 64,some 44,some 23,some 14⟩,.early 7 2 73 13 3 0)])))
  (.fork .l 22
  (.leaf [(⟨some 45,some 64,some 5,some 23,some 4⟩,.early 4 2 1 3 2 24),
    (⟨some 45,some 64,some 5,some 23,some 5⟩,.drift 2 2 8 false 21 0),
    (⟨some 45,some 64,some 5,some 23,some 8⟩,.stop 2 2 53 6),
    (⟨some 45,some 64,some 5,some 23,some 14⟩,.drift 2 2 9 false 21 1),
    (⟨some 45,some 64,some 5,some 23,some 16⟩,.early 3 2 47 2 4 0),
    (⟨some 45,some 64,some 5,some 23,some 17⟩,.stop 3 2 29 (-3)),
    (⟨some 45,some 64,some 5,some 23,some 18⟩,.drift 2 2 11 false 18 3),
    (⟨some 45,some 64,some 5,some 23,some 19⟩,.stop 3 2 28 4),
    (⟨some 45,some 64,some 5,some 23,some 33⟩,.stop 3 2 28 1),
    (⟨some 45,some 64,some 5,some 23,some 41⟩,.stop 2 2 32 (-3)),
    (⟨some 45,some 64,some 5,some 23,some 43⟩,.drift 2 2 6 false 23 0),
    (⟨some 45,some 64,some 5,some 23,some 45⟩,.drift 2 2 7 false 22 0),
    (⟨some 45,some 64,some 5,some 23,some 46⟩,.drift 2 2 7 false 22 0),
    (⟨some 45,some 64,some 5,some 23,some 52⟩,.drift 2 2 5 false 24 0),
    (⟨some 45,some 64,some 5,some 23,some 54⟩,.early 3 2 25 4 2 0),
    (⟨some 45,some 64,some 5,some 23,some 56⟩,.stop 2 2 63 6),
    (⟨some 45,some 64,some 5,some 23,some 58⟩,.stop 2 2 37 6),
    (⟨some 45,some 64,some 5,some 23,some 65⟩,.stop 3 2 35 (-4)),
    (⟨some 45,some 64,some 5,some 23,some 67⟩,.stop 2 2 35 6),
    (⟨some 45,some 64,some 5,some 23,some 70⟩,.drift 3 2 23 false 1 0),
    (⟨some 45,some 64,some 5,some 23,some 22⟩,.early 5 2 46 11 2 26)])
  (.fork .l 23
  (.leaf [(⟨some 45,some 64,some 22,some 23,some 5⟩,.drift 7 2 28 false 17 1),
    (⟨some 45,some 64,some 22,some 23,some 33⟩,.stop 7 2 93 7),
    (⟨some 45,some 64,some 22,some 23,some 41⟩,.stop 7 2 91 7)])
  (.leaf [(⟨some 45,some 64,some 23,some 5,some 5⟩,.drift 2 2 10 false 21 0),
    (⟨some 45,some 64,some 23,some 5,some 22⟩,.stop 3 5 51 7),
    (⟨some 45,some 64,some 23,some 5,some 27⟩,.stop 3 2 28 (-4)),
    (⟨some 45,some 64,some 23,some 5,some 30⟩,.stop 5 2 34 (-9)),
    (⟨some 45,some 64,some 23,some 5,some 44⟩,.early 3 7 33 2 7 10),
    (⟨some 45,some 64,some 23,some 5,some 45⟩,.drift 3 2 20 false 19 0),
    (⟨some 45,some 64,some 23,some 5,some 47⟩,.drift 2 2 10 false 23 0),
    (⟨some 45,some 64,some 23,some 5,some 50⟩,.early 3 7 33 2 7 10),
    (⟨some 45,some 64,some 23,some 5,some 60⟩,.early 3 5 63 7 2 0)]))))
  (.fork .l 58
  (.fork .l 49
  (.leaf [(⟨some 44,some 64,some 47,some 23,some 58⟩,.stop 2 3 71 (-10))])
  (.fork .l 50
  (.leaf [(⟨some 44,some 64,some 49,some 23,some 3⟩,.early 1 7 0 5 3 62)])
  (.leaf [(⟨some 44,some 64,some 50,some 23,some 14⟩,.early 7 2 71 13 3 0)])))
  (.fork .l 71
  (.fork .l 69
  (.leaf [(⟨some 44,some 64,some 58,some 23,some 3⟩,.early 2 2 40 3 3 12),
    (⟨some 44,some 64,some 58,some 23,some 43⟩,.stop 2 3 71 (-10)),
    (⟨some 44,some 64,some 58,some 23,some 45⟩,.early 2 4 47 2 6 13),
    (⟨some 44,some 64,some 58,some 23,some 58⟩,.stop 2 3 67 (-10))])
  (.leaf [(⟨some 44,some 64,some 69,some 23,some 3⟩,.stop 5 2 75 (-11)),
    (⟨some 44,some 64,some 69,some 23,some 14⟩,.stop 3 7 49 (-7)),
    (⟨some 44,some 64,some 69,some 23,some 54⟩,.early 2 2 81 3 3 26)]))
  (.fork .l 72
  (.leaf [(⟨some 44,some 64,some 71,some 23,some 3⟩,.stop 5 2 55 (-11))])
  (.leaf [(⟨some 44,some 64,some 72,some 23,some 54⟩,.early 3 2 7 2 2 28)])))))

theorem fastSet09p6OK : test .fast fastSet09p6=true := by decide +kernel

def fastSet09p7 : Tree :=
  (.fork .l 30
  (.fork .m 43
  (.fork .m 19
  (.leaf [(⟨some 45,some 64,some 23,some 17,some 5⟩,.stop 3 2 29 (-3)),
    (⟨some 45,some 64,some 23,some 17,some 27⟩,.stop 2 2 22 (-3)),
    (⟨some 45,some 64,some 23,some 17,some 47⟩,.stop 2 2 17 (-3)),
    (⟨some 45,some 64,some 23,some 17,some 60⟩,.stop 2 2 24 (-3))])
  (.fork .m 23
  (.leaf [(⟨some 45,some 64,some 23,some 19,some 5⟩,.stop 3 2 28 4)])
  (.leaf [(⟨some 45,some 64,some 23,some 23,some 5⟩,.drift 2 2 8 false 23 0),
    (⟨some 45,some 64,some 23,some 23,some 14⟩,.early 4 2 10 3 2 72)])))
  (.fork .m 46
  (.fork .m 45
  (.leaf [(⟨some 45,some 64,some 23,some 43,some 5⟩,.drift 2 2 6 false 25 0),
    (⟨some 45,some 64,some 23,some 43,some 14⟩,.early 4 2 10 3 2 74)])
  (.leaf [(⟨some 45,some 64,some 23,some 45,some 60⟩,.early 3 5 61 7 2 0)]))
  (.fork .m 52
  (.leaf [(⟨some 45,some 64,some 23,some 46,some 5⟩,.drift 2 2 7 false 24 1),
    (⟨some 45,some 64,some 23,some 46,some 30⟩,.early 3 7 42 2 5 57)])
  (.leaf [(⟨some 45,some 64,some 23,some 52,some 5⟩,.drift 2 2 5 false 26 0),
    (⟨some 45,some 64,some 23,some 52,some 30⟩,.early 3 7 42 2 5 59)]))))
  (.fork .l 47
  (.fork .l 44
  (.leaf [(⟨some 45,some 64,some 30,some 23,some 5⟩,.stop 5 2 34 (-9)),
    (⟨some 45,some 64,some 30,some 23,some 22⟩,.early 5 2 14 2 2 11),
    (⟨some 45,some 64,some 30,some 23,some 46⟩,.early 3 7 42 2 5 57),
    (⟨some 45,some 64,some 30,some 23,some 52⟩,.early 3 7 42 2 5 59),
    (⟨some 45,some 64,some 30,some 23,some 14⟩,.early 3 11 53 3 2 200),
    (⟨some 45,some 64,some 30,some 23,some 56⟩,.stop 2 2 156 (-12))])
  (.leaf [(⟨some 45,some 64,some 44,some 23,some 5⟩,.early 3 7 33 2 7 8),
    (⟨some 45,some 64,some 44,some 23,some 14⟩,.drift 2 2 3 false 117 0),
    (⟨some 45,some 64,some 44,some 23,some 22⟩,.early 5 3 81 5 2 129)]))
  (.fork .l 50
  (.leaf [(⟨some 45,some 64,some 47,some 23,some 5⟩,.drift 2 2 8 false 25 0),
    (⟨some 45,some 64,some 47,some 23,some 14⟩,.early 4 2 10 3 2 74),
    (⟨some 45,some 64,some 47,some 23,some 17⟩,.stop 2 2 17 (-3)),
    (⟨some 45,some 64,some 47,some 23,some 18⟩,.early 3 2 25 3 3 0),
    (⟨some 45,some 64,some 47,some 23,some 41⟩,.stop 2 2 35 (-3)),
    (⟨some 45,some 64,some 47,some 23,some 56⟩,.early 3 2 7 2 2 16),
    (⟨some 45,some 64,some 47,some 23,some 65⟩,.stop 2 2 23 (-4))])
  (.leaf [(⟨some 45,some 64,some 50,some 23,some 5⟩,.early 3 7 33 2 7 8),
    (⟨some 45,some 64,some 50,some 23,some 14⟩,.drift 2 2 3 false 113 0),
    (⟨some 45,some 64,some 50,some 23,some 22⟩,.early 5 3 81 5 2 125)]))))

theorem fastSet09p7OK : test .fast fastSet09p7=true := by decide +kernel

def fastSet09 : Tree := (.both (.both (.both fastSet09p0 fastSet09p1) (.both fastSet09p2 fastSet09p3)) (.both (.both fastSet09p4 fastSet09p5) (.both fastSet09p6 fastSet09p7)))

theorem fastSet09OK : test .fast fastSet09=true :=
  (combine (combine (combine fastSet09p0OK fastSet09p1OK) (combine fastSet09p2OK fastSet09p3OK)) (combine (combine fastSet09p4OK fastSet09p5OK) (combine fastSet09p6OK fastSet09p7OK)))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.fastSet09p0OK
#print axioms Goldbach18.Tree65.fastSet09p1OK
#print axioms Goldbach18.Tree65.fastSet09p2OK
#print axioms Goldbach18.Tree65.fastSet09p3OK
#print axioms Goldbach18.Tree65.fastSet09p4OK
#print axioms Goldbach18.Tree65.fastSet09p5OK
#print axioms Goldbach18.Tree65.fastSet09p6OK
#print axioms Goldbach18.Tree65.fastSet09p7OK
#print axioms Goldbach18.Tree65.fastSet09OK
