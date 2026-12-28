import Tree65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 RMask64

def midSet06p0 : Tree :=
  (.fork .l 30
  (.fork .l 23
  (.fork .l 8
  (.leaf [(⟨some 25,some 64,some 7,some 23,some 19⟩,.stop 7 2 42 (-8)),
    (⟨some 25,some 64,some 7,some 23,some 32⟩,.stop 5 2 44 (-3)),
    (⟨some 25,some 64,some 7,some 23,some 46⟩,.stop 5 2 38 (-3)),
    (⟨some 25,some 64,some 7,some 23,some 47⟩,.stop 3 5 34 (-10)),
    (⟨some 25,some 64,some 7,some 23,some 48⟩,.stop 2 5 60 7),
    (⟨some 25,some 64,some 7,some 23,some 60⟩,.early 5 3 6 2 5 44)])
  (.fork .l 22
  (.leaf [(⟨some 25,some 64,some 8,some 23,some 30⟩,.stop 5 2 68 (-6)),
    (⟨some 25,some 64,some 8,some 23,some 32⟩,.stop 5 2 64 (-6)),
    (⟨some 25,some 64,some 8,some 23,some 45⟩,.stop 5 2 46 (-5)),
    (⟨some 25,some 64,some 8,some 23,some 46⟩,.stop 5 2 60 (-6)),
    (⟨some 25,some 64,some 8,some 23,some 47⟩,.stop 5 4 56 4),
    (⟨some 25,some 64,some 8,some 23,some 48⟩,.early 1 12 0 2 11 68)])
  (.leaf [(⟨some 25,some 64,some 22,some 23,some 19⟩,.stop 2 7 70 7),
    (⟨some 25,some 64,some 22,some 23,some 48⟩,.stop 5 4 53 5),
    (⟨some 25,some 64,some 22,some 23,some 60⟩,.stop 5 2 191 7)])))
  (.fork .m 46
  (.leaf [(⟨some 25,some 64,some 23,some 43,some 2⟩,.stop 5 2 22 (-6)),
    (⟨some 25,some 64,some 23,some 43,some 10⟩,.stop 5 2 46 (-6)),
    (⟨some 25,some 64,some 23,some 43,some 12⟩,.stop 5 2 48 (-6)),
    (⟨some 25,some 64,some 23,some 43,some 17⟩,.stop 5 2 52 (-6)),
    (⟨some 25,some 64,some 23,some 43,some 18⟩,.stop 5 2 28 (-5)),
    (⟨some 25,some 64,some 23,some 43,some 23⟩,.early 4 3 0 2 5 48),
    (⟨some 25,some 64,some 23,some 43,some 26⟩,.stop 5 2 50 (-6)),
    (⟨some 25,some 64,some 23,some 43,some 33⟩,.stop 5 2 44 (-5)),
    (⟨some 25,some 64,some 23,some 43,some 35⟩,.stop 5 2 48 (-6)),
    (⟨some 25,some 64,some 23,some 43,some 41⟩,.stop 5 2 42 (-5)),
    (⟨some 25,some 64,some 23,some 43,some 52⟩,.stop 2 5 64 8),
    (⟨some 25,some 64,some 23,some 43,some 62⟩,.stop 5 2 46 (-6)),
    (⟨some 25,some 64,some 23,some 43,some 65⟩,.stop 5 2 30 (-5)),
    (⟨some 25,some 64,some 23,some 43,some 70⟩,.stop 5 2 48 (-6))])
  (.fork .m 52
  (.leaf [(⟨some 25,some 64,some 23,some 46,some 67⟩,.early 3 5 46 2 7 45)])
  (.leaf [(⟨some 25,some 64,some 23,some 52,some 67⟩,.early 3 5 48 2 7 45)]))))
  (.fork .l 44
  (.fork .l 32
  (.leaf [(⟨some 25,some 64,some 30,some 23,some 19⟩,.early 2 7 61 2 8 0),
    (⟨some 25,some 64,some 30,some 23,some 47⟩,.early 2 7 61 2 8 0),
    (⟨some 25,some 64,some 30,some 23,some 60⟩,.early 2 5 122 5 5 0)])
  (.leaf [(⟨some 25,some 64,some 32,some 23,some 19⟩,.early 2 7 59 2 8 0),
    (⟨some 25,some 64,some 32,some 23,some 32⟩,.stop 5 2 56 (-10)),
    (⟨some 25,some 64,some 32,some 23,some 46⟩,.stop 5 2 52 (-10)),
    (⟨some 25,some 64,some 32,some 23,some 60⟩,.early 5 2 162 8 4 0)]))
  (.fork .g 25
  (.leaf [(⟨some 23,some 64,some 50,some 5,some 30⟩,.early 3 7 37 2 7 14),
    (⟨some 23,some 64,some 50,some 5,some 32⟩,.early 3 7 35 2 7 12),
    (⟨some 23,some 64,some 50,some 5,some 45⟩,.early 3 7 33 2 7 10),
    (⟨some 23,some 64,some 50,some 5,some 46⟩,.early 3 7 33 2 7 10),
    (⟨some 23,some 64,some 50,some 5,some 48⟩,.early 5 2 41 5 3 0),
    (⟨some 23,some 64,some 50,some 5,some 50⟩,.early 3 7 53 4 7 0)])
  (.leaf [(⟨some 25,some 64,some 44,some 23,some 60⟩,.early 5 2 189 5 8 0)]))))

theorem midSet06p0OK : test .mid midSet06p0=true := by decide +kernel

def midSet06p1 : Tree :=
  (.fork .l 23
  (.fork .g 32
  (.fork .l 8
  (.leaf [(⟨some 30,some 64,some 7,some 23,some 41⟩,.early 5 2 50 7 2 28),
    (⟨some 30,some 64,some 7,some 23,some 47⟩,.drift 3 5 11 true 11 1),
    (⟨some 30,some 64,some 7,some 23,some 48⟩,.drift 3 5 11 true 11 1),
    (⟨some 30,some 64,some 7,some 23,some 5⟩,.drift 2 2 65 false 49 2)])
  (.fork .l 22
  (.leaf [(⟨some 30,some 64,some 8,some 23,some 5⟩,.early 5 2 62 7 2 26),
    (⟨some 30,some 64,some 8,some 23,some 32⟩,.early 5 2 56 7 2 24),
    (⟨some 30,some 64,some 8,some 23,some 46⟩,.early 5 2 54 7 2 24),
    (⟨some 30,some 64,some 8,some 23,some 47⟩,.early 3 5 52 2 7 0)])
  (.leaf [(⟨some 30,some 64,some 22,some 23,some 5⟩,.drift 2 3 20 false 21 0)])))
  (.fork .l 8
  (.leaf [(⟨some 32,some 64,some 7,some 23,some 41⟩,.early 5 2 50 7 2 28),
    (⟨some 32,some 64,some 7,some 23,some 47⟩,.drift 3 5 13 true 9 3),
    (⟨some 32,some 64,some 7,some 23,some 48⟩,.drift 3 5 13 true 9 3),
    (⟨some 32,some 64,some 7,some 23,some 5⟩,.drift 2 2 61 false 43 0)])
  (.fork .l 22
  (.leaf [(⟨some 32,some 64,some 8,some 23,some 5⟩,.early 5 2 58 7 2 26),
    (⟨some 32,some 64,some 8,some 23,some 32⟩,.early 5 2 54 7 2 24),
    (⟨some 32,some 64,some 8,some 23,some 46⟩,.early 5 2 52 7 2 24),
    (⟨some 32,some 64,some 8,some 23,some 47⟩,.early 3 5 50 2 7 0)])
  (.leaf [(⟨some 32,some 64,some 22,some 23,some 5⟩,.drift 2 3 18 false 19 0)]))))
  (.fork .g 30
  (.fork .l 50
  (.fork .l 49
  (.leaf [(⟨some 25,some 64,some 47,some 23,some 19⟩,.early 5 4 0 2 7 56)])
  (.leaf [(⟨some 25,some 64,some 49,some 23,some 19⟩,.early 7 3 56 7 5 60),
    (⟨some 25,some 64,some 49,some 23,some 47⟩,.early 4 3 0 2 5 48)]))
  (.fork .l 58
  (.leaf [(⟨some 25,some 64,some 50,some 23,some 60⟩,.early 5 2 179 5 8 0)])
  (.leaf [(⟨some 25,some 64,some 58,some 23,some 45⟩,.stop 5 2 36 (-5)),
    (⟨some 25,some 64,some 58,some 23,some 48⟩,.early 1 12 0 2 11 70)])))
  (.fork .m 43
  (.fork .l 47
  (.leaf [(⟨some 30,some 64,some 23,some 23,some 5⟩,.drift 2 3 17 false 31 0),
    (⟨some 30,some 64,some 23,some 23,some 45⟩,.drift 2 2 33 false 99 0)])
  (.fork .l 58
  (.leaf [(⟨some 30,some 64,some 47,some 23,some 5⟩,.drift 2 3 17 false 33 0),
    (⟨some 30,some 64,some 47,some 23,some 41⟩,.stop 3 2 51 (-5))])
  (.leaf [(⟨some 30,some 64,some 58,some 23,some 5⟩,.stop 5 2 50 (-7)),
    (⟨some 30,some 64,some 58,some 23,some 45⟩,.stop 2 3 38 (-4))])))
  (.fork .m 46
  (.leaf [(⟨some 30,some 64,some 23,some 43,some 5⟩,.drift 2 3 17 false 33 0),
    (⟨some 30,some 64,some 23,some 43,some 17⟩,.stop 2 3 29 (-3)),
    (⟨some 30,some 64,some 23,some 43,some 19⟩,.early 2 6 74 2 8 0),
    (⟨some 30,some 64,some 23,some 43,some 27⟩,.early 2 6 74 2 8 0),
    (⟨some 30,some 64,some 23,some 43,some 52⟩,.early 2 2 63 3 3 24),
    (⟨some 30,some 64,some 23,some 43,some 45⟩,.drift 2 2 31 false 101 0)])
  (.fork .m 52
  (.leaf [(⟨some 30,some 64,some 23,some 46,some 5⟩,.drift 5 2 13 false 32 1),
    (⟨some 30,some 64,some 23,some 46,some 27⟩,.stop 5 2 47 (-3)),
    (⟨some 30,some 64,some 23,some 46,some 45⟩,.early 5 2 73 9 3 0)])
  (.leaf [(⟨some 30,some 64,some 23,some 52,some 5⟩,.early 3 2 32 5 2 13),
    (⟨some 30,some 64,some 23,some 52,some 27⟩,.stop 5 2 51 (-3)),
    (⟨some 30,some 64,some 23,some 52,some 45⟩,.early 5 2 75 9 3 0)]))))))

theorem midSet06p1OK : test .mid midSet06p1=true := by decide +kernel

def midSet06p2 : Tree :=
  (.fork .m 43
  (.fork .l 30
  (.fork .l 23
  (.fork .l 22
  (.leaf [(⟨some 34,some 64,some 8,some 23,some 32⟩,.early 5 2 79 7 2 33),
    (⟨some 34,some 64,some 8,some 23,some 46⟩,.early 5 2 75 7 2 31)])
  (.leaf [(⟨some 34,some 64,some 22,some 23,some 19⟩,.early 7 3 83 2 7 54)]))
  (.fork .g 34
  (.leaf [(⟨some 32,some 64,some 23,some 23,some 5⟩,.drift 2 3 15 false 27 0),
    (⟨some 32,some 64,some 23,some 23,some 45⟩,.drift 2 2 31 false 97 0)])
  (.leaf [(⟨some 34,some 64,some 23,some 23,some 45⟩,.drift 5 2 6 false 97 0)])))
  (.fork .g 34
  (.fork .l 58
  (.leaf [(⟨some 32,some 64,some 47,some 23,some 5⟩,.drift 2 3 15 false 29 0),
    (⟨some 32,some 64,some 47,some 23,some 41⟩,.stop 3 2 49 (-5))])
  (.leaf [(⟨some 32,some 64,some 58,some 23,some 5⟩,.stop 5 2 48 (-7)),
    (⟨some 32,some 64,some 58,some 23,some 45⟩,.stop 2 3 36 (-4))]))
  (.fork .l 44
  (.leaf [(⟨some 34,some 64,some 30,some 23,some 19⟩,.stop 2 2 68 (-4)),
    (⟨some 34,some 64,some 30,some 23,some 41⟩,.stop 2 2 66 (-4)),
    (⟨some 34,some 64,some 30,some 23,some 47⟩,.stop 2 2 68 (-4)),
    (⟨some 34,some 64,some 30,some 23,some 60⟩,.drift 2 2 4 false 89 5)])
  (.leaf [(⟨some 34,some 64,some 44,some 23,some 41⟩,.stop 2 2 113 (-6)),
    (⟨some 34,some 64,some 44,some 23,some 60⟩,.stop 2 2 208 11)]))))
  (.fork .g 34
  (.fork .m 46
  (.leaf [(⟨some 32,some 64,some 23,some 43,some 5⟩,.drift 2 3 15 false 29 0),
    (⟨some 32,some 64,some 23,some 43,some 17⟩,.stop 2 3 27 (-3)),
    (⟨some 32,some 64,some 23,some 43,some 19⟩,.early 2 6 72 2 8 0),
    (⟨some 32,some 64,some 23,some 43,some 52⟩,.early 2 2 61 3 3 24),
    (⟨some 32,some 64,some 23,some 43,some 45⟩,.drift 2 2 29 false 99 0)])
  (.fork .m 52
  (.leaf [(⟨some 32,some 64,some 23,some 46,some 5⟩,.drift 5 2 13 false 28 1),
    (⟨some 32,some 64,some 23,some 46,some 45⟩,.early 5 2 71 9 3 0)])
  (.leaf [(⟨some 32,some 64,some 23,some 52,some 5⟩,.early 3 2 28 5 2 13),
    (⟨some 32,some 64,some 23,some 52,some 45⟩,.early 5 2 73 9 3 0)])))
  (.fork .m 46
  (.fork .m 45
  (.leaf [(⟨some 34,some 64,some 23,some 43,some 5⟩,.stop 5 2 66 (-7)),
    (⟨some 34,some 64,some 23,some 43,some 27⟩,.stop 5 2 36 (-7)),
    (⟨some 34,some 64,some 23,some 43,some 52⟩,.early 2 2 63 3 3 24),
    (⟨some 34,some 64,some 23,some 43,some 45⟩,.drift 5 2 6 false 99 0)])
  (.leaf [(⟨some 34,some 64,some 23,some 45,some 19⟩,.early 2 6 85 3 10 0),
    (⟨some 34,some 64,some 23,some 45,some 45⟩,.drift 5 2 6 false 95 0)]))
  (.fork .m 52
  (.leaf [(⟨some 34,some 64,some 23,some 46,some 5⟩,.early 3 5 35 5 4 0),
    (⟨some 34,some 64,some 23,some 46,some 45⟩,.early 5 2 75 9 3 0),
    (⟨some 34,some 64,some 23,some 46,some 67⟩,.early 2 6 5 3 5 25)])
  (.leaf [(⟨some 34,some 64,some 23,some 52,some 5⟩,.early 3 5 37 5 4 0),
    (⟨some 34,some 64,some 23,some 52,some 45⟩,.early 5 2 77 9 3 0),
    (⟨some 34,some 64,some 23,some 52,some 67⟩,.early 2 6 5 3 5 27)])))))

theorem midSet06p2OK : test .mid midSet06p2=true := by decide +kernel

def midSet06p3 : Tree :=
  (.fork .l 30
  (.fork .m 43
  (.fork .l 22
  (.leaf [(⟨some 36,some 64,some 8,some 23,some 32⟩,.early 5 2 77 7 2 33),
    (⟨some 36,some 64,some 8,some 23,some 46⟩,.early 5 2 73 7 2 31)])
  (.fork .l 23
  (.leaf [(⟨some 36,some 64,some 22,some 23,some 19⟩,.early 7 3 81 2 7 52)])
  (.leaf [(⟨some 36,some 64,some 23,some 23,some 45⟩,.drift 5 2 6 false 95 0)])))
  (.fork .m 46
  (.fork .m 45
  (.leaf [(⟨some 36,some 64,some 23,some 43,some 5⟩,.stop 5 2 64 (-7)),
    (⟨some 36,some 64,some 23,some 43,some 52⟩,.early 2 2 61 3 3 24),
    (⟨some 36,some 64,some 23,some 43,some 45⟩,.drift 5 2 6 false 97 0)])
  (.leaf [(⟨some 36,some 64,some 23,some 45,some 5⟩,.early 2 6 85 4 9 0),
    (⟨some 36,some 64,some 23,some 45,some 19⟩,.early 2 6 83 3 10 0),
    (⟨some 36,some 64,some 23,some 45,some 45⟩,.drift 5 2 6 false 93 0)]))
  (.fork .m 52
  (.leaf [(⟨some 36,some 64,some 23,some 46,some 5⟩,.early 3 5 33 5 4 0),
    (⟨some 36,some 64,some 23,some 46,some 45⟩,.early 5 2 73 9 3 0),
    (⟨some 36,some 64,some 23,some 46,some 67⟩,.early 2 6 4 3 5 26)])
  (.leaf [(⟨some 36,some 64,some 23,some 52,some 5⟩,.early 3 5 35 5 4 0),
    (⟨some 36,some 64,some 23,some 52,some 45⟩,.early 5 2 75 9 3 0),
    (⟨some 36,some 64,some 23,some 52,some 67⟩,.early 2 6 4 3 5 28)]))))
  (.fork .l 49
  (.fork .g 36
  (.leaf [(⟨some 34,some 64,some 47,some 23,some 41⟩,.stop 2 2 80 (-10)),
    (⟨some 34,some 64,some 47,some 23,some 23⟩,.drift 7 2 8 false 116 0)])
  (.fork .l 44
  (.leaf [(⟨some 36,some 64,some 30,some 23,some 19⟩,.stop 2 2 66 (-4)),
    (⟨some 36,some 64,some 30,some 23,some 41⟩,.stop 2 2 64 (-4)),
    (⟨some 36,some 64,some 30,some 23,some 47⟩,.stop 2 2 66 (-4)),
    (⟨some 36,some 64,some 30,some 23,some 60⟩,.drift 2 2 4 false 89 3)])
  (.leaf [(⟨some 36,some 64,some 44,some 23,some 41⟩,.stop 2 2 111 (-6)),
    (⟨some 36,some 64,some 44,some 23,some 60⟩,.stop 2 2 204 11)])))
  (.fork .l 50
  (.leaf [(⟨some 34,some 64,some 49,some 23,some 23⟩,.early 2 2 103 2 9 0),
    (⟨some 34,some 64,some 49,some 23,some 47⟩,.early 2 2 105 2 9 0)])
  (.fork .l 58
  (.leaf [(⟨some 34,some 64,some 50,some 23,some 41⟩,.stop 2 2 111 (-6)),
    (⟨some 34,some 64,some 50,some 23,some 60⟩,.stop 2 2 202 11)])
  (.leaf [(⟨some 34,some 64,some 58,some 23,some 45⟩,.stop 2 6 44 (-4))])))))

theorem midSet06p3OK : test .mid midSet06p3=true := by decide +kernel

def midSet06p4 : Tree :=
  (.fork .l 23
  (.fork .g 40
  (.fork .l 8
  (.leaf [(⟨some 38,some 64,some 7,some 23,some 32⟩,.stop 5 2 50 (-6)),
    (⟨some 38,some 64,some 7,some 23,some 46⟩,.stop 5 2 44 (-6))])
  (.fork .l 22
  (.leaf [(⟨some 38,some 64,some 8,some 23,some 30⟩,.early 2 6 82 6 6 0),
    (⟨some 38,some 64,some 8,some 23,some 32⟩,.early 2 6 78 6 6 0),
    (⟨some 38,some 64,some 8,some 23,some 46⟩,.early 2 6 74 6 6 0)])
  (.leaf [(⟨some 38,some 64,some 22,some 23,some 48⟩,.early 3 5 52 2 7 0)])))
  (.fork .l 8
  (.leaf [(⟨some 40,some 64,some 7,some 23,some 32⟩,.stop 5 2 52 (-6)),
    (⟨some 40,some 64,some 7,some 23,some 46⟩,.stop 5 2 46 (-6)),
    (⟨some 40,some 64,some 7,some 23,some 47⟩,.stop 3 5 44 (-12))])
  (.leaf [(⟨some 40,some 64,some 8,some 23,some 30⟩,.early 5 2 77 7 2 35),
    (⟨some 40,some 64,some 8,some 23,some 32⟩,.early 2 6 82 6 6 0),
    (⟨some 40,some 64,some 8,some 23,some 46⟩,.early 2 6 78 6 6 0)])))
  (.fork .l 30
  (.fork .m 45
  (.fork .g 40
  (.fork .m 43
  (.leaf [(⟨some 38,some 64,some 23,some 23,some 45⟩,.drift 2 2 23 false 89 0)])
  (.leaf [(⟨some 38,some 64,some 23,some 43,some 17⟩,.stop 5 2 62 (-6)),
    (⟨some 38,some 64,some 23,some 43,some 19⟩,.early 2 6 56 2 8 0),
    (⟨some 38,some 64,some 23,some 43,some 52⟩,.early 2 2 53 3 3 24),
    (⟨some 38,some 64,some 23,some 43,some 45⟩,.drift 2 2 21 false 91 0)]))
  (.leaf [(⟨some 40,some 64,some 23,some 23,some 45⟩,.drift 2 2 25 false 91 0)]))
  (.fork .m 46
  (.leaf [(⟨some 38,some 64,some 23,some 45,some 45⟩,.early 2 6 74 6 8 0),
    (⟨some 38,some 64,some 23,some 45,some 5⟩,.stop 5 2 90 (-7)),
    (⟨some 38,some 64,some 23,some 45,some 13⟩,.stop 5 2 90 (-7))])
  (.fork .m 52
  (.leaf [(⟨some 38,some 64,some 23,some 46,some 5⟩,.early 3 5 31 5 4 0),
    (⟨some 38,some 64,some 23,some 46,some 45⟩,.early 5 2 59 9 3 0),
    (⟨some 38,some 64,some 23,some 46,some 67⟩,.early 2 6 34 3 5 46)])
  (.leaf [(⟨some 38,some 64,some 23,some 52,some 5⟩,.early 3 5 33 5 4 0),
    (⟨some 38,some 64,some 23,some 52,some 45⟩,.early 5 2 61 9 3 0),
    (⟨some 38,some 64,some 23,some 52,some 67⟩,.early 2 6 34 3 5 48)]))))
  (.fork .l 49
  (.fork .g 38
  (.leaf [(⟨some 36,some 64,some 47,some 23,some 41⟩,.stop 2 2 78 (-10)),
    (⟨some 36,some 64,some 47,some 23,some 23⟩,.drift 7 2 8 false 114 0)])
  (.leaf [(⟨some 38,some 64,some 30,some 23,some 47⟩,.early 2 6 54 2 8 0)]))
  (.fork .l 50
  (.leaf [(⟨some 36,some 64,some 49,some 23,some 23⟩,.early 2 2 101 2 9 0),
    (⟨some 36,some 64,some 49,some 23,some 47⟩,.early 2 2 103 2 9 0)])
  (.fork .l 58
  (.leaf [(⟨some 36,some 64,some 50,some 23,some 41⟩,.stop 2 2 109 (-6)),
    (⟨some 36,some 64,some 50,some 23,some 60⟩,.stop 2 2 198 11)])
  (.leaf [(⟨some 36,some 64,some 58,some 23,some 45⟩,.stop 2 6 42 (-4))]))))))

theorem midSet06p4OK : test .mid midSet06p4=true := by decide +kernel

def midSet06p5 : Tree :=
  (.fork .m 43
  (.fork .l 44
  (.fork .g 43
  (.leaf [(⟨some 40,some 64,some 30,some 23,some 47⟩,.early 2 6 56 2 8 0)])
  (.fork .g 44
  (.fork .m 23
  (.leaf [(⟨some 43,some 64,some 23,some 5,some 49⟩,.stop 3 5 63 (-6)),
    (⟨some 43,some 64,some 23,some 5,some 52⟩,.early 2 2 58 5 2 0)])
  (.leaf [(⟨some 43,some 64,some 23,some 23,some 45⟩,.stop 2 2 60 (-10))]))
  (.leaf [(⟨some 44,some 64,some 5,some 23,some 32⟩,.early 3 5 78 3 2 25),
    (⟨some 44,some 64,some 5,some 23,some 45⟩,.stop 2 3 65 (-7)),
    (⟨some 44,some 64,some 5,some 23,some 46⟩,.early 3 5 76 3 2 25),
    (⟨some 44,some 64,some 5,some 23,some 48⟩,.early 5 2 43 5 3 0)])))
  (.fork .l 49
  (.fork .l 47
  (.leaf [(⟨some 43,some 64,some 44,some 23,some 28⟩,.early 5 2 43 5 3 0),
    (⟨some 43,some 64,some 44,some 23,some 41⟩,.stop 2 2 72 (-10)),
    (⟨some 43,some 64,some 44,some 23,some 60⟩,.early 2 3 78 5 3 0)])
  (.leaf [(⟨some 43,some 64,some 47,some 23,some 2⟩,.early 2 2 64 5 2 0),
    (⟨some 43,some 64,some 47,some 23,some 19⟩,.drift 2 2 0 false 31 4),
    (⟨some 43,some 64,some 47,some 23,some 27⟩,.stop 2 2 35 (-7)),
    (⟨some 43,some 64,some 47,some 23,some 28⟩,.early 2 2 58 5 2 0),
    (⟨some 43,some 64,some 47,some 23,some 33⟩,.drift 2 2 0 false 31 4),
    (⟨some 43,some 64,some 47,some 23,some 41⟩,.drift 2 2 0 false 29 4)]))
  (.fork .l 50
  (.leaf [(⟨some 43,some 64,some 49,some 23,some 10⟩,.stop 5 2 64 (-9)),
    (⟨some 43,some 64,some 49,some 23,some 12⟩,.stop 5 2 68 (-9)),
    (⟨some 43,some 64,some 49,some 23,some 18⟩,.stop 2 2 24 (-4)),
    (⟨some 43,some 64,some 49,some 23,some 19⟩,.stop 2 2 79 6),
    (⟨some 43,some 64,some 49,some 23,some 26⟩,.stop 2 2 37 (-9)),
    (⟨some 43,some 64,some 49,some 23,some 28⟩,.stop 2 2 29 4),
    (⟨some 43,some 64,some 49,some 23,some 65⟩,.stop 2 2 25 (-4)),
    (⟨some 43,some 64,some 49,some 23,some 27⟩,.early 5 9 0 3 11 64)])
  (.leaf [(⟨some 43,some 64,some 50,some 23,some 28⟩,.early 5 2 41 5 3 0),
    (⟨some 43,some 64,some 50,some 23,some 41⟩,.stop 2 2 70 (-10)),
    (⟨some 43,some 64,some 50,some 23,some 60⟩,.early 2 3 74 5 3 0)]))))
  (.fork .g 43
  (.fork .m 46
  (.fork .m 45
  (.leaf [(⟨some 40,some 64,some 23,some 43,some 19⟩,.early 2 6 58 2 8 0),
    (⟨some 40,some 64,some 23,some 43,some 52⟩,.early 3 2 14 5 2 60),
    (⟨some 40,some 64,some 23,some 43,some 45⟩,.drift 2 2 23 false 93 0)])
  (.leaf [(⟨some 40,some 64,some 23,some 45,some 45⟩,.early 2 6 78 6 8 0)]))
  (.fork .m 52
  (.leaf [(⟨some 40,some 64,some 23,some 46,some 45⟩,.early 5 2 61 9 3 0),
    (⟨some 40,some 64,some 23,some 46,some 67⟩,.early 2 6 36 3 5 46)])
  (.leaf [(⟨some 40,some 64,some 23,some 52,some 45⟩,.early 5 2 63 9 3 0),
    (⟨some 40,some 64,some 23,some 52,some 67⟩,.early 2 6 36 3 5 48)])))
  (.fork .m 46
  (.fork .m 45
  (.leaf [(⟨some 43,some 64,some 23,some 43,some 45⟩,.stop 2 2 62 (-10)),
    (⟨some 43,some 64,some 23,some 43,some 52⟩,.early 2 2 52 5 2 0)])
  (.leaf [(⟨some 43,some 64,some 23,some 45,some 45⟩,.stop 2 2 59 (-9))]))
  (.fork .m 52
  (.leaf [(⟨some 43,some 64,some 23,some 46,some 45⟩,.drift 2 2 11 false 26 2)])
  (.leaf [(⟨some 43,some 64,some 23,some 52,some 45⟩,.drift 2 2 9 false 28 0)])))))

theorem midSet06p5OK : test .mid midSet06p5=true := by decide +kernel

def midSet06p6 : Tree :=
  (.fork .g 45
  (.fork .l 30
  (.fork .l 23
  (.fork .l 8
  (.leaf [(⟨some 44,some 64,some 7,some 23,some 47⟩,.early 1 6 0 5 2 36),
    (⟨some 44,some 64,some 7,some 23,some 48⟩,.early 1 8 0 7 2 50),
    (⟨some 44,some 64,some 7,some 23,some 32⟩,.drift 2 2 70 false 136 0),
    (⟨some 44,some 64,some 7,some 23,some 46⟩,.drift 2 2 68 false 128 0)])
  (.leaf [(⟨some 44,some 64,some 8,some 23,some 47⟩,.early 2 2 38 3 3 12),
    (⟨some 44,some 64,some 8,some 23,some 32⟩,.drift 2 2 84 false 166 8),
    (⟨some 44,some 64,some 8,some 23,some 46⟩,.drift 2 2 82 false 158 8)]))
  (.fork .m 46
  (.leaf [(⟨some 44,some 64,some 23,some 43,some 10⟩,.early 2 4 48 2 6 14),
    (⟨some 44,some 64,some 23,some 43,some 12⟩,.early 2 4 48 2 6 14),
    (⟨some 44,some 64,some 23,some 43,some 17⟩,.stop 2 2 19 (-3)),
    (⟨some 44,some 64,some 23,some 43,some 18⟩,.stop 2 2 26 (-4)),
    (⟨some 44,some 64,some 23,some 43,some 19⟩,.early 2 4 44 2 6 14),
    (⟨some 44,some 64,some 23,some 43,some 23⟩,.early 2 4 49 2 6 15),
    (⟨some 44,some 64,some 23,some 43,some 41⟩,.stop 2 2 72 (-10)),
    (⟨some 44,some 64,some 23,some 43,some 52⟩,.early 2 2 57 3 3 24),
    (⟨some 44,some 64,some 23,some 43,some 65⟩,.stop 2 2 27 (-4))])
  (.fork .m 52
  (.leaf [(⟨some 44,some 64,some 23,some 46,some 45⟩,.drift 2 2 8 false 22 0),
    (⟨some 44,some 64,some 23,some 46,some 67⟩,.early 2 6 4 3 5 40)])
  (.leaf [(⟨some 44,some 64,some 23,some 52,some 45⟩,.drift 2 2 6 false 26 0),
    (⟨some 44,some 64,some 23,some 52,some 67⟩,.early 2 6 4 3 5 42)]))))
  (.fork .l 49
  (.leaf [(⟨some 44,some 64,some 30,some 23,some 47⟩,.early 2 4 43 2 6 13)])
  (.fork .l 58
  (.leaf [(⟨some 44,some 64,some 49,some 23,some 47⟩,.stop 2 7 60 5)])
  (.leaf [(⟨some 44,some 64,some 58,some 23,some 45⟩,.stop 2 2 28 (-4))]))))
  (.fork .m 23
  (.fork .m 17
  (.leaf [(⟨some 45,some 64,some 23,some 5,some 5⟩,.drift 2 2 10 false 21 0),
    (⟨some 45,some 64,some 23,some 5,some 45⟩,.drift 2 2 11 false 19 1),
    (⟨some 45,some 64,some 23,some 5,some 49⟩,.stop 2 2 42 2),
    (⟨some 45,some 64,some 23,some 5,some 52⟩,.early 3 2 45 4 2 0),
    (⟨some 45,some 64,some 23,some 5,some 67⟩,.stop 5 2 38 (-9))])
  (.fork .m 19
  (.leaf [(⟨some 45,some 64,some 23,some 17,some 5⟩,.stop 3 2 29 (-3))])
  (.leaf [(⟨some 45,some 64,some 23,some 19,some 5⟩,.stop 3 2 28 5)])))
  (.fork .l 22
  (.leaf [(⟨some 45,some 64,some 5,some 23,some 5⟩,.drift 2 2 8 false 21 0),
    (⟨some 45,some 64,some 5,some 23,some 10⟩,.stop 2 2 46 (-4)),
    (⟨some 45,some 64,some 5,some 23,some 12⟩,.stop 2 2 48 (-4)),
    (⟨some 45,some 64,some 5,some 23,some 17⟩,.stop 3 2 29 (-3)),
    (⟨some 45,some 64,some 5,some 23,some 18⟩,.stop 3 2 36 (-4)),
    (⟨some 45,some 64,some 5,some 23,some 19⟩,.stop 2 2 34 (-3)),
    (⟨some 45,some 64,some 5,some 23,some 23⟩,.drift 2 2 9 false 20 1),
    (⟨some 45,some 64,some 5,some 23,some 26⟩,.drift 2 2 7 false 23 0),
    (⟨some 45,some 64,some 5,some 23,some 27⟩,.drift 2 2 7 false 23 0),
    (⟨some 45,some 64,some 5,some 23,some 30⟩,.stop 3 2 28 (-3)),
    (⟨some 45,some 64,some 5,some 23,some 32⟩,.drift 2 2 6 false 24 0),
    (⟨some 45,some 64,some 5,some 23,some 33⟩,.stop 3 2 28 2),
    (⟨some 45,some 64,some 5,some 23,some 35⟩,.stop 3 2 28 4),
    (⟨some 45,some 64,some 5,some 23,some 41⟩,.stop 2 2 39 3),
    (⟨some 45,some 64,some 5,some 23,some 45⟩,.drift 2 2 7 false 22 0),
    (⟨some 45,some 64,some 5,some 23,some 46⟩,.drift 2 2 7 false 22 0),
    (⟨some 45,some 64,some 5,some 23,some 60⟩,.stop 3 2 41 (-4)),
    (⟨some 45,some 64,some 5,some 23,some 62⟩,.stop 3 2 26 4),
    (⟨some 45,some 64,some 5,some 23,some 65⟩,.stop 3 2 37 (-4)),
    (⟨some 45,some 64,some 5,some 23,some 70⟩,.drift 3 2 23 false 1 0)])
  (.fork .l 23
  (.leaf [(⟨some 45,some 64,some 22,some 23,some 5⟩,.drift 7 2 30 false 17 1)])
  (.leaf [(⟨some 45,some 64,some 23,some 23,some 5⟩,.drift 2 2 8 false 23 0),
    (⟨some 45,some 64,some 23,some 23,some 45⟩,.drift 2 2 8 false 21 0)])))))

theorem midSet06p6OK : test .mid midSet06p6=true := by decide +kernel

def midSet06p7 : Tree :=
  (.fork .l 30
  (.fork .m 45
  (.fork .g 46
  (.leaf [(⟨some 45,some 64,some 23,some 43,some 5⟩,.drift 2 2 6 false 25 0),
    (⟨some 45,some 64,some 23,some 43,some 45⟩,.drift 2 2 6 false 23 0),
    (⟨some 45,some 64,some 23,some 43,some 52⟩,.early 2 2 39 1 4 0)])
  (.leaf [(⟨some 46,some 64,some 5,some 23,some 5⟩,.drift 2 2 8 false 21 0),
    (⟨some 46,some 64,some 5,some 23,some 17⟩,.stop 3 2 29 (-3)),
    (⟨some 46,some 64,some 5,some 23,some 18⟩,.stop 3 2 36 (-4)),
    (⟨some 46,some 64,some 5,some 23,some 26⟩,.drift 2 2 7 false 23 0),
    (⟨some 46,some 64,some 5,some 23,some 27⟩,.drift 2 2 7 false 23 0),
    (⟨some 46,some 64,some 5,some 23,some 30⟩,.stop 3 2 28 (-3)),
    (⟨some 46,some 64,some 5,some 23,some 32⟩,.drift 2 2 6 false 24 0),
    (⟨some 46,some 64,some 5,some 23,some 33⟩,.stop 3 2 28 2),
    (⟨some 46,some 64,some 5,some 23,some 35⟩,.stop 2 2 33 6),
    (⟨some 46,some 64,some 5,some 23,some 45⟩,.drift 2 2 7 false 22 0),
    (⟨some 46,some 64,some 5,some 23,some 46⟩,.drift 2 2 7 false 22 0),
    (⟨some 46,some 64,some 5,some 23,some 62⟩,.stop 2 2 31 6),
    (⟨some 46,some 64,some 5,some 23,some 65⟩,.stop 3 2 37 (-4)),
    (⟨some 46,some 64,some 5,some 23,some 70⟩,.drift 3 2 23 false 1 0),
    (⟨some 46,some 64,some 5,some 23,some 10⟩,.drift 3 2 86 false 26 0),
    (⟨some 46,some 64,some 5,some 23,some 12⟩,.drift 3 2 88 false 28 0),
    (⟨some 46,some 64,some 5,some 23,some 41⟩,.stop 5 2 230 (-6)),
    (⟨some 46,some 64,some 5,some 23,some 60⟩,.stop 2 2 141 13)]))
  (.fork .m 46
  (.leaf [(⟨some 45,some 64,some 23,some 45,some 5⟩,.stop 2 2 53 (-9)),
    (⟨some 45,some 64,some 23,some 45,some 45⟩,.stop 2 2 51 (-9))])
  (.fork .m 52
  (.leaf [(⟨some 45,some 64,some 23,some 46,some 5⟩,.drift 2 2 7 false 24 1),
    (⟨some 45,some 64,some 23,some 46,some 45⟩,.drift 2 2 7 false 22 1),
    (⟨some 45,some 64,some 23,some 46,some 67⟩,.early 3 7 44 2 5 61)])
  (.leaf [(⟨some 45,some 64,some 23,some 52,some 5⟩,.drift 2 2 5 false 26 0),
    (⟨some 45,some 64,some 23,some 52,some 45⟩,.drift 2 2 5 false 24 0),
    (⟨some 45,some 64,some 23,some 52,some 67⟩,.early 3 7 44 2 5 63)]))))
  (.fork .l 47
  (.fork .l 44
  (.leaf [(⟨some 45,some 64,some 30,some 23,some 10⟩,.stop 5 2 54 (-9)),
    (⟨some 45,some 64,some 30,some 23,some 12⟩,.stop 5 2 56 (-9)),
    (⟨some 45,some 64,some 30,some 23,some 18⟩,.stop 5 2 36 (-8)),
    (⟨some 45,some 64,some 30,some 23,some 26⟩,.stop 7 2 38 (-3)),
    (⟨some 45,some 64,some 30,some 23,some 27⟩,.stop 7 2 38 (-3)),
    (⟨some 45,some 64,some 30,some 23,some 41⟩,.stop 5 2 50 (-8)),
    (⟨some 45,some 64,some 30,some 23,some 60⟩,.early 2 4 44 7 3 48),
    (⟨some 45,some 64,some 30,some 23,some 65⟩,.stop 5 2 38 (-8)),
    (⟨some 45,some 64,some 30,some 23,some 5⟩,.stop 2 2 212 (-10))])
  (.leaf [(⟨some 45,some 64,some 44,some 23,some 27⟩,.early 2 2 16 4 2 8),
    (⟨some 45,some 64,some 44,some 23,some 41⟩,.stop 2 2 32 (-5)),
    (⟨some 45,some 64,some 44,some 23,some 5⟩,.stop 2 2 92 (-7))]))
  (.fork .l 50
  (.leaf [(⟨some 45,some 64,some 47,some 23,some 5⟩,.drift 2 2 8 false 25 0),
    (⟨some 45,some 64,some 47,some 23,some 10⟩,.early 3 2 38 3 2 0),
    (⟨some 45,some 64,some 47,some 23,some 12⟩,.early 3 2 40 3 2 0),
    (⟨some 45,some 64,some 47,some 23,some 17⟩,.stop 2 2 17 (-3)),
    (⟨some 45,some 64,some 47,some 23,some 18⟩,.stop 2 2 24 (-4)),
    (⟨some 45,some 64,some 47,some 23,some 19⟩,.stop 2 2 41 (-3)),
    (⟨some 45,some 64,some 47,some 23,some 23⟩,.early 3 2 27 3 3 0),
    (⟨some 45,some 64,some 47,some 23,some 27⟩,.drift 3 5 27 true 1 0),
    (⟨some 45,some 64,some 47,some 23,some 41⟩,.stop 2 2 22 (-4)),
    (⟨some 45,some 64,some 47,some 23,some 65⟩,.stop 2 2 25 (-4))])
  (.leaf [(⟨some 45,some 64,some 50,some 23,some 41⟩,.stop 2 2 30 (-5)),
    (⟨some 45,some 64,some 50,some 23,some 5⟩,.stop 2 2 88 (-7))]))))

theorem midSet06p7OK : test .mid midSet06p7=true := by decide +kernel

def midSet06 : Tree := (.both (.both (.both midSet06p0 midSet06p1) (.both midSet06p2 midSet06p3)) (.both (.both midSet06p4 midSet06p5) (.both midSet06p6 midSet06p7)))

theorem midSet06OK : test .mid midSet06=true :=
  (combine (combine (combine midSet06p0OK midSet06p1OK) (combine midSet06p2OK midSet06p3OK)) (combine (combine midSet06p4OK midSet06p5OK) (combine midSet06p6OK midSet06p7OK)))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.midSet06p0OK
#print axioms Goldbach18.Tree65.midSet06p1OK
#print axioms Goldbach18.Tree65.midSet06p2OK
#print axioms Goldbach18.Tree65.midSet06p3OK
#print axioms Goldbach18.Tree65.midSet06p4OK
#print axioms Goldbach18.Tree65.midSet06p5OK
#print axioms Goldbach18.Tree65.midSet06p6OK
#print axioms Goldbach18.Tree65.midSet06p7OK
#print axioms Goldbach18.Tree65.midSet06OK
