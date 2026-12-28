import Tree65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 RMask64

def midSet08p0 : Tree :=
  (.fork .l 47
  (.fork .l 44
  (.leaf [(⟨some 59,some 32,some 32,some 23,some 6⟩,.stop 3 2 49 (-9)),
    (⟨some 59,some 32,some 32,some 23,some 19⟩,.stop 3 2 75 7),
    (⟨some 59,some 32,some 32,some 23,some 29⟩,.stop 3 2 61 (-6)),
    (⟨some 59,some 32,some 32,some 23,some 30⟩,.stop 3 2 41 (-5)),
    (⟨some 59,some 32,some 32,some 23,some 31⟩,.early 2 3 43 2 6 0),
    (⟨some 59,some 32,some 32,some 23,some 42⟩,.early 2 3 39 2 6 0),
    (⟨some 59,some 32,some 32,some 23,some 49⟩,.stop 5 2 49 (-10)),
    (⟨some 59,some 32,some 32,some 23,some 67⟩,.early 2 3 45 2 8 0),
    (⟨some 59,some 32,some 32,some 23,some 5⟩,.drift 5 2 18 false 102 0),
    (⟨some 59,some 32,some 32,some 23,some 25⟩,.drift 5 2 7 false 122 0),
    (⟨some 59,some 32,some 32,some 23,some 41⟩,.stop 5 2 114 (-11)),
    (⟨some 59,some 32,some 32,some 23,some 45⟩,.stop 5 2 114 (-11)),
    (⟨some 59,some 32,some 32,some 23,some 53⟩,.stop 5 2 209 (-7))])
  (.leaf [(⟨some 59,some 32,some 44,some 23,some 25⟩,.drift 3 2 10 false 16 0),
    (⟨some 59,some 32,some 44,some 23,some 42⟩,.early 2 3 31 2 6 0),
    (⟨some 59,some 32,some 44,some 23,some 60⟩,.drift 3 3 57 false 12 0)]))
  (.fork .l 50
  (.leaf [(⟨some 59,some 32,some 47,some 23,some 25⟩,.drift 3 2 10 false 15 0),
    (⟨some 59,some 32,some 47,some 23,some 42⟩,.early 2 7 12 3 3 37)])
  (.leaf [(⟨some 59,some 32,some 50,some 23,some 25⟩,.drift 3 2 10 false 14 0),
    (⟨some 59,some 32,some 50,some 23,some 42⟩,.early 2 3 29 2 6 0),
    (⟨some 59,some 32,some 50,some 23,some 60⟩,.drift 3 3 55 false 10 0)])))

theorem midSet08p0OK : test .mid midSet08p0=true := by decide +kernel

def midSet08p1 : Tree :=
  (.fork .k 45
  (.fork .l 60
  (.leaf [(⟨some 59,some 32,some 51,some 23,some 6⟩,.stop 3 2 53 (-9)),
    (⟨some 59,some 32,some 51,some 23,some 7⟩,.early 2 7 47 3 7 0),
    (⟨some 59,some 32,some 51,some 23,some 13⟩,.early 2 7 49 4 6 0),
    (⟨some 59,some 32,some 51,some 23,some 15⟩,.early 2 7 47 3 7 0),
    (⟨some 59,some 32,some 51,some 23,some 19⟩,.stop 3 2 79 7),
    (⟨some 59,some 32,some 51,some 23,some 29⟩,.stop 3 2 65 (-6)),
    (⟨some 59,some 32,some 51,some 23,some 30⟩,.stop 3 2 45 (-5)),
    (⟨some 59,some 32,some 51,some 23,some 31⟩,.early 2 3 47 2 6 0),
    (⟨some 59,some 32,some 51,some 23,some 32⟩,.early 2 3 45 2 6 0),
    (⟨some 59,some 32,some 51,some 23,some 42⟩,.early 2 3 41 2 6 0),
    (⟨some 59,some 32,some 51,some 23,some 46⟩,.early 2 3 43 2 6 0),
    (⟨some 59,some 32,some 51,some 23,some 49⟩,.stop 5 2 51 (-10)),
    (⟨some 59,some 32,some 51,some 23,some 66⟩,.early 2 7 45 3 7 0),
    (⟨some 59,some 32,some 51,some 23,some 67⟩,.early 2 3 49 2 8 0),
    (⟨some 59,some 32,some 51,some 23,some 5⟩,.drift 5 2 18 false 106 0),
    (⟨some 59,some 32,some 51,some 23,some 25⟩,.drift 5 2 7 false 128 0),
    (⟨some 59,some 32,some 51,some 23,some 41⟩,.stop 5 2 118 (-11)),
    (⟨some 59,some 32,some 51,some 23,some 45⟩,.stop 5 2 141 9),
    (⟨some 59,some 32,some 51,some 23,some 53⟩,.stop 5 2 217 (-7)),
    (⟨some 59,some 32,some 51,some 23,some 60⟩,.early 5 2 166 8 4 0)])
  (.leaf [(⟨some 59,some 32,some 60,some 23,some 25⟩,.stop 3 2 39 (-2)),
    (⟨some 59,some 32,some 60,some 23,some 42⟩,.early 2 3 41 2 6 0),
    (⟨some 59,some 32,some 60,some 23,some 45⟩,.early 2 3 45 1 7 0),
    (⟨some 59,some 32,some 60,some 23,some 60⟩,.stop 3 3 71 (-2))]))
  (.fork .l 44
  (.leaf [(⟨some 59,some 45,some 27,some 23,some 5⟩,.stop 2 3 29 (-3)),
    (⟨some 59,some 45,some 27,some 23,some 6⟩,.stop 2 3 29 (-3)),
    (⟨some 59,some 45,some 27,some 23,some 7⟩,.stop 2 3 43 (-6)),
    (⟨some 59,some 45,some 27,some 23,some 11⟩,.stop 2 3 41 (-7)),
    (⟨some 59,some 45,some 27,some 23,some 13⟩,.stop 2 3 29 (-3)),
    (⟨some 59,some 45,some 27,some 23,some 15⟩,.stop 2 3 43 (-6)),
    (⟨some 59,some 45,some 27,some 23,some 19⟩,.stop 3 2 32 2),
    (⟨some 59,some 45,some 27,some 23,some 25⟩,.stop 5 2 28 2),
    (⟨some 59,some 45,some 27,some 23,some 29⟩,.stop 3 2 49 2),
    (⟨some 59,some 45,some 27,some 23,some 30⟩,.stop 2 3 35 (-5)),
    (⟨some 59,some 45,some 27,some 23,some 31⟩,.stop 2 3 43 (-7)),
    (⟨some 59,some 45,some 27,some 23,some 32⟩,.stop 2 3 47 (-7)),
    (⟨some 59,some 45,some 27,some 23,some 41⟩,.stop 3 2 48 4),
    (⟨some 59,some 45,some 27,some 23,some 42⟩,.stop 3 2 23 3),
    (⟨some 59,some 45,some 27,some 23,some 43⟩,.stop 5 2 16 (-6)),
    (⟨some 59,some 45,some 27,some 23,some 45⟩,.stop 2 3 41 (-7)),
    (⟨some 59,some 45,some 27,some 23,some 46⟩,.stop 2 3 45 (-7)),
    (⟨some 59,some 45,some 27,some 23,some 47⟩,.stop 5 3 34 (-12)),
    (⟨some 59,some 45,some 27,some 23,some 48⟩,.stop 5 3 34 (-12)),
    (⟨some 59,some 45,some 27,some 23,some 49⟩,.stop 2 3 43 (-6)),
    (⟨some 59,some 45,some 27,some 23,some 51⟩,.early 2 6 0 5 3 26),
    (⟨some 59,some 45,some 27,some 23,some 53⟩,.stop 2 3 45 (-6)),
    (⟨some 59,some 45,some 27,some 23,some 59⟩,.stop 2 3 39 (-7)),
    (⟨some 59,some 45,some 27,some 23,some 60⟩,.stop 2 3 43 (-7)),
    (⟨some 59,some 45,some 27,some 23,some 66⟩,.stop 2 3 41 (-6)),
    (⟨some 59,some 45,some 27,some 23,some 67⟩,.early 5 2 28 5 2 0)])
  (.leaf [(⟨some 59,some 45,some 44,some 23,some 25⟩,.drift 3 2 11 false 14 0)])))

theorem midSet08p1OK : test .mid midSet08p1=true := by decide +kernel

def midSet08p2 : Tree :=
  (.fork .k 46
  (.fork .l 50
  (.leaf [(⟨some 59,some 45,some 47,some 23,some 25⟩,.drift 3 2 9 false 15 1),
    (⟨some 59,some 45,some 47,some 23,some 31⟩,.drift 2 3 68 true 1 0),
    (⟨some 59,some 45,some 47,some 23,some 41⟩,.drift 2 3 67 true 1 0),
    (⟨some 59,some 45,some 47,some 23,some 43⟩,.drift 2 5 24 true 1 0),
    (⟨some 59,some 45,some 47,some 23,some 51⟩,.drift 2 7 22 true 19 1)])
  (.fork .l 51
  (.leaf [(⟨some 59,some 45,some 50,some 23,some 25⟩,.drift 3 2 9 false 12 0)])
  (.leaf [(⟨some 59,some 45,some 51,some 23,some 25⟩,.drift 3 2 19 false 7 0)])))
  (.fork .l 23
  (.fork .l 8
  (.fork .m 23
  (.leaf [(⟨some 59,some 46,some 7,some 22,some 6⟩,.stop 3 2 34 (-7)),
    (⟨some 59,some 46,some 7,some 22,some 19⟩,.early 3 3 9 2 3 30),
    (⟨some 59,some 46,some 7,some 22,some 25⟩,.stop 5 2 57 (-5)),
    (⟨some 59,some 46,some 7,some 22,some 29⟩,.stop 3 2 33 3),
    (⟨some 59,some 46,some 7,some 22,some 30⟩,.stop 3 2 26 (-3)),
    (⟨some 59,some 46,some 7,some 22,some 31⟩,.early 5 2 18 3 3 49),
    (⟨some 59,some 46,some 7,some 22,some 32⟩,.early 5 2 20 3 3 51),
    (⟨some 59,some 46,some 7,some 22,some 41⟩,.stop 3 2 41 (-5)),
    (⟨some 59,some 46,some 7,some 22,some 42⟩,.early 4 2 11 2 3 40),
    (⟨some 59,some 46,some 7,some 22,some 46⟩,.early 5 2 20 3 3 47),
    (⟨some 59,some 46,some 7,some 22,some 49⟩,.early 2 9 53 2 13 77)])
  (.leaf [(⟨some 59,some 46,some 7,some 23,some 5⟩,.early 3 3 4 2 3 42),
    (⟨some 59,some 46,some 7,some 23,some 6⟩,.stop 3 2 42 (-7)),
    (⟨some 59,some 46,some 7,some 23,some 11⟩,.early 3 3 4 2 3 42),
    (⟨some 59,some 46,some 7,some 23,some 13⟩,.stop 3 2 36 (-4)),
    (⟨some 59,some 46,some 7,some 23,some 25⟩,.stop 3 2 52 (-7)),
    (⟨some 59,some 46,some 7,some 23,some 30⟩,.stop 3 2 34 (-3)),
    (⟨some 59,some 46,some 7,some 23,some 31⟩,.stop 3 2 32 (-3)),
    (⟨some 59,some 46,some 7,some 23,some 33⟩,.stop 3 2 40 2),
    (⟨some 59,some 46,some 7,some 23,some 41⟩,.drift 3 2 21 false 14 5),
    (⟨some 59,some 46,some 7,some 23,some 49⟩,.stop 5 2 39 (-8)),
    (⟨some 59,some 46,some 7,some 23,some 53⟩,.early 3 3 4 2 3 42),
    (⟨some 59,some 46,some 7,some 23,some 59⟩,.early 3 3 4 2 3 38)]))
  (.leaf [(⟨some 59,some 46,some 8,some 23,some 5⟩,.drift 3 2 9 false 22 5),
    (⟨some 59,some 46,some 8,some 23,some 7⟩,.stop 3 2 42 (-6)),
    (⟨some 59,some 46,some 8,some 23,some 15⟩,.stop 3 2 42 (-6)),
    (⟨some 59,some 46,some 8,some 23,some 19⟩,.stop 3 2 41 (-5)),
    (⟨some 59,some 46,some 8,some 23,some 25⟩,.stop 3 2 43 (-8)),
    (⟨some 59,some 46,some 8,some 23,some 29⟩,.drift 3 2 4 false 30 0),
    (⟨some 59,some 46,some 8,some 23,some 37⟩,.drift 3 2 4 false 28 0),
    (⟨some 59,some 46,some 8,some 23,some 41⟩,.drift 3 2 9 false 29 5),
    (⟨some 59,some 46,some 8,some 23,some 48⟩,.early 3 4 55 3 5 0),
    (⟨some 59,some 46,some 8,some 23,some 66⟩,.stop 3 2 40 (-6)),
    (⟨some 59,some 46,some 8,some 23,some 67⟩,.stop 7 2 81 11),
    (⟨some 59,some 46,some 8,some 23,some 68⟩,.stop 3 2 38 (-6))]))
  (.fork .m 32
  (.fork .m 25
  (.leaf [(⟨some 59,some 46,some 23,some 8,some 50⟩,.stop 3 2 47 8)])
  (.leaf [(⟨some 59,some 46,some 23,some 25,some 44⟩,.drift 3 2 0 false 29 4),
    (⟨some 59,some 46,some 23,some 25,some 49⟩,.drift 3 2 9 false 12 1),
    (⟨some 59,some 46,some 23,some 25,some 50⟩,.drift 3 2 9 false 11 1),
    (⟨some 59,some 46,some 23,some 25,some 51⟩,.early 3 2 23 1 3 0)]))
  (.fork .m 43
  (.leaf [(⟨some 59,some 46,some 23,some 32,some 50⟩,.early 2 5 37 2 8 0)])
  (.leaf [(⟨some 59,some 46,some 23,some 43,some 51⟩,.drift 2 5 20 true 5 0),
    (⟨some 59,some 46,some 23,some 43,some 52⟩,.drift 2 5 20 true 5 0)])))))

theorem midSet08p2OK : test .mid midSet08p2=true := by decide +kernel

def midSet08p3 : Tree :=
  (.fork .k 47
  (.fork .l 47
  (.fork .l 44
  (.leaf [(⟨some 59,some 46,some 32,some 23,some 6⟩,.stop 3 2 45 (-9)),
    (⟨some 59,some 46,some 32,some 23,some 19⟩,.early 3 7 9 2 7 40),
    (⟨some 59,some 46,some 32,some 23,some 29⟩,.stop 3 2 57 (-6)),
    (⟨some 59,some 46,some 32,some 23,some 30⟩,.stop 3 2 37 (-5)),
    (⟨some 59,some 46,some 32,some 23,some 31⟩,.early 2 3 39 2 6 0),
    (⟨some 59,some 46,some 32,some 23,some 41⟩,.stop 5 2 58 (-10)),
    (⟨some 59,some 46,some 32,some 23,some 49⟩,.stop 5 2 47 (-10)),
    (⟨some 59,some 46,some 32,some 23,some 67⟩,.early 2 3 41 2 8 0),
    (⟨some 59,some 46,some 32,some 23,some 5⟩,.drift 5 2 18 false 98 0),
    (⟨some 59,some 46,some 32,some 23,some 25⟩,.drift 5 2 7 false 69 0),
    (⟨some 59,some 46,some 32,some 23,some 45⟩,.stop 5 2 112 (-11)),
    (⟨some 59,some 46,some 32,some 23,some 53⟩,.stop 5 2 201 (-7))])
  (.leaf [(⟨some 59,some 46,some 44,some 23,some 25⟩,.drift 3 2 9 false 14 1),
    (⟨some 59,some 46,some 44,some 23,some 60⟩,.drift 3 3 55 false 12 2)]))
  (.fork .l 50
  (.leaf [(⟨some 59,some 46,some 47,some 23,some 25⟩,.drift 3 2 9 false 13 1)])
  (.fork .l 60
  (.leaf [(⟨some 59,some 46,some 50,some 23,some 25⟩,.drift 3 2 9 false 12 0),
    (⟨some 59,some 46,some 50,some 23,some 60⟩,.drift 3 3 53 false 10 2)])
  (.leaf [(⟨some 59,some 46,some 60,some 23,some 25⟩,.stop 3 2 33 (-2)),
    (⟨some 59,some 46,some 60,some 23,some 45⟩,.early 2 3 41 1 7 0),
    (⟨some 59,some 46,some 60,some 23,some 60⟩,.stop 3 3 65 (-2))]))))
  (.fork .m 23
  (.fork .m 8
  (.leaf [(⟨some 59,some 47,some 23,some 7,some 42⟩,.stop 3 2 22 (-8)),
    (⟨some 59,some 47,some 23,some 7,some 50⟩,.stop 3 2 20 (-8))])
  (.fork .m 22
  (.leaf [(⟨some 59,some 47,some 23,some 8,some 29⟩,.stop 3 2 42 (-5)),
    (⟨some 59,some 47,some 23,some 8,some 33⟩,.stop 7 2 50 (-5)),
    (⟨some 59,some 47,some 23,some 8,some 42⟩,.stop 3 2 22 (-8)),
    (⟨some 59,some 47,some 23,some 8,some 43⟩,.stop 3 3 38 (-10)),
    (⟨some 59,some 47,some 23,some 8,some 44⟩,.early 3 4 12 2 5 6),
    (⟨some 59,some 47,some 23,some 8,some 50⟩,.stop 3 2 20 (-8))])
  (.leaf [(⟨some 59,some 47,some 23,some 22,some 42⟩,.stop 3 2 28 (-8)),
    (⟨some 59,some 47,some 23,some 22,some 50⟩,.stop 3 2 26 (-8))])))
  (.fork .m 25
  (.fork .l 23
  (.leaf [(⟨some 59,some 47,some 22,some 23,some 5⟩,.stop 2 7 82 10),
    (⟨some 59,some 47,some 22,some 23,some 11⟩,.stop 2 7 82 10),
    (⟨some 59,some 47,some 22,some 23,some 25⟩,.stop 2 7 72 7),
    (⟨some 59,some 47,some 22,some 23,some 44⟩,.stop 2 7 78 10),
    (⟨some 59,some 47,some 22,some 23,some 53⟩,.stop 2 7 82 10),
    (⟨some 59,some 47,some 22,some 23,some 59⟩,.stop 2 7 80 10)])
  (.leaf [(⟨some 59,some 47,some 23,some 23,some 44⟩,.early 3 4 20 2 5 12)]))
  (.fork .m 30
  (.leaf [(⟨some 59,some 47,some 23,some 25,some 29⟩,.stop 5 2 29 3),
    (⟨some 59,some 47,some 23,some 25,some 33⟩,.stop 7 2 42 2),
    (⟨some 59,some 47,some 23,some 25,some 42⟩,.drift 5 2 29 false 13 1),
    (⟨some 59,some 47,some 23,some 25,some 43⟩,.stop 3 2 21 (-7)),
    (⟨some 59,some 47,some 23,some 25,some 50⟩,.drift 3 2 25 false 11 1),
    (⟨some 59,some 47,some 23,some 25,some 51⟩,.stop 3 2 19 (-7)),
    (⟨some 59,some 47,some 23,some 25,some 67⟩,.early 1 4 0 3 2 28)])
  (.fork .m 32
  (.leaf [(⟨some 59,some 47,some 23,some 30,some 44⟩,.early 3 4 14 2 5 14)])
  (.leaf [(⟨some 59,some 47,some 23,some 32,some 43⟩,.early 2 4 4 3 3 22),
    (⟨some 59,some 47,some 23,some 32,some 44⟩,.early 3 4 14 2 5 14)]))))))

theorem midSet08p3OK : test .mid midSet08p3=true := by decide +kernel

def midSet08p4 : Tree :=
  (.fork .m 41
  (.fork .l 30
  (.fork .l 27
  (.fork .k 50
  (.leaf [(⟨some 59,some 49,some 8,some 23,some 32⟩,.stop 3 2 25 (-5)),
    (⟨some 59,some 49,some 8,some 23,some 46⟩,.stop 3 2 23 (-5))])
  (.leaf [(⟨some 59,some 50,some 8,some 23,some 32⟩,.stop 5 2 46 (-8)),
    (⟨some 59,some 50,some 8,some 23,some 46⟩,.stop 5 2 40 (-8))]))
  (.fork .k 49
  (.leaf [(⟨some 59,some 47,some 27,some 23,some 5⟩,.stop 2 3 36 (-6)),
    (⟨some 59,some 47,some 27,some 23,some 6⟩,.stop 2 3 45 (-7)),
    (⟨some 59,some 47,some 27,some 23,some 11⟩,.stop 2 3 36 (-6)),
    (⟨some 59,some 47,some 27,some 23,some 13⟩,.stop 3 2 40 (-9)),
    (⟨some 59,some 47,some 27,some 23,some 25⟩,.stop 5 2 18 (-6)),
    (⟨some 59,some 47,some 27,some 23,some 29⟩,.stop 5 2 28 (-7)),
    (⟨some 59,some 47,some 27,some 23,some 30⟩,.drift 3 2 4 true 29 1),
    (⟨some 59,some 47,some 27,some 23,some 31⟩,.drift 3 2 4 true 25 1),
    (⟨some 59,some 47,some 27,some 23,some 32⟩,.drift 3 2 4 true 29 1),
    (⟨some 59,some 47,some 27,some 23,some 34⟩,.stop 3 2 46 (-6)),
    (⟨some 59,some 47,some 27,some 23,some 41⟩,.stop 3 2 20 (-8)),
    (⟨some 59,some 47,some 27,some 23,some 43⟩,.drift 3 2 4 true 25 1),
    (⟨some 59,some 47,some 27,some 23,some 44⟩,.drift 3 2 5 true 35 0),
    (⟨some 59,some 47,some 27,some 23,some 45⟩,.stop 3 2 39 (-9)),
    (⟨some 59,some 47,some 27,some 23,some 46⟩,.drift 3 2 4 true 27 1),
    (⟨some 59,some 47,some 27,some 23,some 47⟩,.drift 3 2 4 true 23 1),
    (⟨some 59,some 47,some 27,some 23,some 48⟩,.drift 3 2 4 true 23 1),
    (⟨some 59,some 47,some 27,some 23,some 53⟩,.stop 2 3 36 (-6)),
    (⟨some 59,some 47,some 27,some 23,some 59⟩,.stop 2 3 34 (-6)),
    (⟨some 59,some 47,some 27,some 23,some 60⟩,.stop 2 3 34 (-6))])
  (.leaf [(⟨some 59,some 49,some 27,some 23,some 45⟩,.stop 3 2 22 2)])))
  (.fork .k 49
  (.fork .l 51
  (.leaf [(⟨some 59,some 47,some 30,some 23,some 25⟩,.drift 3 2 22 false 3 0)])
  (.leaf [(⟨some 59,some 47,some 51,some 23,some 7⟩,.stop 3 2 33 (-6)),
    (⟨some 59,some 47,some 51,some 23,some 15⟩,.stop 3 2 33 (-6)),
    (⟨some 59,some 47,some 51,some 23,some 25⟩,.stop 3 2 35 (-6)),
    (⟨some 59,some 47,some 51,some 23,some 44⟩,.early 3 4 24 2 5 12),
    (⟨some 59,some 47,some 51,some 23,some 48⟩,.early 3 4 30 2 5 12),
    (⟨some 59,some 47,some 51,some 23,some 53⟩,.stop 2 3 34 (-6)),
    (⟨some 59,some 47,some 51,some 23,some 66⟩,.stop 3 2 31 (-6))]))
  (.fork .l 71
  (.leaf [(⟨some 59,some 49,some 32,some 23,some 45⟩,.stop 3 2 34 (-6))])
  (.leaf [(⟨some 59,some 49,some 71,some 23,some 32⟩,.stop 3 3 38 (-10)),
    (⟨some 59,some 49,some 71,some 23,some 46⟩,.stop 3 3 36 (-10))]))))
  (.fork .k 49
  (.fork .m 43
  (.leaf [(⟨some 59,some 47,some 23,some 41,some 44⟩,.early 5 3 270 2 3 323)])
  (.fork .m 58
  (.leaf [(⟨some 59,some 47,some 23,some 43,some 44⟩,.early 3 4 24 2 5 12),
    (⟨some 59,some 47,some 23,some 43,some 52⟩,.early 3 4 19 2 5 13)])
  (.leaf [(⟨some 59,some 47,some 23,some 58,some 29⟩,.stop 3 2 32 (-5)),
    (⟨some 59,some 47,some 23,some 58,some 33⟩,.stop 7 2 40 (-5)),
    (⟨some 59,some 47,some 23,some 58,some 42⟩,.stop 3 2 24 (-8)),
    (⟨some 59,some 47,some 23,some 58,some 43⟩,.stop 3 3 28 (-10)),
    (⟨some 59,some 47,some 23,some 58,some 44⟩,.early 3 4 12 2 5 4),
    (⟨some 59,some 47,some 23,some 58,some 50⟩,.stop 3 2 22 (-8))])))
  (.fork .m 48
  (.fork .m 46
  (.leaf [(⟨some 59,some 49,some 23,some 43,some 25⟩,.early 3 2 23 3 2 21)])
  (.leaf [(⟨some 59,some 49,some 23,some 46,some 25⟩,.drift 3 2 9 false 12 0)]))
  (.fork .l 23
  (.leaf [(⟨some 59,some 49,some 22,some 48,some 20⟩,.early 2 5 49 7 5 0),
    (⟨some 59,some 49,some 22,some 48,some 24⟩,.early 2 5 49 6 6 0),
    (⟨some 59,some 49,some 22,some 48,some 25⟩,.drift 3 2 12 false 12 0),
    (⟨some 59,some 49,some 22,some 48,some 26⟩,.stop 3 2 19 7),
    (⟨some 59,some 49,some 22,some 48,some 27⟩,.early 5 2 21 6 2 0),
    (⟨some 59,some 49,some 22,some 48,some 28⟩,.stop 3 2 45 (-3)),
    (⟨some 59,some 49,some 22,some 48,some 36⟩,.early 2 3 28 1 7 0),
    (⟨some 59,some 49,some 22,some 48,some 38⟩,.early 2 3 26 1 7 0),
    (⟨some 59,some 49,some 22,some 48,some 39⟩,.early 2 5 33 5 5 0)])
  (.leaf [(⟨some 59,some 49,some 23,some 52,some 25⟩,.drift 3 2 6 false 27 0)])))))

theorem midSet08p4OK : test .mid midSet08p4=true := by decide +kernel

def midSet08p5 : Tree :=
  (.fork .k 71
  (.fork .l 25
  (.fork .m 41
  (.fork .l 22
  (.fork .l 8
  (.leaf [(⟨some 59,some 52,some 7,some 23,some 33⟩,.stop 3 2 52 2),
    (⟨some 59,some 52,some 7,some 23,some 41⟩,.stop 3 2 50 5)])
  (.leaf [(⟨some 59,some 52,some 8,some 23,some 19⟩,.stop 3 2 53 (-5)),
    (⟨some 59,some 52,some 8,some 23,some 43⟩,.early 2 5 28 3 3 55),
    (⟨some 59,some 52,some 8,some 23,some 48⟩,.stop 3 2 62 (-11)),
    (⟨some 59,some 52,some 8,some 23,some 49⟩,.stop 5 2 175 12)]))
  (.fork .k 52
  (.leaf [(⟨some 59,some 50,some 23,some 8,some 6⟩,.early 3 4 2 2 5 26),
    (⟨some 59,some 50,some 23,some 8,some 19⟩,.early 3 5 9 2 5 32),
    (⟨some 59,some 50,some 23,some 8,some 25⟩,.stop 7 2 47 (-9)),
    (⟨some 59,some 50,some 23,some 8,some 29⟩,.stop 5 2 43 3),
    (⟨some 59,some 50,some 23,some 8,some 30⟩,.stop 5 2 28 (-4)),
    (⟨some 59,some 50,some 23,some 8,some 31⟩,.early 3 4 4 2 5 26),
    (⟨some 59,some 50,some 23,some 8,some 41⟩,.stop 3 2 66 (-5)),
    (⟨some 59,some 50,some 23,some 8,some 45⟩,.stop 7 2 43 (-9)),
    (⟨some 59,some 50,some 23,some 8,some 47⟩,.early 3 9 0 7 5 74),
    (⟨some 59,some 50,some 23,some 8,some 50⟩,.early 3 4 6 2 5 26),
    (⟨some 59,some 50,some 23,some 8,some 67⟩,.stop 5 2 57 9)])
  (.fork .l 23
  (.leaf [(⟨some 59,some 52,some 22,some 23,some 43⟩,.stop 2 5 62 7)])
  (.leaf [(⟨some 59,some 52,some 23,some 33,some 25⟩,.drift 3 2 12 false 15 0)]))))
  (.fork .k 52
  (.fork .m 46
  (.leaf [(⟨some 59,some 50,some 23,some 43,some 25⟩,.drift 3 2 9 false 13 1),
    (⟨some 59,some 50,some 23,some 43,some 51⟩,.drift 2 5 18 true 7 0),
    (⟨some 59,some 50,some 23,some 43,some 52⟩,.drift 2 5 18 true 7 0)])
  (.fork .m 52
  (.leaf [(⟨some 59,some 50,some 23,some 46,some 25⟩,.drift 3 2 9 false 12 0)])
  (.leaf [(⟨some 59,some 50,some 23,some 52,some 25⟩,.drift 3 2 9 false 14 1)])))
  (.fork .m 46
  (.leaf [(⟨some 59,some 52,some 23,some 41,some 25⟩,.drift 3 2 10 false 13 0)])
  (.leaf [(⟨some 59,some 52,some 23,some 46,some 25⟩,.drift 3 2 10 false 14 0)]))))
  (.fork .l 32
  (.fork .k 52
  (.leaf [(⟨some 59,some 50,some 27,some 23,some 45⟩,.early 3 2 23 1 3 0),
    (⟨some 59,some 50,some 27,some 23,some 47⟩,.stop 5 2 46 (-12)),
    (⟨some 59,some 50,some 27,some 23,some 48⟩,.stop 5 2 46 (-12))])
  (.fork .l 30
  (.leaf [(⟨some 59,some 52,some 25,some 23,some 19⟩,.early 2 4 0 3 3 28),
    (⟨some 59,some 52,some 25,some 23,some 32⟩,.drift 3 2 13 false 19 0),
    (⟨some 59,some 52,some 25,some 23,some 33⟩,.stop 3 2 33 (-5)),
    (⟨some 59,some 52,some 25,some 23,some 41⟩,.stop 3 2 31 (-5)),
    (⟨some 59,some 52,some 25,some 23,some 42⟩,.early 3 2 28 3 2 0),
    (⟨some 59,some 52,some 25,some 23,some 45⟩,.drift 3 2 12 false 16 0),
    (⟨some 59,some 52,some 25,some 23,some 46⟩,.drift 3 2 12 false 15 0),
    (⟨some 59,some 52,some 25,some 23,some 47⟩,.stop 3 2 19 (-7)),
    (⟨some 59,some 52,some 25,some 23,some 49⟩,.drift 3 2 0 false 31 5)])
  (.leaf [(⟨some 59,some 52,some 30,some 23,some 43⟩,.early 2 5 35 3 3 30)])))
  (.fork .l 41
  (.fork .k 52
  (.leaf [(⟨some 59,some 50,some 32,some 23,some 45⟩,.stop 3 2 43 (-7))])
  (.leaf [(⟨some 59,some 52,some 32,some 23,some 19⟩,.early 3 7 13 2 7 40),
    (⟨some 59,some 52,some 32,some 23,some 45⟩,.stop 3 2 47 (-7))]))
  (.fork .l 60
  (.leaf [(⟨some 59,some 52,some 41,some 23,some 43⟩,.early 3 9 15 2 9 32)])
  (.leaf [(⟨some 59,some 52,some 60,some 23,some 42⟩,.early 3 2 24 2 2 17)])))))
  (.fork .l 25
  (.fork .l 8
  (.fork .m 43
  (.leaf [(⟨some 59,some 71,some 7,some 8,some 22⟩,.stop 2 7 68 10)])
  (.fork .m 58
  (.leaf [(⟨some 59,some 71,some 7,some 43,some 22⟩,.stop 2 5 56 8),
    (⟨some 59,some 71,some 7,some 43,some 47⟩,.drift 2 5 6 true 30 0)])
  (.leaf [(⟨some 59,some 71,some 7,some 58,some 22⟩,.stop 2 7 70 10)])))
  (.fork .l 22
  (.leaf [(⟨some 59,some 71,some 8,some 43,some 50⟩,.early 2 3 50 6 2 0)])
  (.fork .m 43
  (.leaf [(⟨some 59,some 71,some 22,some 8,some 22⟩,.stop 2 7 74 10)])
  (.fork .m 58
  (.leaf [(⟨some 59,some 71,some 22,some 43,some 22⟩,.stop 2 5 62 8),
    (⟨some 59,some 71,some 22,some 43,some 47⟩,.stop 2 5 58 6)])
  (.leaf [(⟨some 59,some 71,some 22,some 58,some 22⟩,.stop 2 7 76 10)])))))
  (.fork .l 44
  (.fork .l 32
  (.fork .m 43
  (.leaf [(⟨some 59,some 71,some 25,some 23,some 47⟩,.stop 3 2 21 (-7))])
  (.leaf [(⟨some 59,some 71,some 25,some 43,some 47⟩,.stop 3 3 28 (-10)),
    (⟨some 59,some 71,some 25,some 43,some 50⟩,.early 5 2 47 3 3 0)]))
  (.fork .m 25
  (.leaf [(⟨some 59,some 71,some 32,some 23,some 45⟩,.stop 5 2 116 (-11))])
  (.leaf [(⟨some 59,some 71,some 32,some 25,some 45⟩,.stop 5 2 36 (-6))])))
  (.fork .m 8
  (.leaf [(⟨some 59,some 71,some 44,some 7,some 46⟩,.early 2 6 4 5 3 24)])
  (.fork .m 25
  (.leaf [(⟨some 59,some 71,some 44,some 8,some 46⟩,.early 3 5 7 2 5 27)])
  (.leaf [(⟨some 59,some 71,some 44,some 25,some 46⟩,.early 3 4 7 2 5 23)]))))))

theorem midSet08p5OK : test .mid midSet08p5=true := by decide +kernel

def midSet08p6 : Tree :=
  (.fork .k 72
  (.fork .l 51
  (.fork .l 50
  (.fork .m 25
  (.leaf [(⟨some 59,some 71,some 47,some 8,some 46⟩,.early 2 3 50 6 2 0)])
  (.fork .m 58
  (.leaf [(⟨some 59,some 71,some 47,some 25,some 46⟩,.early 5 2 45 3 3 0)])
  (.leaf [(⟨some 59,some 71,some 47,some 58,some 46⟩,.early 2 3 52 6 2 0)])))
  (.fork .m 8
  (.leaf [(⟨some 59,some 71,some 50,some 7,some 46⟩,.early 2 6 4 5 3 22)])
  (.fork .m 25
  (.leaf [(⟨some 59,some 71,some 50,some 8,some 46⟩,.early 3 5 7 2 5 25)])
  (.leaf [(⟨some 59,some 71,some 50,some 25,some 45⟩,.early 2 4 0 3 3 24),
    (⟨some 59,some 71,some 50,some 25,some 46⟩,.early 3 4 7 2 5 21)]))))
  (.fork .m 23
  (.fork .m 8
  (.leaf [(⟨some 59,some 71,some 51,some 7,some 45⟩,.early 2 3 14 2 2 10)])
  (.fork .m 22
  (.leaf [(⟨some 59,some 71,some 51,some 8,some 45⟩,.early 2 3 26 2 2 4)])
  (.leaf [(⟨some 59,some 71,some 51,some 22,some 45⟩,.stop 2 5 62 8)])))
  (.fork .m 43
  (.fork .m 25
  (.leaf [(⟨some 59,some 71,some 51,some 23,some 47⟩,.stop 2 5 23 (-11))])
  (.leaf [(⟨some 59,some 71,some 51,some 25,some 45⟩,.early 2 3 13 2 2 7)]))
  (.fork .l 58
  (.leaf [(⟨some 59,some 71,some 51,some 58,some 45⟩,.stop 3 2 25 (-9))])
  (.leaf [(⟨some 59,some 71,some 58,some 43,some 47⟩,.stop 3 2 27 (-9)),
    (⟨some 59,some 71,some 58,some 43,some 50⟩,.early 2 3 52 6 2 0)])))))
  (.fork .l 23
  (.fork .l 22
  (.fork .l 8
  (.leaf [(⟨some 59,some 72,some 7,some 25,some 46⟩,.early 3 3 13 2 3 45)])
  (.fork .m 25
  (.leaf [(⟨some 59,some 72,some 8,some 23,some 30⟩,.stop 5 2 66 (-6)),
    (⟨some 59,some 72,some 8,some 23,some 32⟩,.stop 5 2 62 (-6)),
    (⟨some 59,some 72,some 8,some 23,some 46⟩,.stop 5 2 58 (-6))])
  (.leaf [(⟨some 59,some 72,some 8,some 25,some 46⟩,.early 3 4 7 2 5 49)])))
  (.fork .m 45
  (.fork .m 25
  (.leaf [(⟨some 59,some 72,some 22,some 23,some 60⟩,.early 2 11 4 7 3 123)])
  (.leaf [(⟨some 59,some 72,some 22,some 25,some 46⟩,.early 5 2 54 10 3 0)]))
  (.fork .m 46
  (.leaf [(⟨some 59,some 72,some 22,some 45,some 5⟩,.stop 3 5 51 7),
    (⟨some 59,some 72,some 22,some 45,some 30⟩,.early 2 3 51 9 4 0),
    (⟨some 59,some 72,some 22,some 45,some 32⟩,.early 2 3 47 9 4 0),
    (⟨some 59,some 72,some 22,some 45,some 50⟩,.early 2 5 75 8 2 0),
    (⟨some 59,some 72,some 22,some 45,some 51⟩,.stop 2 3 25 (-9)),
    (⟨some 59,some 72,some 22,some 45,some 66⟩,.early 2 5 65 8 2 0)])
  (.fork .m 52
  (.leaf [(⟨some 59,some 72,some 22,some 46,some 51⟩,.stop 2 3 54 7),
    (⟨some 59,some 72,some 22,some 46,some 5⟩,.stop 5 2 185 5)])
  (.leaf [(⟨some 59,some 72,some 22,some 52,some 5⟩,.stop 5 2 189 5)])))))
  (.fork .m 43
  (.fork .l 30
  (.fork .m 25
  (.leaf [(⟨some 59,some 72,some 25,some 23,some 30⟩,.early 2 3 42 2 4 0),
    (⟨some 59,some 72,some 25,some 23,some 32⟩,.early 2 3 38 2 4 0),
    (⟨some 59,some 72,some 25,some 23,some 45⟩,.drift 3 2 10 false 14 0),
    (⟨some 59,some 72,some 25,some 23,some 46⟩,.drift 3 2 10 false 13 0),
    (⟨some 59,some 72,some 25,some 23,some 47⟩,.stop 3 2 21 (-7))])
  (.leaf [(⟨some 59,some 72,some 25,some 25,some 46⟩,.early 3 3 12 2 3 24)]))
  (.fork .m 25
  (.leaf [(⟨some 59,some 72,some 30,some 23,some 30⟩,.early 2 3 50 7 3 0),
    (⟨some 59,some 72,some 30,some 23,some 32⟩,.early 2 3 44 7 3 0)])
  (.leaf [(⟨some 59,some 72,some 30,some 25,some 46⟩,.early 5 2 45 7 3 0)])))
  (.fork .l 25
  (.fork .m 52
  (.leaf [(⟨some 59,some 72,some 23,some 46,some 30⟩,.early 2 3 38 3 7 0)])
  (.leaf [(⟨some 59,some 72,some 23,some 52,some 30⟩,.early 2 3 40 3 7 0)]))
  (.leaf [(⟨some 59,some 72,some 25,some 43,some 5⟩,.stop 5 2 26 (-6)),
    (⟨some 59,some 72,some 25,some 43,some 27⟩,.stop 3 2 25 (-7)),
    (⟨some 59,some 72,some 25,some 43,some 45⟩,.early 2 4 0 3 3 26),
    (⟨some 59,some 72,some 25,some 43,some 46⟩,.early 3 3 12 2 3 24),
    (⟨some 59,some 72,some 25,some 43,some 50⟩,.early 2 5 37 3 3 18),
    (⟨some 59,some 72,some 25,some 43,some 55⟩,.stop 5 2 56 7)])))))

theorem midSet08p6OK : test .mid midSet08p6=true := by decide +kernel

def midSet08p7 : Tree :=
  (.fork .l 44
  (.fork .l 30
  (.fork .l 23
  (.fork .l 8
  (.leaf [(⟨some 71,some 64,some 7,some 23,some 47⟩,.drift 3 5 9 true 29 0)])
  (.leaf [(⟨some 71,some 64,some 8,some 23,some 30⟩,.stop 5 2 68 (-6))]))
  (.fork .m 43
  (.leaf [(⟨some 71,some 64,some 23,some 23,some 17⟩,.stop 5 2 38 (-3))])
  (.leaf [(⟨some 71,some 64,some 23,some 43,some 17⟩,.stop 5 2 40 (-3)),
    (⟨some 71,some 64,some 23,some 43,some 33⟩,.stop 5 2 50 (-7))])))
  (.fork .l 32
  (.fork .m 52
  (.leaf [(⟨some 59,some 72,some 30,some 46,some 5⟩,.early 3 5 44 2 7 37),
    (⟨some 59,some 72,some 30,some 46,some 24⟩,.early 3 5 46 2 7 37),
    (⟨some 59,some 72,some 30,some 46,some 30⟩,.early 3 5 28 2 7 37),
    (⟨some 59,some 72,some 30,some 46,some 32⟩,.early 3 5 26 2 7 37),
    (⟨some 59,some 72,some 30,some 46,some 34⟩,.early 3 4 7 2 5 19),
    (⟨some 59,some 72,some 30,some 46,some 36⟩,.early 3 4 7 2 5 21),
    (⟨some 59,some 72,some 30,some 46,some 50⟩,.early 3 7 10 2 5 41),
    (⟨some 59,some 72,some 30,some 46,some 53⟩,.early 3 5 44 2 7 37),
    (⟨some 59,some 72,some 30,some 46,some 55⟩,.stop 5 2 76 (-17)),
    (⟨some 59,some 72,some 30,some 46,some 59⟩,.early 3 5 42 2 7 37),
    (⟨some 59,some 72,some 30,some 46,some 66⟩,.early 3 7 7 2 5 44),
    (⟨some 59,some 72,some 30,some 46,some 68⟩,.early 3 7 7 2 5 44)])
  (.leaf [(⟨some 59,some 72,some 30,some 52,some 5⟩,.early 3 5 46 2 7 37),
    (⟨some 59,some 72,some 30,some 52,some 24⟩,.early 3 5 48 2 7 37),
    (⟨some 59,some 72,some 30,some 52,some 30⟩,.early 3 5 28 2 7 37),
    (⟨some 59,some 72,some 30,some 52,some 32⟩,.early 3 5 26 2 7 37),
    (⟨some 59,some 72,some 30,some 52,some 34⟩,.early 3 4 7 2 5 21),
    (⟨some 59,some 72,some 30,some 52,some 36⟩,.early 3 4 7 2 5 23),
    (⟨some 59,some 72,some 30,some 52,some 50⟩,.early 3 7 10 2 5 43),
    (⟨some 59,some 72,some 30,some 52,some 53⟩,.early 3 5 46 2 7 37),
    (⟨some 59,some 72,some 30,some 52,some 55⟩,.stop 5 2 78 (-17)),
    (⟨some 59,some 72,some 30,some 52,some 59⟩,.early 3 5 44 2 7 37),
    (⟨some 59,some 72,some 30,some 52,some 66⟩,.early 3 7 7 2 5 46),
    (⟨some 59,some 72,some 30,some 52,some 68⟩,.early 3 7 7 2 5 46)]))
  (.fork .g 71
  (.leaf [(⟨some 59,some 72,some 32,some 23,some 42⟩,.early 2 7 57 3 7 0),
    (⟨some 59,some 72,some 32,some 23,some 45⟩,.stop 3 2 45 (-7))])
  (.leaf [(⟨some 71,some 64,some 32,some 23,some 32⟩,.stop 5 2 56 (-10)),
    (⟨some 71,some 64,some 32,some 23,some 46⟩,.stop 5 2 52 (-10))]))))
  (.fork .l 49
  (.fork .l 47
  (.fork .m 25
  (.leaf [(⟨some 59,some 72,some 44,some 23,some 42⟩,.early 2 7 49 3 7 0),
    (⟨some 59,some 72,some 44,some 23,some 60⟩,.early 5 3 85 7 3 69)])
  (.leaf [(⟨some 59,some 72,some 44,some 25,some 46⟩,.early 3 4 7 2 5 23)]))
  (.fork .g 71
  (.fork .m 25
  (.leaf [(⟨some 59,some 72,some 47,some 23,some 42⟩,.early 6 3 0 2 7 54)])
  (.leaf [(⟨some 59,some 72,some 47,some 25,some 46⟩,.early 3 3 10 2 3 24)]))
  (.leaf [(⟨some 71,some 64,some 47,some 23,some 17⟩,.stop 5 2 40 (-3))])))
  (.fork .l 50
  (.leaf [(⟨some 59,some 72,some 49,some 23,some 30⟩,.early 2 3 58 9 3 0),
    (⟨some 59,some 72,some 49,some 23,some 32⟩,.early 2 3 52 9 3 0)])
  (.fork .m 25
  (.leaf [(⟨some 59,some 72,some 50,some 23,some 42⟩,.early 2 7 47 3 7 0),
    (⟨some 59,some 72,some 50,some 23,some 60⟩,.early 5 3 83 7 3 65)])
  (.leaf [(⟨some 59,some 72,some 50,some 25,some 46⟩,.early 3 4 8 2 5 22)])))))

theorem midSet08p7OK : test .mid midSet08p7=true := by decide +kernel

def midSet08 : Tree := (.both (.both (.both midSet08p0 midSet08p1) (.both midSet08p2 midSet08p3)) (.both (.both midSet08p4 midSet08p5) (.both midSet08p6 midSet08p7)))

theorem midSet08OK : test .mid midSet08=true :=
  (combine (combine (combine midSet08p0OK midSet08p1OK) (combine midSet08p2OK midSet08p3OK)) (combine (combine midSet08p4OK midSet08p5OK) (combine midSet08p6OK midSet08p7OK)))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.midSet08p0OK
#print axioms Goldbach18.Tree65.midSet08p1OK
#print axioms Goldbach18.Tree65.midSet08p2OK
#print axioms Goldbach18.Tree65.midSet08p3OK
#print axioms Goldbach18.Tree65.midSet08p4OK
#print axioms Goldbach18.Tree65.midSet08p5OK
#print axioms Goldbach18.Tree65.midSet08p6OK
#print axioms Goldbach18.Tree65.midSet08p7OK
#print axioms Goldbach18.Tree65.midSet08OK
