import Tree65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 RMask64

def midSet01p0 : Tree :=
  (.fork .l 30
  (.fork .l 23
  (.fork .l 8
  (.leaf [(⟨none,some 24,some 7,some 23,some 49⟩,.stop 7 2 31 (-5))])
  (.fork .l 22
  (.leaf [(⟨none,some 24,some 8,some 23,some 11⟩,.early 3 2 56 5 2 23),
    (⟨none,some 24,some 8,some 23,some 41⟩,.stop 7 2 49 7),
    (⟨none,some 24,some 8,some 23,some 53⟩,.early 3 2 56 5 2 23),
    (⟨none,some 24,some 8,some 23,some 59⟩,.early 3 2 54 5 2 21),
    (⟨none,some 24,some 8,some 23,some 49⟩,.drift 5 2 6 false 271 0)])
  (.leaf [(⟨none,some 24,some 22,some 23,some 49⟩,.stop 7 2 43 1),
    (⟨none,some 24,some 22,some 23,some 32⟩,.drift 5 2 6 false 171 0),
    (⟨none,some 24,some 22,some 23,some 45⟩,.drift 5 2 6 false 143 0),
    (⟨none,some 24,some 22,some 23,some 46⟩,.drift 5 2 6 false 163 0)])))
  (.fork .k 24
  (.fork .m 52
  (.leaf [(⟨none,some 2,some 23,some 46,some 44⟩,.stop 7 2 32 (-1)),
    (⟨none,some 2,some 23,some 46,some 67⟩,.stop 5 2 20 (-1))])
  (.leaf [(⟨none,some 2,some 23,some 52,some 44⟩,.stop 7 2 34 (-1)),
    (⟨none,some 2,some 23,some 52,some 49⟩,.stop 5 2 26 (-1)),
    (⟨none,some 2,some 23,some 52,some 67⟩,.stop 5 2 22 (-1))]))
  (.fork .m 43
  (.leaf [(⟨none,some 24,some 23,some 23,some 45⟩,.drift 5 2 10 false 135 0),
    (⟨none,some 24,some 23,some 23,some 49⟩,.drift 5 2 10 false 135 0)])
  (.leaf [(⟨none,some 24,some 23,some 43,some 37⟩,.early 5 2 85 7 3 0),
    (⟨none,some 24,some 23,some 43,some 67⟩,.early 5 2 32 5 2 0),
    (⟨none,some 24,some 23,some 43,some 29⟩,.early 5 2 87 7 3 0),
    (⟨none,some 24,some 23,some 43,some 45⟩,.drift 5 2 10 false 135 0),
    (⟨none,some 24,some 23,some 43,some 49⟩,.drift 5 2 4 false 55 2)]))))
  (.fork .l 47
  (.fork .l 32
  (.leaf [(⟨none,some 2,some 30,some 23,some 30⟩,.stop 5 2 22 (-1)),
    (⟨none,some 2,some 30,some 23,some 32⟩,.stop 5 2 20 (-1)),
    (⟨none,some 2,some 30,some 23,some 45⟩,.stop 5 2 18 (-1)),
    (⟨none,some 2,some 30,some 23,some 46⟩,.stop 5 2 18 (-1)),
    (⟨none,some 2,some 30,some 23,some 47⟩,.stop 5 2 18 (-1)),
    (⟨none,some 2,some 30,some 23,some 60⟩,.stop 5 2 24 (-1))])
  (.fork .l 44
  (.leaf [(⟨none,some 2,some 32,some 23,some 30⟩,.stop 7 2 32 (-1))])
  (.leaf [(⟨none,some 2,some 44,some 23,some 30⟩,.stop 7 2 24 (-1)),
    (⟨none,some 2,some 44,some 23,some 44⟩,.early 7 2 81 7 3 0),
    (⟨none,some 2,some 44,some 23,some 48⟩,.stop 5 2 20 (-1))])))
  (.fork .l 50
  (.fork .l 49
  (.leaf [(⟨none,some 2,some 47,some 23,some 30⟩,.stop 5 2 26 (-1))])
  (.leaf [(⟨none,some 2,some 49,some 23,some 30⟩,.stop 7 2 22 (-1)),
    (⟨none,some 2,some 49,some 23,some 32⟩,.stop 5 2 24 (-1)),
    (⟨none,some 2,some 49,some 23,some 45⟩,.stop 5 2 22 (-1)),
    (⟨none,some 2,some 49,some 23,some 46⟩,.stop 5 2 22 (-1)),
    (⟨none,some 2,some 49,some 23,some 48⟩,.stop 5 2 18 (-1))]))
  (.fork .l 58
  (.leaf [(⟨none,some 2,some 50,some 23,some 30⟩,.stop 7 2 22 (-1)),
    (⟨none,some 2,some 50,some 23,some 44⟩,.early 7 2 79 7 3 0),
    (⟨none,some 2,some 50,some 23,some 48⟩,.stop 5 2 18 (-1))])
  (.leaf [(⟨none,some 2,some 58,some 23,some 30⟩,.stop 7 2 36 (-1)),
    (⟨none,some 2,some 58,some 23,some 32⟩,.stop 7 2 34 (-1)),
    (⟨none,some 2,some 58,some 23,some 46⟩,.stop 7 2 32 (-1))])))))

theorem midSet01p0OK : test .mid midSet01p0=true := by decide +kernel

def midSet01p1 : Tree :=
  (.fork .l 32
  (.fork .m 46
  (.fork .l 30
  (.leaf [(⟨none,some 24,some 23,some 45,some 29⟩,.stop 5 2 34 2),
    (⟨none,some 24,some 23,some 45,some 50⟩,.drift 5 2 0 false 39 6),
    (⟨none,some 24,some 23,some 45,some 67⟩,.drift 5 2 0 false 36 6),
    (⟨none,some 24,some 23,some 45,some 45⟩,.drift 5 2 10 false 135 1),
    (⟨none,some 24,some 23,some 45,some 49⟩,.drift 5 2 6 false 118 0),
    (⟨none,some 24,some 23,some 45,some 52⟩,.drift 5 2 0 false 41 6)])
  (.leaf [(⟨none,some 24,some 30,some 23,some 32⟩,.early 7 2 82 12 3 0),
    (⟨none,some 24,some 30,some 23,some 41⟩,.stop 7 2 49 9),
    (⟨none,some 24,some 30,some 23,some 45⟩,.drift 5 2 0 false 34 6),
    (⟨none,some 24,some 30,some 23,some 46⟩,.early 7 2 80 12 3 0),
    (⟨none,some 24,some 30,some 23,some 30⟩,.drift 5 2 6 false 74 0),
    (⟨none,some 24,some 30,some 23,some 49⟩,.early 7 2 113 13 3 0)]))
  (.fork .m 52
  (.leaf [(⟨none,some 24,some 23,some 46,some 29⟩,.stop 5 2 34 2),
    (⟨none,some 24,some 23,some 46,some 45⟩,.early 5 2 93 11 3 0)])
  (.leaf [(⟨none,some 24,some 23,some 52,some 29⟩,.stop 5 2 36 2),
    (⟨none,some 24,some 23,some 52,some 45⟩,.early 5 2 95 11 3 0),
    (⟨none,some 24,some 23,some 52,some 49⟩,.drift 7 2 6 false 67 2)])))
  (.fork .l 47
  (.fork .l 44
  (.leaf [(⟨none,some 24,some 32,some 23,some 41⟩,.stop 7 2 47 9),
    (⟨none,some 24,some 32,some 23,some 45⟩,.drift 5 2 5 false 71 1),
    (⟨none,some 24,some 32,some 23,some 49⟩,.early 7 2 111 13 3 0)])
  (.leaf [(⟨none,some 24,some 44,some 23,some 41⟩,.stop 7 2 39 9),
    (⟨none,some 24,some 44,some 23,some 45⟩,.drift 5 2 0 false 38 6),
    (⟨none,some 24,some 44,some 23,some 48⟩,.early 5 2 24 5 2 0),
    (⟨none,some 24,some 44,some 23,some 49⟩,.early 7 2 103 13 3 0)]))
  (.fork .l 49
  (.leaf [(⟨none,some 24,some 47,some 23,some 49⟩,.drift 5 2 8 false 137 0)])
  (.fork .l 50
  (.leaf [(⟨none,some 24,some 49,some 23,some 41⟩,.stop 7 2 37 4),
    (⟨none,some 24,some 49,some 23,some 48⟩,.stop 7 2 28 3),
    (⟨none,some 24,some 49,some 23,some 32⟩,.drift 5 2 6 false 133 0),
    (⟨none,some 24,some 49,some 23,some 45⟩,.drift 5 2 6 false 164 0),
    (⟨none,some 24,some 49,some 23,some 46⟩,.drift 5 2 6 false 129 0),
    (⟨none,some 24,some 49,some 23,some 49⟩,.drift 5 2 12 false 133 1)])
  (.leaf [(⟨none,some 24,some 50,some 23,some 41⟩,.stop 7 2 37 9),
    (⟨none,some 24,some 50,some 23,some 48⟩,.early 5 2 22 5 2 0),
    (⟨none,some 24,some 50,some 23,some 49⟩,.early 7 2 101 13 3 0)])))))

theorem midSet01p1OK : test .mid midSet01p1=true := by decide +kernel

def midSet01p2 : Tree :=
  (.fork .l 32
  (.fork .m 43
  (.fork .k 30
  (.fork .l 23
  (.leaf [(⟨none,some 28,some 8,some 23,some 60⟩,.early 7 2 69 5 5 0)])
  (.leaf [(⟨none,some 28,some 23,some 41,some 33⟩,.stop 5 2 29 3),
    (⟨none,some 28,some 23,some 41,some 37⟩,.stop 5 2 28 2),
    (⟨none,some 28,some 23,some 41,some 39⟩,.stop 5 2 28 3)]))
  (.fork .m 23
  (.leaf [(⟨none,some 30,some 7,some 22,some 6⟩,.drift 3 2 28 false 2 0),
    (⟨none,some 30,some 7,some 22,some 19⟩,.drift 3 2 25 false 2 0),
    (⟨none,some 30,some 7,some 22,some 29⟩,.drift 3 2 24 false 2 0),
    (⟨none,some 30,some 7,some 22,some 30⟩,.drift 3 2 24 false 2 0),
    (⟨none,some 30,some 7,some 22,some 31⟩,.drift 3 2 24 false 2 0),
    (⟨none,some 30,some 7,some 22,some 32⟩,.drift 5 2 45 false 2 0),
    (⟨none,some 30,some 7,some 22,some 33⟩,.stop 3 2 28 2),
    (⟨none,some 30,some 7,some 22,some 37⟩,.stop 3 2 27 1),
    (⟨none,some 30,some 7,some 22,some 39⟩,.early 3 2 26 3 2 0),
    (⟨none,some 30,some 7,some 22,some 41⟩,.drift 3 2 24 false 2 0),
    (⟨none,some 30,some 7,some 22,some 42⟩,.drift 3 2 24 false 2 0),
    (⟨none,some 30,some 7,some 22,some 43⟩,.drift 3 2 24 false 2 0),
    (⟨none,some 30,some 7,some 22,some 44⟩,.early 7 2 41 8 2 0),
    (⟨none,some 30,some 7,some 22,some 46⟩,.drift 5 2 43 false 2 0),
    (⟨none,some 30,some 7,some 22,some 49⟩,.drift 3 2 28 false 2 0),
    (⟨none,some 30,some 7,some 22,some 50⟩,.drift 3 2 28 false 2 0),
    (⟨none,some 30,some 7,some 22,some 67⟩,.drift 3 2 26 false 2 0)])
  (.leaf [(⟨none,some 30,some 7,some 23,some 6⟩,.drift 3 2 40 false 2 0),
    (⟨none,some 30,some 7,some 23,some 11⟩,.drift 3 2 46 false 2 0),
    (⟨none,some 30,some 7,some 23,some 13⟩,.drift 3 2 27 false 2 0),
    (⟨none,some 30,some 7,some 23,some 30⟩,.drift 3 2 32 false 2 0),
    (⟨none,some 30,some 7,some 23,some 31⟩,.drift 3 2 34 false 2 0),
    (⟨none,some 30,some 7,some 23,some 53⟩,.drift 3 2 46 false 2 0),
    (⟨none,some 30,some 7,some 23,some 59⟩,.drift 3 2 42 false 2 0)])))
  (.fork .m 46
  (.fork .m 45
  (.leaf [(⟨none,some 28,some 23,some 43,some 33⟩,.stop 5 2 41 4),
    (⟨none,some 28,some 23,some 43,some 67⟩,.early 5 2 61 5 3 0)])
  (.leaf [(⟨none,some 28,some 23,some 45,some 43⟩,.stop 5 2 42 4)]))
  (.fork .m 52
  (.leaf [(⟨none,some 28,some 23,some 46,some 43⟩,.early 5 2 79 5 3 0),
    (⟨none,some 28,some 23,some 46,some 44⟩,.early 7 2 71 7 3 0)])
  (.leaf [(⟨none,some 28,some 23,some 52,some 44⟩,.early 7 2 73 7 3 0),
    (⟨none,some 28,some 23,some 52,some 43⟩,.early 5 2 87 5 3 0)]))))
  (.fork .l 50
  (.fork .l 33
  (.leaf [(⟨none,some 28,some 32,some 23,some 44⟩,.early 7 2 85 7 3 0),
    (⟨none,some 28,some 32,some 23,some 51⟩,.early 5 2 49 2 8 0)])
  (.fork .l 44
  (.leaf [(⟨none,some 28,some 33,some 23,some 19⟩,.stop 5 2 35 1),
    (⟨none,some 28,some 33,some 23,some 47⟩,.stop 7 2 42 1),
    (⟨none,some 28,some 33,some 23,some 51⟩,.stop 7 2 43 1)])
  (.leaf [(⟨none,some 28,some 44,some 23,some 44⟩,.early 7 2 77 7 3 0),
    (⟨none,some 28,some 44,some 23,some 48⟩,.early 5 2 53 5 3 0)])))
  (.fork .k 28
  (.leaf [(⟨none,some 24,some 58,some 23,some 11⟩,.early 3 2 58 5 2 23),
    (⟨none,some 24,some 58,some 23,some 41⟩,.stop 7 2 51 7),
    (⟨none,some 24,some 58,some 23,some 59⟩,.early 3 2 56 5 2 21),
    (⟨none,some 24,some 58,some 23,some 30⟩,.drift 5 2 6 false 88 0),
    (⟨none,some 24,some 58,some 23,some 32⟩,.drift 5 2 6 false 86 0),
    (⟨none,some 24,some 58,some 23,some 46⟩,.drift 5 2 6 false 84 0),
    (⟨none,some 24,some 58,some 23,some 49⟩,.drift 5 2 6 false 259 0)])
  (.fork .l 58
  (.leaf [(⟨none,some 28,some 50,some 23,some 44⟩,.early 7 2 75 7 3 0),
    (⟨none,some 28,some 50,some 23,some 48⟩,.early 5 2 51 5 3 0)])
  (.leaf [(⟨none,some 28,some 58,some 23,some 19⟩,.stop 5 2 39 4)])))))

theorem midSet01p2OK : test .mid midSet01p2=true := by decide +kernel

def midSet01p3 : Tree :=
  (.fork .l 32
  (.fork .m 43
  (.fork .k 32
  (.fork .l 23
  (.leaf [(⟨none,some 30,some 8,some 23,some 6⟩,.drift 3 2 34 false 2 0),
    (⟨none,some 30,some 8,some 23,some 11⟩,.drift 3 2 38 false 2 0),
    (⟨none,some 30,some 8,some 23,some 13⟩,.drift 3 2 0 false 36 4),
    (⟨none,some 30,some 8,some 23,some 30⟩,.drift 3 2 30 false 2 0),
    (⟨none,some 30,some 8,some 23,some 31⟩,.drift 3 2 32 false 2 0),
    (⟨none,some 30,some 8,some 23,some 32⟩,.drift 3 2 28 false 2 0),
    (⟨none,some 30,some 8,some 23,some 34⟩,.drift 3 2 0 false 32 4),
    (⟨none,some 30,some 8,some 23,some 36⟩,.drift 3 2 0 false 30 4),
    (⟨none,some 30,some 8,some 23,some 38⟩,.drift 3 2 0 false 28 4),
    (⟨none,some 30,some 8,some 23,some 46⟩,.drift 3 2 26 false 2 0),
    (⟨none,some 30,some 8,some 23,some 53⟩,.drift 3 2 38 false 2 0),
    (⟨none,some 30,some 8,some 23,some 59⟩,.drift 3 2 36 false 2 0),
    (⟨none,some 30,some 8,some 23,some 60⟩,.drift 3 2 32 false 2 0)])
  (.leaf [(⟨none,some 30,some 23,some 22,some 49⟩,.drift 3 2 20 false 2 0),
    (⟨none,some 30,some 23,some 22,some 50⟩,.drift 3 2 20 false 2 0)]))
  (.leaf [(⟨none,some 32,some 7,some 22,some 33⟩,.stop 3 2 26 2),
    (⟨none,some 32,some 7,some 22,some 37⟩,.stop 3 2 25 1),
    (⟨none,some 32,some 7,some 22,some 39⟩,.early 3 2 24 3 2 0),
    (⟨none,some 32,some 7,some 22,some 43⟩,.early 3 2 33 4 2 0),
    (⟨none,some 32,some 7,some 22,some 44⟩,.early 7 2 39 8 2 0),
    (⟨none,some 32,some 7,some 22,some 67⟩,.early 5 2 101 5 3 0)]))
  (.fork .m 45
  (.leaf [(⟨none,some 30,some 23,some 43,some 49⟩,.drift 3 2 17 false 2 0),
    (⟨none,some 30,some 23,some 43,some 51⟩,.drift 5 2 27 false 2 0),
    (⟨none,some 30,some 23,some 43,some 52⟩,.drift 3 2 8 false 25 0)])
  (.fork .m 52
  (.leaf [(⟨none,some 30,some 23,some 45,some 49⟩,.drift 3 2 21 false 2 0),
    (⟨none,some 30,some 23,some 45,some 50⟩,.drift 3 2 21 false 2 0),
    (⟨none,some 30,some 23,some 45,some 52⟩,.drift 3 2 23 false 2 0)])
  (.leaf [(⟨none,some 30,some 23,some 52,some 49⟩,.drift 3 2 23 false 2 0)]))))
  (.fork .l 47
  (.fork .l 44
  (.leaf [(⟨none,some 30,some 32,some 23,some 5⟩,.drift 3 2 31 false 2 0),
    (⟨none,some 30,some 32,some 23,some 6⟩,.drift 3 2 31 false 2 0),
    (⟨none,some 30,some 32,some 23,some 29⟩,.drift 3 2 27 false 2 0),
    (⟨none,some 30,some 32,some 23,some 30⟩,.drift 3 2 27 false 2 0),
    (⟨none,some 30,some 32,some 23,some 31⟩,.drift 3 2 27 false 2 0),
    (⟨none,some 30,some 32,some 23,some 53⟩,.drift 3 2 33 false 2 0)])
  (.leaf [(⟨none,some 30,some 44,some 23,some 5⟩,.drift 3 2 23 false 2 0),
    (⟨none,some 30,some 44,some 23,some 6⟩,.drift 3 2 23 false 2 0),
    (⟨none,some 30,some 44,some 23,some 29⟩,.drift 3 2 19 false 2 0),
    (⟨none,some 30,some 44,some 23,some 30⟩,.drift 3 2 19 false 2 0),
    (⟨none,some 30,some 44,some 23,some 31⟩,.drift 3 2 19 false 2 0),
    (⟨none,some 30,some 44,some 23,some 45⟩,.drift 3 2 14 false 10 0),
    (⟨none,some 30,some 44,some 23,some 48⟩,.drift 5 2 19 false 2 0),
    (⟨none,some 30,some 44,some 23,some 53⟩,.drift 3 2 25 false 2 0)]))
  (.fork .l 50
  (.leaf [(⟨none,some 30,some 47,some 23,some 6⟩,.drift 3 2 22 false 2 0),
    (⟨none,some 30,some 47,some 23,some 29⟩,.drift 3 2 18 false 2 0),
    (⟨none,some 30,some 47,some 23,some 30⟩,.drift 3 2 18 false 2 0),
    (⟨none,some 30,some 47,some 23,some 31⟩,.drift 3 2 18 false 2 0),
    (⟨none,some 30,some 47,some 23,some 37⟩,.stop 3 2 21 1)])
  (.fork .l 60
  (.leaf [(⟨none,some 30,some 50,some 23,some 5⟩,.drift 3 2 21 false 2 0),
    (⟨none,some 30,some 50,some 23,some 6⟩,.drift 3 2 21 false 2 0),
    (⟨none,some 30,some 50,some 23,some 29⟩,.drift 3 2 17 false 2 0),
    (⟨none,some 30,some 50,some 23,some 30⟩,.drift 3 2 17 false 2 0),
    (⟨none,some 30,some 50,some 23,some 31⟩,.drift 3 2 17 false 2 0),
    (⟨none,some 30,some 50,some 23,some 48⟩,.drift 5 2 17 false 2 0),
    (⟨none,some 30,some 50,some 23,some 53⟩,.drift 3 2 23 false 2 0)])
  (.leaf [(⟨none,some 30,some 60,some 23,some 5⟩,.drift 3 2 35 false 2 0),
    (⟨none,some 30,some 60,some 23,some 6⟩,.drift 3 2 35 false 2 0),
    (⟨none,some 30,some 60,some 23,some 7⟩,.drift 3 2 35 false 2 0),
    (⟨none,some 30,some 60,some 23,some 11⟩,.early 2 4 0 3 3 44),
    (⟨none,some 30,some 60,some 23,some 13⟩,.drift 3 2 35 false 2 0),
    (⟨none,some 30,some 60,some 23,some 15⟩,.drift 3 2 35 false 2 0),
    (⟨none,some 30,some 60,some 23,some 29⟩,.drift 3 2 31 false 2 0),
    (⟨none,some 30,some 60,some 23,some 30⟩,.drift 3 2 31 false 2 0),
    (⟨none,some 30,some 60,some 23,some 31⟩,.drift 3 2 31 false 2 0),
    (⟨none,some 30,some 60,some 23,some 32⟩,.stop 3 2 35 (-2)),
    (⟨none,some 30,some 60,some 23,some 34⟩,.stop 3 2 35 2),
    (⟨none,some 30,some 60,some 23,some 36⟩,.stop 3 2 43 5),
    (⟨none,some 30,some 60,some 23,some 37⟩,.stop 3 2 34 1),
    (⟨none,some 30,some 60,some 23,some 38⟩,.stop 3 2 41 5),
    (⟨none,some 30,some 60,some 23,some 46⟩,.stop 3 2 33 (-2)),
    (⟨none,some 30,some 60,some 23,some 53⟩,.drift 3 2 37 false 2 0),
    (⟨none,some 30,some 60,some 23,some 59⟩,.early 2 4 0 3 3 42),
    (⟨none,some 30,some 60,some 23,some 66⟩,.drift 3 2 33 false 2 0),
    (⟨none,some 30,some 60,some 23,some 68⟩,.stop 3 2 36 6)])))))

theorem midSet01p3OK : test .mid midSet01p3=true := by decide +kernel

def midSet01p4 : Tree :=
  (.fork .m 30
  (.fork .l 44
  (.fork .l 23
  (.leaf [(⟨none,some 32,some 8,some 23,some 11⟩,.early 3 2 45 4 4 0),
    (⟨none,some 32,some 8,some 23,some 13⟩,.drift 3 2 0 false 34 4),
    (⟨none,some 32,some 8,some 23,some 34⟩,.drift 3 2 0 false 30 4),
    (⟨none,some 32,some 8,some 23,some 36⟩,.drift 3 2 0 false 28 4),
    (⟨none,some 32,some 8,some 23,some 38⟩,.drift 3 2 0 false 26 4),
    (⟨none,some 32,some 8,some 23,some 51⟩,.early 3 2 32 7 2 46),
    (⟨none,some 32,some 8,some 23,some 53⟩,.early 3 2 45 4 4 0),
    (⟨none,some 32,some 8,some 23,some 59⟩,.early 3 2 43 4 4 0),
    (⟨none,some 32,some 8,some 23,some 60⟩,.early 3 2 41 4 4 0),
    (⟨none,some 32,some 8,some 23,some 6⟩,.drift 5 2 14 false 67 0),
    (⟨none,some 32,some 8,some 23,some 30⟩,.drift 5 2 14 false 65 0),
    (⟨none,some 32,some 8,some 23,some 31⟩,.drift 5 2 12 false 65 0),
    (⟨none,some 32,some 8,some 23,some 32⟩,.drift 5 2 12 false 63 0),
    (⟨none,some 32,some 8,some 23,some 46⟩,.drift 5 2 12 false 61 2)])
  (.fork .l 32
  (.fork .m 23
  (.leaf [(⟨none,some 32,some 23,some 22,some 49⟩,.drift 3 2 10 false 11 0),
    (⟨none,some 32,some 23,some 22,some 50⟩,.drift 3 2 10 false 11 0)])
  (.leaf [(⟨none,some 32,some 23,some 23,some 49⟩,.drift 3 2 10 false 11 0),
    (⟨none,some 32,some 23,some 23,some 51⟩,.drift 3 2 21 false 11 1)]))
  (.leaf [(⟨none,some 32,some 32,some 23,some 51⟩,.early 3 2 22 7 2 36)])))
  (.fork .l 50
  (.fork .l 47
  (.leaf [(⟨none,some 32,some 44,some 23,some 5⟩,.drift 3 2 10 false 14 0),
    (⟨none,some 32,some 44,some 23,some 6⟩,.drift 3 2 10 false 14 0),
    (⟨none,some 32,some 44,some 23,some 19⟩,.drift 3 2 10 false 11 0),
    (⟨none,some 32,some 44,some 23,some 29⟩,.drift 3 2 10 false 10 0),
    (⟨none,some 32,some 44,some 23,some 30⟩,.drift 3 2 10 false 10 0),
    (⟨none,some 32,some 44,some 23,some 31⟩,.drift 3 2 10 false 10 0),
    (⟨none,some 32,some 44,some 23,some 41⟩,.drift 3 2 10 false 9 0),
    (⟨none,some 32,some 44,some 23,some 45⟩,.drift 3 2 12 false 8 0),
    (⟨none,some 32,some 44,some 23,some 48⟩,.early 3 2 18 5 2 16),
    (⟨none,some 32,some 44,some 23,some 49⟩,.drift 3 2 10 false 14 0),
    (⟨none,some 32,some 44,some 23,some 51⟩,.drift 3 2 23 false 17 3),
    (⟨none,some 32,some 44,some 23,some 53⟩,.drift 3 2 10 false 16 0),
    (⟨none,some 32,some 44,some 23,some 67⟩,.drift 3 2 10 false 12 0)])
  (.leaf [(⟨none,some 32,some 47,some 23,some 6⟩,.drift 3 2 10 false 13 0),
    (⟨none,some 32,some 47,some 23,some 19⟩,.drift 3 2 10 false 10 0),
    (⟨none,some 32,some 47,some 23,some 29⟩,.drift 3 2 10 false 9 0),
    (⟨none,some 32,some 47,some 23,some 30⟩,.drift 3 2 10 false 9 0),
    (⟨none,some 32,some 47,some 23,some 31⟩,.drift 3 2 10 false 9 0),
    (⟨none,some 32,some 47,some 23,some 33⟩,.stop 3 2 20 2),
    (⟨none,some 32,some 47,some 23,some 37⟩,.stop 3 2 19 1),
    (⟨none,some 32,some 47,some 23,some 41⟩,.drift 3 2 10 false 8 0),
    (⟨none,some 32,some 47,some 23,some 49⟩,.drift 3 2 10 false 13 0),
    (⟨none,some 32,some 47,some 23,some 51⟩,.drift 3 2 22 false 13 2),
    (⟨none,some 32,some 47,some 23,some 67⟩,.drift 3 2 10 false 11 0)]))
  (.fork .l 51
  (.leaf [(⟨none,some 32,some 50,some 23,some 5⟩,.drift 3 2 10 false 12 0),
    (⟨none,some 32,some 50,some 23,some 6⟩,.drift 3 2 10 false 12 0),
    (⟨none,some 32,some 50,some 23,some 19⟩,.drift 3 2 10 false 9 0),
    (⟨none,some 32,some 50,some 23,some 29⟩,.drift 3 2 10 false 8 0),
    (⟨none,some 32,some 50,some 23,some 30⟩,.drift 3 2 10 false 8 0),
    (⟨none,some 32,some 50,some 23,some 31⟩,.drift 3 2 10 false 8 0),
    (⟨none,some 32,some 50,some 23,some 41⟩,.drift 3 2 10 false 7 0),
    (⟨none,some 32,some 50,some 23,some 48⟩,.early 3 2 16 5 2 16),
    (⟨none,some 32,some 50,some 23,some 49⟩,.drift 3 2 10 false 12 0),
    (⟨none,some 32,some 50,some 23,some 51⟩,.drift 3 2 21 false 15 3),
    (⟨none,some 32,some 50,some 23,some 53⟩,.drift 3 2 10 false 14 0),
    (⟨none,some 32,some 50,some 23,some 67⟩,.drift 3 2 10 false 10 0)])
  (.leaf [(⟨none,some 32,some 51,some 23,some 11⟩,.early 2 4 0 3 3 40),
    (⟨none,some 32,some 51,some 23,some 33⟩,.stop 3 2 31 2),
    (⟨none,some 32,some 51,some 23,some 34⟩,.stop 3 2 31 2),
    (⟨none,some 32,some 51,some 23,some 36⟩,.stop 3 2 39 5),
    (⟨none,some 32,some 51,some 23,some 37⟩,.stop 3 2 30 1),
    (⟨none,some 32,some 51,some 23,some 38⟩,.stop 3 2 37 5),
    (⟨none,some 32,some 51,some 23,some 47⟩,.early 3 2 27 3 2 11),
    (⟨none,some 32,some 51,some 23,some 48⟩,.early 5 2 25 6 2 0),
    (⟨none,some 32,some 51,some 23,some 51⟩,.early 3 2 24 7 2 38),
    (⟨none,some 32,some 51,some 23,some 59⟩,.early 2 4 0 3 3 38),
    (⟨none,some 32,some 51,some 23,some 68⟩,.stop 3 2 32 6)]))))
  (.fork .m 45
  (.fork .m 42
  (.fork .m 32
  (.leaf [(⟨none,some 32,some 23,some 30,some 49⟩,.drift 3 2 10 false 8 0),
    (⟨none,some 32,some 23,some 30,some 50⟩,.drift 3 2 10 false 8 0),
    (⟨none,some 32,some 23,some 30,some 51⟩,.drift 3 2 10 false 8 0)])
  (.leaf [(⟨none,some 32,some 23,some 32,some 49⟩,.drift 3 2 10 false 6 0)]))
  (.fork .m 43
  (.leaf [(⟨none,some 32,some 23,some 42,some 51⟩,.early 3 2 27 5 2 13),
    (⟨none,some 32,some 23,some 42,some 52⟩,.drift 3 2 10 false 5 0)])
  (.leaf [(⟨none,some 32,some 23,some 43,some 49⟩,.drift 3 2 10 false 7 0)])))
  (.fork .m 51
  (.fork .m 48
  (.leaf [(⟨none,some 32,some 23,some 45,some 49⟩,.drift 3 2 10 false 12 0),
    (⟨none,some 32,some 23,some 45,some 50⟩,.drift 3 2 10 false 12 0),
    (⟨none,some 32,some 23,some 45,some 52⟩,.drift 3 2 10 false 14 0)])
  (.leaf [(⟨none,some 32,some 23,some 48,some 49⟩,.stop 3 2 22 6),
    (⟨none,some 32,some 23,some 48,some 51⟩,.early 3 2 29 5 2 13)]))
  (.fork .m 52
  (.leaf [(⟨none,some 32,some 23,some 51,some 49⟩,.early 3 2 29 4 2 0),
    (⟨none,some 32,some 23,some 51,some 51⟩,.early 3 2 27 4 2 0),
    (⟨none,some 32,some 23,some 51,some 52⟩,.early 7 2 33 8 2 0)])
  (.fork .m 58
  (.leaf [(⟨none,some 32,some 23,some 52,some 49⟩,.early 5 2 67 10 2 0)])
  (.leaf [(⟨none,some 32,some 23,some 58,some 50⟩,.stop 3 2 23 5)]))))))

theorem midSet01p4OK : test .mid midSet01p4=true := by decide +kernel

def midSet01p5 : Tree :=
  (.fork .l 27
  (.fork .m 45
  (.fork .m 23
  (.leaf [(⟨none,some 45,some 23,some 22,some 44⟩,.drift 3 2 15 false 6 0),
    (⟨none,some 45,some 23,some 22,some 49⟩,.drift 3 2 13 false 6 0),
    (⟨none,some 45,some 23,some 22,some 50⟩,.drift 3 2 13 false 6 0)])
  (.fork .m 43
  (.leaf [(⟨none,some 45,some 23,some 23,some 49⟩,.drift 3 2 13 false 6 0),
    (⟨none,some 45,some 23,some 23,some 51⟩,.drift 3 2 19 false 6 0)])
  (.leaf [(⟨none,some 45,some 23,some 43,some 44⟩,.drift 3 2 8 false 7 0),
    (⟨none,some 45,some 23,some 43,some 49⟩,.drift 3 2 13 false 6 0),
    (⟨none,some 45,some 23,some 43,some 51⟩,.drift 3 2 23 false 6 0),
    (⟨none,some 45,some 23,some 43,some 52⟩,.early 5 2 31 4 4 0)])))
  (.fork .m 51
  (.fork .m 46
  (.leaf [(⟨none,some 45,some 23,some 45,some 44⟩,.drift 3 2 15 false 6 1),
    (⟨none,some 45,some 23,some 45,some 49⟩,.drift 3 2 13 false 6 1),
    (⟨none,some 45,some 23,some 45,some 50⟩,.drift 3 2 13 false 6 1),
    (⟨none,some 45,some 23,some 45,some 52⟩,.drift 3 2 15 false 6 1)])
  (.leaf [(⟨none,some 45,some 23,some 46,some 44⟩,.drift 3 2 9 false 6 1)]))
  (.fork .m 52
  (.leaf [(⟨none,some 45,some 23,some 51,some 44⟩,.drift 3 2 16 false 6 0),
    (⟨none,some 45,some 23,some 51,some 49⟩,.drift 3 2 16 false 6 0),
    (⟨none,some 45,some 23,some 51,some 50⟩,.drift 3 2 14 false 6 0),
    (⟨none,some 45,some 23,some 51,some 51⟩,.drift 3 2 14 false 6 0),
    (⟨none,some 45,some 23,some 51,some 52⟩,.drift 3 2 18 false 6 0)])
  (.leaf [(⟨none,some 45,some 23,some 52,some 44⟩,.drift 3 2 7 false 8 0),
    (⟨none,some 45,some 23,some 52,some 49⟩,.drift 3 2 19 false 6 0)]))))
  (.fork .l 47
  (.fork .l 44
  (.leaf [(⟨none,some 45,some 27,some 23,some 33⟩,.stop 3 2 23 2),
    (⟨none,some 45,some 27,some 23,some 34⟩,.stop 3 2 23 2),
    (⟨none,some 45,some 27,some 23,some 36⟩,.stop 3 2 31 3),
    (⟨none,some 45,some 27,some 23,some 37⟩,.stop 3 2 22 1),
    (⟨none,some 45,some 27,some 23,some 38⟩,.stop 3 2 29 3),
    (⟨none,some 45,some 27,some 23,some 68⟩,.stop 3 2 24 4)])
  (.leaf [(⟨none,some 45,some 44,some 23,some 5⟩,.drift 3 2 11 false 12 0),
    (⟨none,some 45,some 44,some 23,some 6⟩,.drift 3 2 11 false 12 0),
    (⟨none,some 45,some 44,some 23,some 19⟩,.drift 3 2 11 false 9 0),
    (⟨none,some 45,some 44,some 23,some 29⟩,.drift 3 2 11 false 8 0),
    (⟨none,some 45,some 44,some 23,some 30⟩,.drift 3 2 11 false 8 0),
    (⟨none,some 45,some 44,some 23,some 31⟩,.drift 3 2 11 false 8 0),
    (⟨none,some 45,some 44,some 23,some 41⟩,.drift 3 2 11 false 7 0),
    (⟨none,some 45,some 44,some 23,some 42⟩,.drift 3 2 11 false 7 0),
    (⟨none,some 45,some 44,some 23,some 43⟩,.drift 3 2 11 false 7 0),
    (⟨none,some 45,some 44,some 23,some 45⟩,.drift 3 2 11 false 6 0),
    (⟨none,some 45,some 44,some 23,some 48⟩,.drift 3 2 17 false 11 0),
    (⟨none,some 45,some 44,some 23,some 49⟩,.drift 3 2 11 false 12 0),
    (⟨none,some 45,some 44,some 23,some 51⟩,.drift 3 2 21 false 12 2),
    (⟨none,some 45,some 44,some 23,some 53⟩,.drift 3 2 11 false 14 0),
    (⟨none,some 45,some 44,some 23,some 60⟩,.stop 3 2 32 (-4)),
    (⟨none,some 45,some 44,some 23,some 67⟩,.drift 3 2 11 false 10 0)]))
  (.fork .k 45
  (.leaf [(⟨none,some 32,some 60,some 23,some 5⟩,.stop 3 2 37 (-2)),
    (⟨none,some 32,some 60,some 23,some 6⟩,.stop 3 2 37 (-2)),
    (⟨none,some 32,some 60,some 23,some 7⟩,.stop 3 2 37 (-2)),
    (⟨none,some 32,some 60,some 23,some 11⟩,.early 2 4 0 3 3 40),
    (⟨none,some 32,some 60,some 23,some 13⟩,.stop 3 2 37 (-2)),
    (⟨none,some 32,some 60,some 23,some 15⟩,.stop 3 2 37 (-2)),
    (⟨none,some 32,some 60,some 23,some 19⟩,.stop 3 2 34 (-2)),
    (⟨none,some 32,some 60,some 23,some 29⟩,.stop 3 2 33 (-2)),
    (⟨none,some 32,some 60,some 23,some 30⟩,.stop 3 2 33 (-2)),
    (⟨none,some 32,some 60,some 23,some 31⟩,.stop 3 2 33 (-2)),
    (⟨none,some 32,some 60,some 23,some 32⟩,.stop 3 2 31 (-2)),
    (⟨none,some 32,some 60,some 23,some 33⟩,.stop 3 2 31 2),
    (⟨none,some 32,some 60,some 23,some 34⟩,.stop 3 2 31 2),
    (⟨none,some 32,some 60,some 23,some 36⟩,.stop 3 2 39 5),
    (⟨none,some 32,some 60,some 23,some 37⟩,.stop 3 2 30 1),
    (⟨none,some 32,some 60,some 23,some 38⟩,.stop 3 2 37 5),
    (⟨none,some 32,some 60,some 23,some 41⟩,.stop 3 2 32 (-2)),
    (⟨none,some 32,some 60,some 23,some 46⟩,.stop 3 2 29 (-2)),
    (⟨none,some 32,some 60,some 23,some 49⟩,.stop 5 2 28 (-2)),
    (⟨none,some 32,some 60,some 23,some 51⟩,.stop 3 2 49 (-2)),
    (⟨none,some 32,some 60,some 23,some 53⟩,.stop 3 2 39 (-2)),
    (⟨none,some 32,some 60,some 23,some 59⟩,.early 2 4 0 3 3 38),
    (⟨none,some 32,some 60,some 23,some 66⟩,.stop 3 2 35 (-2)),
    (⟨none,some 32,some 60,some 23,some 67⟩,.stop 3 2 35 (-2)),
    (⟨none,some 32,some 60,some 23,some 68⟩,.stop 3 2 32 6)])
  (.fork .l 50
  (.leaf [(⟨none,some 45,some 47,some 23,some 6⟩,.drift 3 2 9 false 13 1),
    (⟨none,some 45,some 47,some 23,some 19⟩,.early 3 2 19 3 2 9),
    (⟨none,some 45,some 47,some 23,some 29⟩,.drift 3 3 84 true 1 0),
    (⟨none,some 45,some 47,some 23,some 30⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 45,some 47,some 23,some 33⟩,.stop 3 2 18 2),
    (⟨none,some 45,some 47,some 23,some 37⟩,.stop 3 2 17 1),
    (⟨none,some 45,some 47,some 23,some 42⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 45,some 47,some 23,some 49⟩,.drift 3 2 9 false 13 1),
    (⟨none,some 45,some 47,some 23,some 67⟩,.drift 3 2 9 false 11 1)])
  (.leaf [(⟨none,some 45,some 50,some 23,some 5⟩,.drift 3 2 9 false 10 0),
    (⟨none,some 45,some 50,some 23,some 6⟩,.drift 3 2 9 false 10 0),
    (⟨none,some 45,some 50,some 23,some 19⟩,.drift 3 2 9 false 7 0),
    (⟨none,some 45,some 50,some 23,some 29⟩,.drift 3 2 9 false 6 0),
    (⟨none,some 45,some 50,some 23,some 30⟩,.drift 3 2 9 false 6 0),
    (⟨none,some 45,some 50,some 23,some 31⟩,.drift 3 2 9 false 6 0),
    (⟨none,some 45,some 50,some 23,some 41⟩,.drift 3 2 9 false 5 0),
    (⟨none,some 45,some 50,some 23,some 42⟩,.drift 3 2 9 false 5 0),
    (⟨none,some 45,some 50,some 23,some 43⟩,.drift 3 2 9 false 5 0),
    (⟨none,some 45,some 50,some 23,some 48⟩,.drift 3 2 9 false 7 0),
    (⟨none,some 45,some 50,some 23,some 49⟩,.drift 3 2 9 false 10 0),
    (⟨none,some 45,some 50,some 23,some 51⟩,.drift 3 2 19 false 10 2),
    (⟨none,some 45,some 50,some 23,some 53⟩,.drift 3 2 9 false 12 0),
    (⟨none,some 45,some 50,some 23,some 60⟩,.stop 3 2 30 (-4)),
    (⟨none,some 45,some 50,some 23,some 67⟩,.drift 3 2 9 false 8 0)])))))

theorem midSet01p5OK : test .mid midSet01p5=true := by decide +kernel

def midSet01p6 : Tree :=
  (.fork .m 25
  (.fork .l 23
  (.fork .l 8
  (.fork .m 23
  (.leaf [(⟨none,some 46,some 7,some 22,some 33⟩,.stop 3 2 24 2),
    (⟨none,some 46,some 7,some 22,some 37⟩,.stop 3 2 23 1),
    (⟨none,some 46,some 7,some 22,some 39⟩,.early 3 2 22 3 2 0),
    (⟨none,some 46,some 7,some 22,some 43⟩,.early 3 2 21 3 2 9),
    (⟨none,some 46,some 7,some 22,some 44⟩,.early 5 2 73 5 3 0),
    (⟨none,some 46,some 7,some 22,some 50⟩,.stop 5 2 63 5),
    (⟨none,some 46,some 7,some 22,some 67⟩,.early 5 2 85 5 3 0)])
  (.leaf [(⟨none,some 46,some 7,some 23,some 42⟩,.drift 3 2 21 false 10 3),
    (⟨none,some 46,some 7,some 23,some 43⟩,.early 5 2 18 5 2 8)]))
  (.leaf [(⟨none,some 46,some 8,some 23,some 6⟩,.drift 3 2 9 false 18 5),
    (⟨none,some 46,some 8,some 23,some 11⟩,.drift 3 2 9 false 22 5),
    (⟨none,some 46,some 8,some 23,some 13⟩,.drift 3 2 0 false 32 4),
    (⟨none,some 46,some 8,some 23,some 30⟩,.drift 3 2 9 false 18 5),
    (⟨none,some 46,some 8,some 23,some 31⟩,.drift 3 2 9 false 16 5),
    (⟨none,some 46,some 8,some 23,some 32⟩,.drift 3 2 9 false 16 5),
    (⟨none,some 46,some 8,some 23,some 34⟩,.drift 3 2 0 false 28 4),
    (⟨none,some 46,some 8,some 23,some 36⟩,.drift 3 2 0 false 26 4),
    (⟨none,some 46,some 8,some 23,some 38⟩,.drift 3 2 0 false 24 4),
    (⟨none,some 46,some 8,some 23,some 42⟩,.drift 3 2 9 false 25 5),
    (⟨none,some 46,some 8,some 23,some 46⟩,.drift 3 2 9 false 14 5),
    (⟨none,some 46,some 8,some 23,some 49⟩,.drift 3 2 9 false 21 5),
    (⟨none,some 46,some 8,some 23,some 53⟩,.drift 3 2 9 false 22 5),
    (⟨none,some 46,some 8,some 23,some 59⟩,.drift 3 2 9 false 20 5),
    (⟨none,some 46,some 8,some 23,some 60⟩,.drift 3 2 9 false 20 5),
    (⟨none,some 46,some 8,some 23,some 43⟩,.drift 5 2 6 false 96 0)]))
  (.fork .m 23
  (.fork .m 22
  (.leaf [(⟨none,some 46,some 23,some 8,some 44⟩,.early 5 2 24 7 2 20)])
  (.leaf [(⟨none,some 46,some 23,some 22,some 44⟩,.drift 3 2 9 false 11 1),
    (⟨none,some 46,some 23,some 22,some 49⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 46,some 23,some 22,some 50⟩,.drift 3 2 9 false 9 1)]))
  (.fork .k 46
  (.leaf [(⟨none,some 45,some 51,some 23,some 5⟩,.drift 3 2 17 false 7 0),
    (⟨none,some 45,some 51,some 23,some 6⟩,.drift 3 2 17 false 7 0),
    (⟨none,some 45,some 51,some 23,some 7⟩,.drift 3 2 17 false 7 0),
    (⟨none,some 45,some 51,some 23,some 11⟩,.stop 3 2 26 2),
    (⟨none,some 45,some 51,some 23,some 13⟩,.drift 3 2 17 false 7 0),
    (⟨none,some 45,some 51,some 23,some 15⟩,.drift 3 2 17 false 7 0),
    (⟨none,some 45,some 51,some 23,some 19⟩,.drift 3 2 16 false 7 0),
    (⟨none,some 45,some 51,some 23,some 29⟩,.drift 3 2 16 false 7 0),
    (⟨none,some 45,some 51,some 23,some 30⟩,.drift 3 2 16 false 7 0),
    (⟨none,some 45,some 51,some 23,some 31⟩,.drift 3 2 16 false 7 0),
    (⟨none,some 45,some 51,some 23,some 32⟩,.drift 3 2 8 false 9 0),
    (⟨none,some 45,some 51,some 23,some 33⟩,.stop 3 2 20 2),
    (⟨none,some 45,some 51,some 23,some 34⟩,.stop 3 2 20 2),
    (⟨none,some 45,some 51,some 23,some 36⟩,.stop 3 2 28 4),
    (⟨none,some 45,some 51,some 23,some 37⟩,.stop 3 2 19 1),
    (⟨none,some 45,some 51,some 23,some 38⟩,.stop 3 2 26 4),
    (⟨none,some 45,some 51,some 23,some 41⟩,.drift 3 2 16 false 7 1),
    (⟨none,some 45,some 51,some 23,some 42⟩,.drift 3 2 11 false 5 1),
    (⟨none,some 45,some 51,some 23,some 43⟩,.drift 3 2 26 false 7 1),
    (⟨none,some 45,some 51,some 23,some 45⟩,.drift 3 2 16 false 7 2),
    (⟨none,some 45,some 51,some 23,some 46⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 45,some 51,some 23,some 47⟩,.drift 3 2 30 false 7 2),
    (⟨none,some 45,some 51,some 23,some 49⟩,.drift 3 2 16 false 7 1),
    (⟨none,some 45,some 51,some 23,some 51⟩,.drift 3 2 22 false 7 1),
    (⟨none,some 45,some 51,some 23,some 53⟩,.drift 3 2 19 false 7 0),
    (⟨none,some 45,some 51,some 23,some 59⟩,.stop 3 2 24 2),
    (⟨none,some 45,some 51,some 23,some 60⟩,.stop 3 2 24 (-3)),
    (⟨none,some 45,some 51,some 23,some 66⟩,.drift 3 2 16 false 7 0),
    (⟨none,some 45,some 51,some 23,some 67⟩,.drift 3 2 16 false 7 0),
    (⟨none,some 45,some 51,some 23,some 68⟩,.stop 3 2 21 5),
    (⟨none,some 45,some 51,some 23,some 48⟩,.early 5 3 270 3 2 398)])
  (.leaf [(⟨none,some 46,some 23,some 23,some 49⟩,.drift 3 2 9 false 9 1)]))))
  (.fork .m 33
  (.fork .m 30
  (.leaf [(⟨none,some 46,some 23,some 25,some 52⟩,.drift 3 2 9 false 7 1)])
  (.fork .m 32
  (.leaf [(⟨none,some 46,some 23,some 30,some 44⟩,.drift 3 2 9 false 8 1),
    (⟨none,some 46,some 23,some 30,some 49⟩,.drift 3 2 9 false 6 1),
    (⟨none,some 46,some 23,some 30,some 50⟩,.drift 3 2 9 false 6 1),
    (⟨none,some 46,some 23,some 30,some 51⟩,.drift 3 2 9 false 6 1)])
  (.leaf [(⟨none,some 46,some 23,some 32,some 44⟩,.early 3 2 29 6 2 0),
    (⟨none,some 46,some 23,some 32,some 49⟩,.drift 3 2 8 false 6 0)])))
  (.fork .m 42
  (.fork .m 41
  (.leaf [(⟨none,some 46,some 23,some 33,some 44⟩,.stop 3 2 19 1),
    (⟨none,some 46,some 23,some 33,some 49⟩,.stop 3 2 17 3),
    (⟨none,some 46,some 23,some 33,some 50⟩,.stop 3 2 17 1),
    (⟨none,some 46,some 23,some 33,some 51⟩,.stop 3 2 17 1),
    (⟨none,some 46,some 23,some 33,some 52⟩,.drift 3 2 8 false 7 0)])
  (.leaf [(⟨none,some 46,some 23,some 41,some 44⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 46,some 23,some 41,some 49⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 46,some 23,some 41,some 50⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 46,some 23,some 41,some 51⟩,.drift 3 2 9 false 5 1)]))
  (.fork .m 43
  (.leaf [(⟨none,some 46,some 23,some 42,some 44⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 46,some 23,some 42,some 49⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 46,some 23,some 42,some 50⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 46,some 23,some 42,some 51⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 46,some 23,some 42,some 52⟩,.drift 3 2 8 false 5 0)])
  (.leaf [(⟨none,some 46,some 23,some 43,some 44⟩,.drift 3 2 8 false 7 0),
    (⟨none,some 46,some 23,some 43,some 49⟩,.drift 3 2 9 false 5 1)])))))

theorem midSet01p6OK : test .mid midSet01p6=true := by decide +kernel

def midSet01p7 : Tree :=
  (.fork .m 45
  (.fork .k 47
  (.fork .l 47
  (.fork .l 44
  (.leaf [(⟨none,some 46,some 32,some 23,some 42⟩,.drift 3 2 9 false 23 5),
    (⟨none,some 46,some 32,some 23,some 43⟩,.early 3 2 39 6 2 0)])
  (.leaf [(⟨none,some 46,some 44,some 23,some 5⟩,.drift 3 2 9 false 12 1),
    (⟨none,some 46,some 44,some 23,some 6⟩,.drift 3 2 9 false 12 1),
    (⟨none,some 46,some 44,some 23,some 19⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 46,some 44,some 23,some 29⟩,.drift 3 2 9 false 8 1),
    (⟨none,some 46,some 44,some 23,some 30⟩,.drift 3 2 9 false 8 1),
    (⟨none,some 46,some 44,some 23,some 31⟩,.drift 3 2 9 false 8 1),
    (⟨none,some 46,some 44,some 23,some 41⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 46,some 44,some 23,some 42⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 46,some 44,some 23,some 43⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 46,some 44,some 23,some 45⟩,.drift 3 2 11 false 6 0),
    (⟨none,some 46,some 44,some 23,some 48⟩,.drift 3 2 9 false 11 1),
    (⟨none,some 46,some 44,some 23,some 49⟩,.drift 3 2 9 false 12 1),
    (⟨none,some 46,some 44,some 23,some 53⟩,.drift 3 2 9 false 14 1),
    (⟨none,some 46,some 44,some 23,some 67⟩,.drift 3 2 9 false 10 1)]))
  (.fork .l 50
  (.leaf [(⟨none,some 46,some 47,some 23,some 6⟩,.drift 3 2 9 false 11 1),
    (⟨none,some 46,some 47,some 23,some 19⟩,.drift 3 2 9 false 8 1),
    (⟨none,some 46,some 47,some 23,some 29⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 46,some 47,some 23,some 30⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 46,some 47,some 23,some 31⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 46,some 47,some 23,some 33⟩,.stop 3 2 18 2),
    (⟨none,some 46,some 47,some 23,some 37⟩,.stop 3 2 17 1),
    (⟨none,some 46,some 47,some 23,some 41⟩,.drift 3 2 9 false 6 1),
    (⟨none,some 46,some 47,some 23,some 42⟩,.drift 3 2 9 false 6 1),
    (⟨none,some 46,some 47,some 23,some 43⟩,.early 5 2 14 5 2 8),
    (⟨none,some 46,some 47,some 23,some 49⟩,.drift 3 2 9 false 11 1),
    (⟨none,some 46,some 47,some 23,some 67⟩,.drift 3 2 9 false 9 1)])
  (.fork .l 60
  (.leaf [(⟨none,some 46,some 50,some 23,some 5⟩,.drift 3 2 9 false 10 0),
    (⟨none,some 46,some 50,some 23,some 6⟩,.drift 3 2 9 false 10 0),
    (⟨none,some 46,some 50,some 23,some 19⟩,.drift 3 2 9 false 7 0),
    (⟨none,some 46,some 50,some 23,some 29⟩,.drift 3 2 9 false 6 0),
    (⟨none,some 46,some 50,some 23,some 30⟩,.drift 3 2 9 false 6 0),
    (⟨none,some 46,some 50,some 23,some 31⟩,.drift 3 2 9 false 6 0),
    (⟨none,some 46,some 50,some 23,some 41⟩,.drift 3 2 9 false 5 0),
    (⟨none,some 46,some 50,some 23,some 42⟩,.drift 3 2 9 false 5 0),
    (⟨none,some 46,some 50,some 23,some 43⟩,.drift 3 2 9 false 5 0),
    (⟨none,some 46,some 50,some 23,some 48⟩,.drift 3 2 9 false 7 0),
    (⟨none,some 46,some 50,some 23,some 49⟩,.drift 3 2 9 false 10 0),
    (⟨none,some 46,some 50,some 23,some 53⟩,.drift 3 2 9 false 12 0),
    (⟨none,some 46,some 50,some 23,some 67⟩,.drift 3 2 9 false 8 0)])
  (.leaf [(⟨none,some 46,some 60,some 23,some 5⟩,.stop 3 2 31 (-2)),
    (⟨none,some 46,some 60,some 23,some 6⟩,.stop 3 2 31 (-2)),
    (⟨none,some 46,some 60,some 23,some 7⟩,.stop 3 2 31 (-2)),
    (⟨none,some 46,some 60,some 23,some 11⟩,.early 2 4 0 3 3 36),
    (⟨none,some 46,some 60,some 23,some 13⟩,.stop 3 2 31 (-2)),
    (⟨none,some 46,some 60,some 23,some 15⟩,.stop 3 2 31 (-2)),
    (⟨none,some 46,some 60,some 23,some 19⟩,.stop 3 2 28 (-2)),
    (⟨none,some 46,some 60,some 23,some 29⟩,.stop 3 2 27 (-2)),
    (⟨none,some 46,some 60,some 23,some 30⟩,.stop 3 2 27 (-2)),
    (⟨none,some 46,some 60,some 23,some 31⟩,.stop 3 2 27 (-2)),
    (⟨none,some 46,some 60,some 23,some 32⟩,.stop 3 2 27 (-2)),
    (⟨none,some 46,some 60,some 23,some 33⟩,.stop 3 2 27 2),
    (⟨none,some 46,some 60,some 23,some 34⟩,.stop 3 2 27 2),
    (⟨none,some 46,some 60,some 23,some 36⟩,.stop 3 2 35 5),
    (⟨none,some 46,some 60,some 23,some 37⟩,.stop 3 2 26 1),
    (⟨none,some 46,some 60,some 23,some 38⟩,.stop 3 2 33 5),
    (⟨none,some 46,some 60,some 23,some 41⟩,.stop 3 2 26 (-2)),
    (⟨none,some 46,some 60,some 23,some 42⟩,.stop 3 2 33 (-3)),
    (⟨none,some 46,some 60,some 23,some 43⟩,.stop 5 2 22 (-6)),
    (⟨none,some 46,some 60,some 23,some 46⟩,.stop 3 2 25 (-2)),
    (⟨none,some 46,some 60,some 23,some 49⟩,.stop 5 2 26 (-2)),
    (⟨none,some 46,some 60,some 23,some 53⟩,.stop 3 2 33 (-2)),
    (⟨none,some 46,some 60,some 23,some 59⟩,.early 2 4 0 3 3 34),
    (⟨none,some 46,some 60,some 23,some 66⟩,.stop 3 2 29 (-2)),
    (⟨none,some 46,some 60,some 23,some 67⟩,.stop 3 2 29 (-2)),
    (⟨none,some 46,some 60,some 23,some 68⟩,.stop 3 2 28 6)]))))
  (.fork .m 22
  (.fork .m 8
  (.leaf [(⟨none,some 47,some 23,some 7,some 29⟩,.stop 3 2 42 3),
    (⟨none,some 47,some 23,some 7,some 33⟩,.stop 7 2 50 2),
    (⟨none,some 47,some 23,some 7,some 43⟩,.stop 3 3 38 (-8)),
    (⟨none,some 47,some 23,some 7,some 44⟩,.stop 3 3 44 3),
    (⟨none,some 47,some 23,some 7,some 49⟩,.drift 3 2 0 false 21 5),
    (⟨none,some 47,some 23,some 7,some 51⟩,.stop 3 3 36 (-8)),
    (⟨none,some 47,some 23,some 7,some 52⟩,.stop 3 3 42 3),
    (⟨none,some 47,some 23,some 7,some 67⟩,.early 1 4 0 3 2 36)])
  (.leaf [(⟨none,some 47,some 23,some 8,some 67⟩,.early 3 2 39 2 4 0)]))
  (.fork .l 23
  (.leaf [(⟨none,some 47,some 22,some 23,some 6⟩,.drift 5 2 0 false 31 6),
    (⟨none,some 47,some 22,some 23,some 19⟩,.drift 5 2 22 false 6 0),
    (⟨none,some 47,some 22,some 23,some 30⟩,.drift 5 2 19 false 6 0),
    (⟨none,some 47,some 22,some 23,some 31⟩,.drift 5 2 0 false 29 6),
    (⟨none,some 47,some 22,some 23,some 32⟩,.drift 5 2 17 false 6 0),
    (⟨none,some 47,some 22,some 23,some 41⟩,.drift 5 2 20 false 6 1),
    (⟨none,some 47,some 22,some 23,some 43⟩,.drift 5 2 41 false 6 0),
    (⟨none,some 47,some 22,some 23,some 45⟩,.drift 5 2 15 false 6 0),
    (⟨none,some 47,some 22,some 23,some 46⟩,.drift 5 2 15 false 6 0),
    (⟨none,some 47,some 22,some 23,some 49⟩,.drift 5 2 19 false 6 0),
    (⟨none,some 47,some 22,some 23,some 60⟩,.drift 5 2 21 false 6 0),
    (⟨none,some 47,some 22,some 23,some 67⟩,.drift 5 2 30 false 6 0)])
  (.leaf [(⟨none,some 47,some 23,some 22,some 29⟩,.drift 3 2 16 false 11 0),
    (⟨none,some 47,some 23,some 22,some 33⟩,.stop 7 2 36 2),
    (⟨none,some 47,some 23,some 22,some 43⟩,.early 3 2 19 2 4 0),
    (⟨none,some 47,some 23,some 22,some 44⟩,.stop 7 2 47 7),
    (⟨none,some 47,some 23,some 22,some 49⟩,.stop 3 2 22 (-4)),
    (⟨none,some 47,some 23,some 22,some 67⟩,.drift 3 2 19 false 7 0)]))))
  (.fork .m 51
  (.fork .m 46
  (.leaf [(⟨none,some 46,some 23,some 45,some 44⟩,.drift 3 2 9 false 12 1),
    (⟨none,some 46,some 23,some 45,some 49⟩,.drift 3 2 9 false 10 1),
    (⟨none,some 46,some 23,some 45,some 50⟩,.drift 3 2 9 false 10 1),
    (⟨none,some 46,some 23,some 45,some 52⟩,.drift 3 2 9 false 12 1)])
  (.fork .m 48
  (.leaf [(⟨none,some 46,some 23,some 46,some 44⟩,.drift 3 2 9 false 6 1)])
  (.leaf [(⟨none,some 46,some 23,some 48,some 44⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 46,some 23,some 48,some 49⟩,.stop 3 2 20 6),
    (⟨none,some 46,some 23,some 48,some 50⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 46,some 23,some 48,some 51⟩,.drift 3 2 9 false 7 2)])))
  (.fork .m 52
  (.leaf [(⟨none,some 46,some 23,some 51,some 44⟩,.drift 3 2 9 false 8 1),
    (⟨none,some 46,some 23,some 51,some 49⟩,.early 3 2 17 3 2 9),
    (⟨none,some 46,some 23,some 51,some 50⟩,.drift 3 2 9 false 6 1),
    (⟨none,some 46,some 23,some 51,some 51⟩,.early 3 2 15 3 2 9),
    (⟨none,some 46,some 23,some 51,some 52⟩,.drift 3 2 9 false 10 2)])
  (.fork .m 58
  (.leaf [(⟨none,some 46,some 23,some 52,some 44⟩,.drift 3 2 7 false 8 0),
    (⟨none,some 46,some 23,some 52,some 49⟩,.drift 3 2 9 false 11 2)])
  (.leaf [(⟨none,some 46,some 23,some 58,some 44⟩,.early 7 2 43 7 3 0),
    (⟨none,some 46,some 23,some 58,some 50⟩,.stop 3 2 21 5)])))))

theorem midSet01p7OK : test .mid midSet01p7=true := by decide +kernel

def midSet01 : Tree := (.both (.both (.both midSet01p0 midSet01p1) (.both midSet01p2 midSet01p3)) (.both (.both midSet01p4 midSet01p5) (.both midSet01p6 midSet01p7)))

theorem midSet01OK : test .mid midSet01=true :=
  (combine (combine (combine midSet01p0OK midSet01p1OK) (combine midSet01p2OK midSet01p3OK)) (combine (combine midSet01p4OK midSet01p5OK) (combine midSet01p6OK midSet01p7OK)))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.midSet01p0OK
#print axioms Goldbach18.Tree65.midSet01p1OK
#print axioms Goldbach18.Tree65.midSet01p2OK
#print axioms Goldbach18.Tree65.midSet01p3OK
#print axioms Goldbach18.Tree65.midSet01p4OK
#print axioms Goldbach18.Tree65.midSet01p5OK
#print axioms Goldbach18.Tree65.midSet01p6OK
#print axioms Goldbach18.Tree65.midSet01p7OK
#print axioms Goldbach18.Tree65.midSet01OK
