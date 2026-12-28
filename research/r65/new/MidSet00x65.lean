import Tree65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 RMask64

def midSet00p0 : Tree :=
  (.both (.leaf [(⟨none,none,none,some 23,some 0⟩,.stop 5 2 11 (-3)),
    (⟨none,none,none,some 23,some 1⟩,.stop 5 2 19 (-3)),
    (⟨none,none,none,some 23,some 3⟩,.stop 5 2 12 (-4)),
    (⟨none,none,none,some 23,some 4⟩,.stop 5 2 12 (-4)),
    (⟨none,none,none,some 23,some 8⟩,.stop 5 2 18 (-4)),
    (⟨none,none,none,some 23,some 9⟩,.stop 5 2 34 2),
    (⟨none,none,none,some 23,some 14⟩,.stop 5 2 38 4),
    (⟨none,none,none,some 23,some 16⟩,.stop 5 2 18 (-4)),
    (⟨none,none,none,some 23,some 20⟩,.early 5 2 25 6 2 0),
    (⟨none,none,none,some 23,some 21⟩,.stop 5 2 17 (-3)),
    (⟨none,none,none,some 23,some 22⟩,.stop 5 2 24 (-4)),
    (⟨none,none,none,some 23,some 24⟩,.drift 5 2 0 false 25 6),
    (⟨none,none,none,some 23,some 39⟩,.stop 5 2 22 (-6)),
    (⟨none,none,none,some 23,some 50⟩,.drift 5 2 15 false 3 1),
    (⟨none,none,none,some 23,some 52⟩,.early 5 2 25 4 4 0),
    (⟨none,none,none,some 23,some 54⟩,.stop 5 2 16 (-6)),
    (⟨none,none,none,some 23,some 55⟩,.stop 5 2 14 (-6)),
    (⟨none,none,none,some 23,some 56⟩,.stop 5 2 14 (-6)),
    (⟨none,none,none,some 23,some 57⟩,.stop 5 2 13 (-3)),
    (⟨none,none,none,some 23,some 58⟩,.stop 5 2 20 (-4)),
    (⟨none,none,none,some 23,some 61⟩,.stop 5 2 34 2),
    (⟨none,none,none,some 23,some 63⟩,.stop 5 2 14 (-6)),
    (⟨none,none,none,some 23,some 64⟩,.stop 5 2 14 (-6)),
    (⟨none,none,none,some 23,some 69⟩,.stop 5 2 16 (-4)),
    (⟨none,none,none,some 23,some 71⟩,.stop 5 4 33 (-13)),
    (⟨none,none,none,some 23,some 72⟩,.stop 5 4 33 (-13))]) (.both (.leaf [(⟨none,none,some 23,none,some 0⟩,.stop 7 2 15 (-3)),
    (⟨none,none,some 23,none,some 1⟩,.stop 7 2 23 (-3)),
    (⟨none,none,some 23,none,some 3⟩,.stop 7 2 16 (-4)),
    (⟨none,none,some 23,none,some 4⟩,.stop 7 2 16 (-4)),
    (⟨none,none,some 23,none,some 8⟩,.stop 7 2 22 (-4)),
    (⟨none,none,some 23,none,some 9⟩,.stop 7 2 38 2),
    (⟨none,none,some 23,none,some 11⟩,.stop 7 2 35 (-7)),
    (⟨none,none,some 23,none,some 14⟩,.stop 7 2 42 6),
    (⟨none,none,some 23,none,some 16⟩,.stop 7 2 22 (-4)),
    (⟨none,none,some 23,none,some 20⟩,.early 7 2 33 8 2 0),
    (⟨none,none,some 23,none,some 21⟩,.stop 7 2 21 (-3)),
    (⟨none,none,some 23,none,some 22⟩,.stop 7 2 28 (-4)),
    (⟨none,none,some 23,none,some 24⟩,.drift 7 2 0 false 33 8),
    (⟨none,none,some 23,none,some 32⟩,.drift 7 2 20 false 5 0),
    (⟨none,none,some 23,none,some 46⟩,.drift 7 2 19 false 3 1),
    (⟨none,none,some 23,none,some 48⟩,.early 7 2 37 6 4 0),
    (⟨none,none,some 23,none,some 53⟩,.stop 7 2 35 (-7)),
    (⟨none,none,some 23,none,some 57⟩,.stop 7 2 17 (-3)),
    (⟨none,none,some 23,none,some 58⟩,.stop 7 2 24 (-4)),
    (⟨none,none,some 23,none,some 59⟩,.stop 7 2 33 (-7)),
    (⟨none,none,some 23,none,some 60⟩,.stop 7 2 33 (-7)),
    (⟨none,none,some 23,none,some 61⟩,.stop 7 2 38 2),
    (⟨none,none,some 23,none,some 69⟩,.stop 7 2 20 (-4))]) (.fork .l 8
  (.fork .l 7
  (.leaf [(⟨none,none,some 5,some 23,some 47⟩,.stop 5 2 19 (-3))])
  (.fork .m 23
  (.leaf [(⟨none,none,some 7,some 22,some 0⟩,.stop 7 2 23 (-3)),
    (⟨none,none,some 7,some 22,some 1⟩,.stop 7 2 31 (-3)),
    (⟨none,none,some 7,some 22,some 3⟩,.stop 7 2 24 (-4)),
    (⟨none,none,some 7,some 22,some 4⟩,.stop 7 2 24 (-4)),
    (⟨none,none,some 7,some 22,some 8⟩,.stop 7 2 30 (-4)),
    (⟨none,none,some 7,some 22,some 9⟩,.stop 7 2 46 2),
    (⟨none,none,some 7,some 22,some 11⟩,.stop 7 2 43 (-7)),
    (⟨none,none,some 7,some 22,some 14⟩,.stop 7 2 50 6),
    (⟨none,none,some 7,some 22,some 16⟩,.stop 7 2 30 (-4)),
    (⟨none,none,some 7,some 22,some 20⟩,.early 7 2 41 8 2 0),
    (⟨none,none,some 7,some 22,some 21⟩,.stop 7 2 29 (-3)),
    (⟨none,none,some 7,some 22,some 22⟩,.stop 7 2 36 (-4)),
    (⟨none,none,some 7,some 22,some 24⟩,.early 7 2 41 7 3 0),
    (⟨none,none,some 7,some 22,some 45⟩,.stop 7 2 54 2),
    (⟨none,none,some 7,some 22,some 47⟩,.stop 7 2 51 (-7)),
    (⟨none,none,some 7,some 22,some 51⟩,.early 7 2 43 7 3 0),
    (⟨none,none,some 7,some 22,some 52⟩,.stop 7 2 53 7),
    (⟨none,none,some 7,some 22,some 53⟩,.stop 7 2 43 (-7)),
    (⟨none,none,some 7,some 22,some 57⟩,.stop 7 2 25 (-3)),
    (⟨none,none,some 7,some 22,some 58⟩,.stop 7 2 32 (-4)),
    (⟨none,none,some 7,some 22,some 59⟩,.stop 7 2 41 (-7)),
    (⟨none,none,some 7,some 22,some 60⟩,.stop 7 2 41 (-7)),
    (⟨none,none,some 7,some 22,some 61⟩,.stop 7 2 46 2),
    (⟨none,none,some 7,some 22,some 69⟩,.stop 7 2 28 (-4))])
  (.leaf [(⟨none,none,some 7,some 23,some 45⟩,.stop 5 2 42 2),
    (⟨none,none,some 7,some 23,some 70⟩,.stop 7 2 36 (-6)),
    (⟨none,none,some 7,some 23,some 67⟩,.early 7 2 26 7 2 4),
    (⟨none,none,some 7,some 23,some 10⟩,.stop 7 2 48 4),
    (⟨none,none,some 7,some 23,some 12⟩,.stop 7 2 50 4),
    (⟨none,none,some 7,some 23,some 26⟩,.stop 7 2 38 (-6)),
    (⟨none,none,some 7,some 23,some 35⟩,.stop 7 2 50 4),
    (⟨none,none,some 7,some 23,some 62⟩,.stop 7 2 48 4)])))
  (.fork .l 22
  (.fork .l 19
  (.leaf [(⟨none,none,some 8,some 23,some 33⟩,.stop 7 2 38 2)])
  (.leaf [(⟨none,none,some 19,some 23,some 32⟩,.stop 5 2 22 4),
    (⟨none,none,some 19,some 23,some 45⟩,.stop 5 2 20 4),
    (⟨none,none,some 19,some 23,some 46⟩,.stop 5 2 20 4),
    (⟨none,none,some 19,some 23,some 47⟩,.stop 5 2 17 (-5))]))
  (.fork .m 45
  (.leaf [(⟨none,none,some 22,some 23,some 47⟩,.drift 5 2 0 false 27 6)])
  (.leaf [(⟨none,none,some 22,some 45,some 34⟩,.stop 7 2 38 2),
    (⟨none,none,some 22,some 45,some 38⟩,.stop 7 2 44 5),
    (⟨none,none,some 22,some 45,some 68⟩,.stop 7 2 39 6)]))))))

theorem midSet00p0OK : test .mid midSet00p0=true := by decide +kernel

def midSet00p1 : Tree :=
  (.fork .m 41
  (.fork .m 23
  (.fork .m 19
  (.fork .m 8
  (.leaf [(⟨none,none,some 23,some 5,some 51⟩,.stop 7 2 23 (-3))])
  (.leaf [(⟨none,none,some 23,some 8,some 51⟩,.stop 7 2 48 6)]))
  (.fork .m 22
  (.leaf [(⟨none,none,some 23,some 19,some 49⟩,.stop 7 2 24 4),
    (⟨none,none,some 23,some 19,some 50⟩,.stop 7 2 24 4),
    (⟨none,none,some 23,some 19,some 51⟩,.stop 7 2 21 (-5)),
    (⟨none,none,some 23,some 19,some 67⟩,.stop 7 2 38 8)])
  (.leaf [(⟨none,none,some 23,some 22,some 52⟩,.stop 7 2 45 7),
    (⟨none,none,some 23,some 22,some 51⟩,.drift 7 2 0 false 35 8)])))
  (.fork .l 24
  (.fork .m 32
  (.leaf [(⟨none,none,some 23,some 30,some 52⟩,.early 7 2 33 8 2 0)])
  (.leaf [(⟨none,none,some 23,some 32,some 52⟩,.early 7 2 31 8 2 0)]))
  (.fork .l 30
  (.leaf [(⟨none,none,some 24,some 23,some 47⟩,.stop 5 2 18 (-6)),
    (⟨none,none,some 24,some 23,some 48⟩,.stop 5 2 18 (-6))])
  (.leaf [(⟨none,none,some 30,some 23,some 33⟩,.stop 7 2 36 2),
    (⟨none,none,some 30,some 23,some 36⟩,.stop 7 2 44 8),
    (⟨none,none,some 30,some 23,some 38⟩,.stop 7 2 42 8),
    (⟨none,none,some 30,some 23,some 48⟩,.early 5 2 25 6 2 0),
    (⟨none,none,some 30,some 23,some 70⟩,.drift 7 2 31 false 1 0),
    (⟨none,none,some 30,some 23,some 2⟩,.stop 7 2 32 (-1)),
    (⟨none,none,some 30,some 23,some 34⟩,.stop 7 2 36 2),
    (⟨none,none,some 30,some 23,some 59⟩,.early 7 2 49 5 3 0),
    (⟨none,none,some 30,some 23,some 11⟩,.early 7 2 51 5 3 0),
    (⟨none,none,some 30,some 23,some 35⟩,.stop 7 2 36 8),
    (⟨none,none,some 30,some 23,some 37⟩,.stop 7 2 35 1),
    (⟨none,none,some 30,some 23,some 62⟩,.stop 7 2 34 8),
    (⟨none,none,some 30,some 23,some 68⟩,.stop 7 2 37 9)]))))
  (.fork .m 46
  (.fork .m 43
  (.leaf [(⟨none,none,some 23,some 41,some 52⟩,.drift 7 2 20 false 5 0)])
  (.fork .m 45
  (.leaf [(⟨none,none,some 23,some 43,some 50⟩,.drift 5 2 17 false 5 1),
    (⟨none,none,some 23,some 43,some 39⟩,.stop 5 2 24 (-6)),
    (⟨none,none,some 23,some 43,some 55⟩,.stop 5 2 16 (-6)),
    (⟨none,none,some 23,some 43,some 56⟩,.stop 5 2 16 (-6)),
    (⟨none,none,some 23,some 43,some 63⟩,.stop 5 2 16 (-6)),
    (⟨none,none,some 23,some 43,some 64⟩,.stop 5 2 16 (-6)),
    (⟨none,none,some 23,some 43,some 54⟩,.stop 5 2 18 (-6)),
    (⟨none,none,some 23,some 43,some 71⟩,.stop 5 4 37 (-13))])
  (.leaf [(⟨none,none,some 23,some 45,some 33⟩,.stop 5 2 20 2),
    (⟨none,none,some 23,some 45,some 36⟩,.stop 5 2 28 3),
    (⟨none,none,some 23,some 45,some 38⟩,.stop 5 2 26 3),
    (⟨none,none,some 23,some 45,some 70⟩,.drift 5 2 15 false 1 0),
    (⟨none,none,some 23,some 45,some 2⟩,.stop 5 2 16 (-1)),
    (⟨none,none,some 23,some 45,some 34⟩,.stop 5 2 20 2),
    (⟨none,none,some 23,some 45,some 55⟩,.stop 5 2 25 3),
    (⟨none,none,some 23,some 45,some 35⟩,.stop 5 2 20 3),
    (⟨none,none,some 23,some 45,some 37⟩,.stop 5 2 19 1),
    (⟨none,none,some 23,some 45,some 56⟩,.stop 5 2 25 (-4)),
    (⟨none,none,some 23,some 45,some 62⟩,.stop 5 2 18 3),
    (⟨none,none,some 23,some 45,some 63⟩,.stop 5 2 25 3),
    (⟨none,none,some 23,some 45,some 64⟩,.stop 5 2 25 (-4)),
    (⟨none,none,some 23,some 45,some 68⟩,.stop 5 2 21 4),
    (⟨none,none,some 23,some 45,some 54⟩,.stop 5 2 18 3),
    (⟨none,none,some 23,some 45,some 71⟩,.stop 5 2 29 3)])))
  (.fork .l 23
  (.fork .m 52
  (.leaf [(⟨none,none,some 22,some 46,some 34⟩,.stop 7 2 38 2),
    (⟨none,none,some 22,some 46,some 55⟩,.early 7 2 35 6 2 0),
    (⟨none,none,some 22,some 46,some 59⟩,.early 7 2 51 5 3 0),
    (⟨none,none,some 22,some 46,some 60⟩,.drift 7 2 16 false 33 6),
    (⟨none,none,some 22,some 46,some 68⟩,.stop 7 2 39 9)])
  (.leaf [(⟨none,none,some 22,some 52,some 34⟩,.stop 7 2 40 2),
    (⟨none,none,some 22,some 52,some 55⟩,.early 7 2 37 6 2 0),
    (⟨none,none,some 22,some 52,some 59⟩,.early 7 2 53 5 3 0),
    (⟨none,none,some 22,some 52,some 60⟩,.drift 7 2 16 false 35 6),
    (⟨none,none,some 22,some 52,some 68⟩,.stop 7 2 41 9)]))
  (.fork .m 48
  (.leaf [(⟨none,none,some 23,some 46,some 50⟩,.drift 5 2 13 false 4 1),
    (⟨none,none,some 23,some 46,some 52⟩,.drift 5 2 13 false 6 1),
    (⟨none,none,some 23,some 46,some 33⟩,.stop 5 2 20 2),
    (⟨none,none,some 23,some 46,some 36⟩,.stop 5 2 28 6),
    (⟨none,none,some 23,some 46,some 38⟩,.stop 5 2 26 6),
    (⟨none,none,some 23,some 46,some 49⟩,.drift 5 2 13 false 4 1),
    (⟨none,none,some 23,some 46,some 51⟩,.early 5 2 17 5 2 13),
    (⟨none,none,some 23,some 46,some 70⟩,.drift 5 2 15 false 1 0),
    (⟨none,none,some 23,some 46,some 2⟩,.stop 5 2 16 (-1)),
    (⟨none,none,some 23,some 46,some 34⟩,.stop 5 2 20 2),
    (⟨none,none,some 23,some 46,some 39⟩,.early 5 2 18 5 2 0),
    (⟨none,none,some 23,some 46,some 55⟩,.early 5 2 17 4 2 0),
    (⟨none,none,some 23,some 46,some 35⟩,.stop 5 2 20 6),
    (⟨none,none,some 23,some 46,some 37⟩,.stop 5 2 19 1),
    (⟨none,none,some 23,some 46,some 62⟩,.stop 5 2 18 6),
    (⟨none,none,some 23,some 46,some 63⟩,.early 5 2 17 4 2 0),
    (⟨none,none,some 23,some 46,some 68⟩,.stop 5 2 21 7),
    (⟨none,none,some 23,some 46,some 54⟩,.stop 5 2 18 6),
    (⟨none,none,some 23,some 46,some 71⟩,.early 5 2 21 4 2 0)])
  (.fork .m 52
  (.leaf [(⟨none,none,some 23,some 48,some 52⟩,.drift 7 2 20 false 7 0)])
  (.leaf [(⟨none,none,some 23,some 52,some 50⟩,.drift 5 2 13 false 6 0),
    (⟨none,none,some 23,some 52,some 52⟩,.drift 5 2 13 false 10 0),
    (⟨none,none,some 23,some 52,some 33⟩,.stop 5 2 22 2),
    (⟨none,none,some 23,some 52,some 36⟩,.stop 5 2 30 6),
    (⟨none,none,some 23,some 52,some 38⟩,.stop 5 2 28 6),
    (⟨none,none,some 23,some 52,some 51⟩,.early 7 2 17 7 2 11),
    (⟨none,none,some 23,some 52,some 70⟩,.drift 5 2 17 false 1 0),
    (⟨none,none,some 23,some 52,some 2⟩,.stop 5 2 18 (-1)),
    (⟨none,none,some 23,some 52,some 34⟩,.stop 5 2 22 2),
    (⟨none,none,some 23,some 52,some 39⟩,.early 5 2 20 5 2 0),
    (⟨none,none,some 23,some 52,some 55⟩,.early 5 2 19 4 2 0),
    (⟨none,none,some 23,some 52,some 35⟩,.stop 5 2 22 6),
    (⟨none,none,some 23,some 52,some 37⟩,.stop 5 2 21 1),
    (⟨none,none,some 23,some 52,some 62⟩,.stop 5 2 20 6),
    (⟨none,none,some 23,some 52,some 63⟩,.early 5 2 19 4 2 0),
    (⟨none,none,some 23,some 52,some 68⟩,.stop 5 2 23 7),
    (⟨none,none,some 23,some 52,some 54⟩,.stop 5 2 20 6),
    (⟨none,none,some 23,some 52,some 71⟩,.early 5 2 23 4 2 0)]))))))

theorem midSet00p1OK : test .mid midSet00p1=true := by decide +kernel

def midSet00p2 : Tree :=
  (.fork .l 50
  (.fork .l 44
  (.fork .l 33
  (.leaf [(⟨none,none,some 32,some 23,some 47⟩,.early 7 2 49 8 2 0),
    (⟨none,none,some 32,some 23,some 33⟩,.stop 7 2 34 2),
    (⟨none,none,some 32,some 23,some 36⟩,.stop 7 2 42 8),
    (⟨none,none,some 32,some 23,some 38⟩,.stop 7 2 40 8),
    (⟨none,none,some 32,some 23,some 48⟩,.early 5 2 23 6 2 0),
    (⟨none,none,some 32,some 23,some 70⟩,.drift 7 2 29 false 1 0),
    (⟨none,none,some 32,some 23,some 2⟩,.stop 7 2 30 (-1)),
    (⟨none,none,some 32,some 23,some 34⟩,.stop 7 2 34 2),
    (⟨none,none,some 32,some 23,some 59⟩,.early 7 2 47 5 3 0),
    (⟨none,none,some 32,some 23,some 11⟩,.early 7 2 49 5 3 0),
    (⟨none,none,some 32,some 23,some 35⟩,.stop 7 2 34 8),
    (⟨none,none,some 32,some 23,some 37⟩,.stop 7 2 33 1),
    (⟨none,none,some 32,some 23,some 62⟩,.stop 7 2 32 8),
    (⟨none,none,some 32,some 23,some 68⟩,.stop 7 2 35 9)])
  (.leaf [(⟨none,none,some 33,some 23,some 30⟩,.stop 5 2 24 1),
    (⟨none,none,some 33,some 23,some 32⟩,.stop 5 2 22 1),
    (⟨none,none,some 33,some 23,some 45⟩,.stop 5 2 20 1),
    (⟨none,none,some 33,some 23,some 46⟩,.stop 5 2 20 1),
    (⟨none,none,some 33,some 23,some 48⟩,.stop 5 2 24 1),
    (⟨none,none,some 33,some 23,some 60⟩,.stop 5 2 26 1)]))
  (.fork .l 47
  (.leaf [(⟨none,none,some 44,some 23,some 46⟩,.drift 5 2 15 false 6 1),
    (⟨none,none,some 44,some 23,some 47⟩,.early 5 2 13 5 2 7),
    (⟨none,none,some 44,some 23,some 32⟩,.drift 5 2 16 false 8 0),
    (⟨none,none,some 44,some 23,some 33⟩,.stop 7 2 26 2),
    (⟨none,none,some 44,some 23,some 36⟩,.stop 7 2 34 8),
    (⟨none,none,some 44,some 23,some 38⟩,.stop 7 2 32 8),
    (⟨none,none,some 44,some 23,some 70⟩,.drift 7 2 21 false 1 0),
    (⟨none,none,some 44,some 23,some 2⟩,.stop 7 2 22 (-1)),
    (⟨none,none,some 44,some 23,some 34⟩,.stop 7 2 26 2),
    (⟨none,none,some 44,some 23,some 59⟩,.early 7 2 39 5 3 0),
    (⟨none,none,some 44,some 23,some 11⟩,.early 7 2 41 5 3 0),
    (⟨none,none,some 44,some 23,some 35⟩,.stop 7 2 26 8),
    (⟨none,none,some 44,some 23,some 37⟩,.stop 7 2 25 1),
    (⟨none,none,some 44,some 23,some 62⟩,.stop 7 2 24 8),
    (⟨none,none,some 44,some 23,some 68⟩,.stop 7 2 27 9)])
  (.fork .l 49
  (.leaf [(⟨none,none,some 47,some 23,some 45⟩,.early 5 2 36 7 2 56),
    (⟨none,none,some 47,some 23,some 46⟩,.drift 5 2 15 false 5 1),
    (⟨none,none,some 47,some 23,some 47⟩,.drift 5 2 33 true 1 0),
    (⟨none,none,some 47,some 23,some 32⟩,.drift 5 2 16 false 7 0),
    (⟨none,none,some 47,some 23,some 48⟩,.drift 5 2 33 true 1 0),
    (⟨none,none,some 47,some 23,some 53⟩,.stop 7 2 37 (-7)),
    (⟨none,none,some 47,some 23,some 59⟩,.stop 7 2 35 (-7)),
    (⟨none,none,some 47,some 23,some 11⟩,.stop 7 2 37 (-7)),
    (⟨none,none,some 47,some 23,some 60⟩,.stop 7 2 35 (-7))])
  (.leaf [(⟨none,none,some 49,some 23,some 33⟩,.stop 7 2 24 2),
    (⟨none,none,some 49,some 23,some 36⟩,.stop 7 2 32 3),
    (⟨none,none,some 49,some 23,some 38⟩,.stop 7 2 30 3),
    (⟨none,none,some 49,some 23,some 70⟩,.drift 7 2 19 false 1 0),
    (⟨none,none,some 49,some 23,some 2⟩,.stop 7 2 20 (-1)),
    (⟨none,none,some 49,some 23,some 34⟩,.stop 7 2 24 2),
    (⟨none,none,some 49,some 23,some 59⟩,.stop 7 2 28 6),
    (⟨none,none,some 49,some 23,some 11⟩,.stop 7 2 30 6),
    (⟨none,none,some 49,some 23,some 35⟩,.stop 7 2 24 3),
    (⟨none,none,some 49,some 23,some 37⟩,.stop 7 2 23 1),
    (⟨none,none,some 49,some 23,some 60⟩,.stop 7 2 28 (-3)),
    (⟨none,none,some 49,some 23,some 62⟩,.stop 7 2 22 3),
    (⟨none,none,some 49,some 23,some 68⟩,.stop 7 2 25 4)]))))
  (.fork .l 58
  (.fork .l 53
  (.leaf [(⟨none,none,some 50,some 23,some 45⟩,.drift 5 2 15 false 4 0),
    (⟨none,none,some 50,some 23,some 46⟩,.drift 5 2 15 false 4 0),
    (⟨none,none,some 50,some 23,some 47⟩,.early 5 2 13 5 2 9),
    (⟨none,none,some 50,some 23,some 32⟩,.drift 5 2 16 false 6 0),
    (⟨none,none,some 50,some 23,some 33⟩,.stop 7 2 24 2),
    (⟨none,none,some 50,some 23,some 36⟩,.stop 7 2 32 8),
    (⟨none,none,some 50,some 23,some 38⟩,.stop 7 2 30 8),
    (⟨none,none,some 50,some 23,some 70⟩,.drift 7 2 19 false 1 0),
    (⟨none,none,some 50,some 23,some 2⟩,.stop 7 2 20 (-1)),
    (⟨none,none,some 50,some 23,some 34⟩,.stop 7 2 24 2),
    (⟨none,none,some 50,some 23,some 59⟩,.early 7 2 37 5 3 0),
    (⟨none,none,some 50,some 23,some 11⟩,.early 7 2 39 5 3 0),
    (⟨none,none,some 50,some 23,some 35⟩,.stop 7 2 24 8),
    (⟨none,none,some 50,some 23,some 37⟩,.stop 7 2 23 1),
    (⟨none,none,some 50,some 23,some 62⟩,.stop 7 2 22 8),
    (⟨none,none,some 50,some 23,some 68⟩,.stop 7 2 25 9)])
  (.leaf [(⟨none,none,some 53,some 23,some 48⟩,.stop 5 2 16 (-6))]))
  (.fork .l 59
  (.leaf [(⟨none,none,some 58,some 23,some 47⟩,.stop 5 2 21 (-5)),
    (⟨none,none,some 58,some 23,some 33⟩,.stop 7 2 40 2),
    (⟨none,none,some 58,some 23,some 60⟩,.early 5 2 35 3 5 0)])
  (.fork .l 60
  (.leaf [(⟨none,none,some 59,some 23,some 47⟩,.stop 5 2 14 (-6)),
    (⟨none,none,some 59,some 23,some 48⟩,.stop 5 2 14 (-6))])
  (.leaf [(⟨none,none,some 60,some 23,some 47⟩,.stop 5 2 14 (-6)),
    (⟨none,none,some 60,some 23,some 48⟩,.stop 5 2 14 (-6))])))))

theorem midSet00p2OK : test .mid midSet00p2=true := by decide +kernel

def midSet00p3 : Tree :=
  (.both (.fork .k 72
  (.leaf [(⟨none,some 71,none,none,some 0⟩,.stop 3 2 6 (-4)),
    (⟨none,some 71,none,none,some 1⟩,.stop 3 2 7 (-3)),
    (⟨none,some 71,none,none,some 2⟩,.stop 3 2 7 (-3)),
    (⟨none,some 71,none,none,some 3⟩,.stop 3 2 13 (-9)),
    (⟨none,some 71,none,none,some 4⟩,.stop 3 2 13 (-9)),
    (⟨none,some 71,none,none,some 5⟩,.stop 3 2 13 (-3)),
    (⟨none,some 71,none,none,some 6⟩,.stop 3 2 13 (-3)),
    (⟨none,some 71,none,none,some 7⟩,.stop 3 2 33 (-7)),
    (⟨none,some 71,none,none,some 8⟩,.early 1 4 0 3 2 30),
    (⟨none,some 71,none,none,some 9⟩,.stop 3 2 30 2),
    (⟨none,some 71,none,none,some 10⟩,.early 1 4 0 3 2 22),
    (⟨none,some 71,none,none,some 11⟩,.stop 3 2 27 (-7)),
    (⟨none,some 71,none,none,some 12⟩,.early 1 4 0 3 2 24),
    (⟨none,some 71,none,none,some 13⟩,.stop 3 2 13 (-3)),
    (⟨none,some 71,none,none,some 14⟩,.stop 3 2 13 (-3)),
    (⟨none,some 71,none,none,some 15⟩,.stop 3 2 23 (-7)),
    (⟨none,some 71,none,none,some 16⟩,.stop 3 2 38 5),
    (⟨none,some 71,none,none,some 19⟩,.stop 3 2 11 (-5)),
    (⟨none,some 71,none,none,some 20⟩,.early 4 2 6 3 3 8),
    (⟨none,some 71,none,none,some 21⟩,.drift 3 2 0 false 17 4),
    (⟨none,some 71,none,none,some 24⟩,.stop 3 4 49 (-11)),
    (⟨none,some 71,none,none,some 26⟩,.early 3 4 7 2 5 3),
    (⟨none,some 71,none,none,some 28⟩,.early 1 5 0 3 3 32),
    (⟨none,some 71,none,none,some 30⟩,.early 2 4 0 3 3 16),
    (⟨none,some 71,none,none,some 31⟩,.drift 3 2 20 true 3 1),
    (⟨none,some 71,none,none,some 32⟩,.early 1 9 0 3 7 64),
    (⟨none,some 71,none,none,some 33⟩,.drift 3 2 0 false 13 4),
    (⟨none,some 71,none,none,some 34⟩,.drift 3 2 0 false 13 4),
    (⟨none,some 71,none,none,some 35⟩,.early 1 5 0 3 3 44),
    (⟨none,some 71,none,none,some 37⟩,.early 2 4 0 3 3 24),
    (⟨none,some 71,none,none,some 39⟩,.stop 3 2 20 (-10)),
    (⟨none,some 71,none,none,some 41⟩,.early 3 2 7 3 2 5),
    (⟨none,some 71,none,none,some 42⟩,.stop 3 2 24 (-10)),
    (⟨none,some 71,none,none,some 48⟩,.early 1 5 0 3 3 40),
    (⟨none,some 71,none,none,some 51⟩,.stop 3 4 52 (-12)),
    (⟨none,some 71,none,none,some 53⟩,.stop 3 2 25 (-7)),
    (⟨none,some 71,none,none,some 54⟩,.stop 3 2 17 (-9)),
    (⟨none,some 71,none,none,some 55⟩,.stop 3 3 48 (-10)),
    (⟨none,some 71,none,none,some 57⟩,.drift 3 2 0 false 19 4),
    (⟨none,some 71,none,none,some 58⟩,.stop 3 3 35 (-9)),
    (⟨none,some 71,none,none,some 59⟩,.stop 3 4 41 (-11)),
    (⟨none,some 71,none,none,some 60⟩,.early 1 6 0 3 4 34),
    (⟨none,some 71,none,none,some 61⟩,.stop 3 2 25 (-7)),
    (⟨none,some 71,none,none,some 62⟩,.stop 3 2 17 (-9)),
    (⟨none,some 71,none,none,some 63⟩,.stop 3 2 27 (-7)),
    (⟨none,some 71,none,none,some 64⟩,.early 1 4 0 3 2 24),
    (⟨none,some 71,none,none,some 66⟩,.early 3 2 13 2 4 0),
    (⟨none,some 71,none,none,some 67⟩,.stop 3 3 31 (-9)),
    (⟨none,some 71,none,none,some 68⟩,.early 3 3 76 5 2 0),
    (⟨none,some 71,none,none,some 69⟩,.stop 3 2 12 (-4)),
    (⟨none,some 71,none,none,some 71⟩,.drift 3 3 17 true 1 0),
    (⟨none,some 71,none,none,some 72⟩,.early 1 4 0 3 2 26)])
  (.leaf [(⟨none,some 72,none,none,some 0⟩,.stop 3 2 6 (-4)),
    (⟨none,some 72,none,none,some 1⟩,.stop 3 2 14 (-4)),
    (⟨none,some 72,none,none,some 3⟩,.stop 3 2 13 (-9)),
    (⟨none,some 72,none,none,some 4⟩,.stop 3 2 13 (-9)),
    (⟨none,some 72,none,none,some 7⟩,.early 2 8 0 3 7 46),
    (⟨none,some 72,none,none,some 9⟩,.early 2 4 0 3 3 24),
    (⟨none,some 72,none,none,some 11⟩,.early 2 4 0 3 3 26),
    (⟨none,some 72,none,none,some 14⟩,.early 3 3 78 5 2 0),
    (⟨none,some 72,none,none,some 15⟩,.stop 3 2 23 (-7)),
    (⟨none,some 72,none,none,some 16⟩,.early 3 3 76 5 2 0),
    (⟨none,some 72,none,none,some 17⟩,.drift 3 2 0 false 13 4),
    (⟨none,some 72,none,none,some 18⟩,.drift 3 2 0 false 13 4),
    (⟨none,some 72,none,none,some 19⟩,.early 4 2 9 3 3 11),
    (⟨none,some 72,none,none,some 20⟩,.early 3 3 15 5 2 0),
    (⟨none,some 72,none,none,some 21⟩,.stop 3 2 12 (-4)),
    (⟨none,some 72,none,none,some 23⟩,.drift 3 2 0 false 17 5),
    (⟨none,some 72,none,none,some 25⟩,.early 3 2 7 3 2 3),
    (⟨none,some 72,none,none,some 29⟩,.early 3 2 15 4 2 0),
    (⟨none,some 72,none,none,some 37⟩,.early 3 2 13 4 2 0),
    (⟨none,some 72,none,none,some 49⟩,.early 4 2 11 3 2 16),
    (⟨none,some 72,none,none,some 54⟩,.early 3 3 71 7 2 0),
    (⟨none,some 72,none,none,some 56⟩,.early 3 3 69 7 2 0),
    (⟨none,some 72,none,none,some 57⟩,.stop 3 2 8 (-4)),
    (⟨none,some 72,none,none,some 61⟩,.early 2 4 0 3 3 24),
    (⟨none,some 72,none,none,some 63⟩,.early 2 4 0 3 3 26),
    (⟨none,some 72,none,none,some 65⟩,.drift 3 2 0 false 15 4),
    (⟨none,some 72,none,none,some 67⟩,.early 3 3 76 5 2 0),
    (⟨none,some 72,none,none,some 69⟩,.stop 3 2 21 (-9)),
    (⟨none,some 72,none,none,some 71⟩,.drift 3 3 17 true 1 0)])) (.leaf [(⟨none,some 2,none,some 23,some 19⟩,.stop 5 2 18 (-1)),
    (⟨none,some 2,none,some 23,some 33⟩,.stop 5 2 18 (-1)),
    (⟨none,some 2,none,some 23,some 41⟩,.stop 5 2 16 (-1)),
    (⟨none,some 2,none,some 23,some 42⟩,.stop 5 2 16 (-1)),
    (⟨none,some 2,none,some 23,some 43⟩,.stop 5 2 13 (-3)),
    (⟨none,some 2,none,some 23,some 49⟩,.stop 5 2 24 (-1)),
    (⟨none,some 2,none,some 23,some 51⟩,.stop 5 2 24 (-1)),
    (⟨none,some 2,none,some 23,some 67⟩,.stop 5 2 26 (-1))]))

theorem midSet00p3OK : test .mid midSet00p3=true := by decide +kernel

def midSet00p4 : Tree :=
  (.fork .k 45
  (.fork .k 30
  (.fork .k 28
  (.leaf [(⟨none,some 24,none,some 23,some 6⟩,.drift 5 2 0 false 29 6),
    (⟨none,some 24,none,some 23,some 31⟩,.drift 5 2 0 false 27 6),
    (⟨none,some 24,none,some 23,some 42⟩,.drift 5 2 0 false 39 6),
    (⟨none,some 24,none,some 23,some 43⟩,.stop 5 2 18 (-6)),
    (⟨none,some 24,none,some 23,some 44⟩,.stop 5 2 18 (-6)),
    (⟨none,some 24,none,some 23,some 51⟩,.early 2 6 0 5 3 28),
    (⟨none,some 24,none,some 23,some 67⟩,.early 5 2 30 5 2 0),
    (⟨none,some 24,none,some 23,some 60⟩,.early 3 4 65 7 2 8),
    (⟨none,some 24,none,some 23,some 29⟩,.early 5 2 85 7 3 0),
    (⟨none,some 24,none,some 23,some 37⟩,.early 5 2 83 7 3 0),
    (⟨none,some 24,none,some 23,some 53⟩,.early 3 4 77 3 5 41),
    (⟨none,some 24,none,some 23,some 7⟩,.drift 5 2 6 false 78 0),
    (⟨none,some 24,none,some 23,some 13⟩,.drift 5 2 6 false 106 0),
    (⟨none,some 24,none,some 23,some 15⟩,.drift 5 2 6 false 78 0),
    (⟨none,some 24,none,some 23,some 25⟩,.drift 5 2 6 false 80 0),
    (⟨none,some 24,none,some 23,some 34⟩,.drift 5 2 6 false 102 0),
    (⟨none,some 24,none,some 23,some 36⟩,.drift 5 2 6 false 100 0),
    (⟨none,some 24,none,some 23,some 38⟩,.drift 5 2 6 false 98 0),
    (⟨none,some 24,none,some 23,some 66⟩,.drift 5 2 6 false 76 0),
    (⟨none,some 24,none,some 23,some 68⟩,.drift 5 2 6 false 74 0)])
  (.leaf [(⟨none,some 28,none,some 23,some 67⟩,.early 5 2 59 5 3 0)]))
  (.fork .k 32
  (.leaf [(⟨none,some 30,none,some 23,some 19⟩,.drift 5 2 17 false 2 0),
    (⟨none,some 30,none,some 23,some 25⟩,.drift 5 2 21 false 2 0),
    (⟨none,some 30,none,some 23,some 33⟩,.drift 5 2 17 false 2 0),
    (⟨none,some 30,none,some 23,some 41⟩,.drift 5 2 15 false 2 0),
    (⟨none,some 30,none,some 23,some 42⟩,.drift 5 2 15 false 2 0),
    (⟨none,some 30,none,some 23,some 43⟩,.drift 5 2 17 false 2 0),
    (⟨none,some 30,none,some 23,some 44⟩,.early 5 2 25 6 2 0),
    (⟨none,some 30,none,some 23,some 49⟩,.drift 5 2 22 false 2 0),
    (⟨none,some 30,none,some 23,some 51⟩,.drift 5 2 23 false 2 0),
    (⟨none,some 30,none,some 23,some 67⟩,.drift 5 2 25 false 2 0)])
  (.leaf [(⟨none,some 32,none,some 23,some 44⟩,.early 5 2 23 6 2 0)])))
  (.fork .k 47
  (.fork .k 46
  (.leaf [(⟨none,some 45,none,some 23,some 44⟩,.drift 5 2 16 false 5 0)])
  (.leaf [(⟨none,some 46,none,some 23,some 44⟩,.drift 5 2 16 false 5 0),
    (⟨none,some 46,none,some 23,some 51⟩,.early 3 5 9 5 2 24)]))
  (.fork .k 49
  (.leaf [(⟨none,some 47,none,some 23,some 33⟩,.stop 5 2 26 2),
    (⟨none,some 47,none,some 23,some 42⟩,.drift 5 2 15 false 5 1)])
  (.leaf [(⟨none,some 49,none,some 23,some 5⟩,.drift 3 2 13 false 6 0),
    (⟨none,some 49,none,some 23,some 6⟩,.drift 3 2 13 false 6 0),
    (⟨none,some 49,none,some 23,some 7⟩,.drift 3 2 13 false 6 0),
    (⟨none,some 49,none,some 23,some 13⟩,.drift 3 2 13 false 6 0),
    (⟨none,some 49,none,some 23,some 15⟩,.drift 3 2 13 false 6 0),
    (⟨none,some 49,none,some 23,some 19⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 49,none,some 23,some 29⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 49,none,some 23,some 30⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 49,none,some 23,some 31⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 49,none,some 23,some 33⟩,.stop 3 2 16 2),
    (⟨none,some 49,none,some 23,some 34⟩,.stop 3 2 16 2),
    (⟨none,some 49,none,some 23,some 36⟩,.stop 3 2 24 4),
    (⟨none,some 49,none,some 23,some 37⟩,.stop 3 2 15 1),
    (⟨none,some 49,none,some 23,some 38⟩,.stop 3 2 22 4),
    (⟨none,some 49,none,some 23,some 41⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 49,none,some 23,some 42⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 49,none,some 23,some 43⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 49,none,some 23,some 44⟩,.drift 3 2 14 false 6 0),
    (⟨none,some 49,none,some 23,some 49⟩,.drift 3 2 12 false 6 1),
    (⟨none,some 49,none,some 23,some 51⟩,.drift 3 2 18 false 6 1),
    (⟨none,some 49,none,some 23,some 66⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 49,none,some 23,some 67⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 49,none,some 23,some 68⟩,.stop 3 2 17 5),
    (⟨none,some 49,none,some 23,some 11⟩,.stop 3 2 22 2),
    (⟨none,some 49,none,some 23,some 53⟩,.drift 3 2 15 false 6 0),
    (⟨none,some 49,none,some 23,some 59⟩,.stop 3 2 20 2),
    (⟨none,some 49,none,some 23,some 60⟩,.stop 3 2 20 (-3))]))))

theorem midSet00p4OK : test .mid midSet00p4=true := by decide +kernel

def midSet00p5 : Tree :=
  (.fork .k 71
  (.fork .k 52
  (.leaf [(⟨none,some 50,none,some 23,some 5⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 50,none,some 23,some 6⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 50,none,some 23,some 7⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 50,none,some 23,some 13⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 50,none,some 23,some 15⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 50,none,some 23,some 19⟩,.drift 3 2 9 false 6 1),
    (⟨none,some 50,none,some 23,some 29⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 50,none,some 23,some 30⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 50,none,some 23,some 31⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 50,none,some 23,some 33⟩,.stop 3 2 16 2),
    (⟨none,some 50,none,some 23,some 34⟩,.stop 3 2 16 2),
    (⟨none,some 50,none,some 23,some 36⟩,.stop 3 2 24 4),
    (⟨none,some 50,none,some 23,some 37⟩,.stop 3 2 15 1),
    (⟨none,some 50,none,some 23,some 38⟩,.stop 3 2 22 4),
    (⟨none,some 50,none,some 23,some 41⟩,.drift 3 2 9 false 4 1),
    (⟨none,some 50,none,some 23,some 42⟩,.drift 3 2 9 false 4 1),
    (⟨none,some 50,none,some 23,some 43⟩,.early 3 2 13 3 2 9),
    (⟨none,some 50,none,some 23,some 44⟩,.drift 3 2 9 false 6 1),
    (⟨none,some 50,none,some 23,some 49⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 50,none,some 23,some 51⟩,.drift 3 2 18 false 9 2),
    (⟨none,some 50,none,some 23,some 66⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 50,none,some 23,some 67⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 50,none,some 23,some 68⟩,.stop 3 2 17 5),
    (⟨none,some 50,none,some 23,some 11⟩,.early 3 2 23 1 3 0),
    (⟨none,some 50,none,some 23,some 53⟩,.drift 3 2 9 false 11 1),
    (⟨none,some 50,none,some 23,some 59⟩,.early 3 2 21 1 3 0),
    (⟨none,some 50,none,some 23,some 60⟩,.stop 3 2 29 (-4))])
  (.fork .k 64
  (.leaf [(⟨none,some 52,none,some 23,some 6⟩,.early 5 2 33 4 4 0),
    (⟨none,some 52,none,some 23,some 7⟩,.early 3 2 21 4 2 0),
    (⟨none,some 52,none,some 23,some 13⟩,.early 3 3 23 5 2 0),
    (⟨none,some 52,none,some 23,some 15⟩,.early 3 2 21 4 2 0),
    (⟨none,some 52,none,some 23,some 25⟩,.drift 3 2 0 false 21 5),
    (⟨none,some 52,none,some 23,some 30⟩,.drift 3 2 15 false 13 0),
    (⟨none,some 52,none,some 23,some 31⟩,.early 5 2 29 4 4 0),
    (⟨none,some 52,none,some 23,some 34⟩,.early 3 3 19 5 2 0),
    (⟨none,some 52,none,some 23,some 36⟩,.early 3 3 17 5 2 0),
    (⟨none,some 52,none,some 23,some 38⟩,.early 3 3 15 5 2 0),
    (⟨none,some 52,none,some 23,some 44⟩,.drift 5 2 16 false 7 0),
    (⟨none,some 52,none,some 23,some 51⟩,.drift 3 2 4 true 15 1),
    (⟨none,some 52,none,some 23,some 66⟩,.early 3 2 19 4 2 0),
    (⟨none,some 52,none,some 23,some 68⟩,.early 3 2 17 4 2 0),
    (⟨none,some 52,none,some 23,some 11⟩,.stop 3 2 19 (-7)),
    (⟨none,some 52,none,some 23,some 53⟩,.stop 3 2 19 (-7)),
    (⟨none,some 52,none,some 23,some 59⟩,.stop 3 2 17 (-7)),
    (⟨none,some 52,none,some 23,some 60⟩,.stop 3 2 17 (-7)),
    (⟨none,some 52,none,some 23,some 29⟩,.drift 5 2 27 false 43 0),
    (⟨none,some 52,none,some 23,some 37⟩,.drift 5 2 25 false 41 0)])
  (.leaf [(⟨none,some 64,none,some 23,some 29⟩,.early 5 2 65 3 5 0),
    (⟨none,some 64,none,some 23,some 42⟩,.stop 5 2 48 (-7)),
    (⟨none,some 64,none,some 23,some 43⟩,.stop 5 2 38 4),
    (⟨none,some 64,none,some 23,some 44⟩,.early 2 6 0 3 5 44),
    (⟨none,some 64,none,some 23,some 49⟩,.stop 3 5 55 (-6)),
    (⟨none,some 64,none,some 23,some 51⟩,.early 5 2 39 2 6 0),
    (⟨none,some 64,none,some 23,some 67⟩,.early 5 2 47 5 3 0),
    (⟨none,some 64,none,some 23,some 25⟩,.stop 3 5 38 (-12)),
    (⟨none,some 64,none,some 23,some 37⟩,.early 5 2 63 3 5 0),
    (⟨none,some 64,none,some 23,some 40⟩,.early 2 6 0 3 5 42),
    (⟨none,some 64,none,some 23,some 7⟩,.stop 5 2 38 (-7)),
    (⟨none,some 64,none,some 23,some 15⟩,.stop 5 2 38 (-7)),
    (⟨none,some 64,none,some 23,some 31⟩,.stop 5 2 16 (-6)),
    (⟨none,some 64,none,some 23,some 34⟩,.stop 5 2 62 (-7)),
    (⟨none,some 64,none,some 23,some 36⟩,.stop 5 2 60 (-7)),
    (⟨none,some 64,none,some 23,some 38⟩,.stop 5 2 58 (-7)),
    (⟨none,some 64,none,some 23,some 66⟩,.stop 5 2 36 (-7)),
    (⟨none,some 64,none,some 23,some 6⟩,.stop 5 2 18 (-6)),
    (⟨none,some 64,none,some 23,some 13⟩,.stop 5 2 66 (-7)),
    (⟨none,some 64,none,some 23,some 68⟩,.stop 5 2 34 (-7)),
    (⟨none,some 64,none,some 23,some 11⟩,.stop 3 5 36 (-12)),
    (⟨none,some 64,none,some 23,some 53⟩,.stop 3 5 36 (-12)),
    (⟨none,some 64,none,some 23,some 59⟩,.stop 3 5 34 (-12)),
    (⟨none,some 64,none,some 23,some 19⟩,.early 6 8 0 3 11 64),
    (⟨none,some 64,none,some 23,some 23⟩,.early 5 9 0 3 11 60)])))
  (.fork .m 23
  (.fork .m 8
  (.leaf [(⟨none,some 71,none,some 7,some 17⟩,.early 5 2 16 5 2 4),
    (⟨none,some 71,none,some 7,some 47⟩,.stop 3 2 35 (-7)),
    (⟨none,some 71,none,some 7,some 49⟩,.drift 3 2 0 false 19 4),
    (⟨none,some 71,none,some 7,some 50⟩,.early 1 5 0 3 3 34),
    (⟨none,some 71,none,some 7,some 22⟩,.early 5 2 24 3 3 37)])
  (.fork .m 22
  (.leaf [(⟨none,some 71,none,some 8,some 17⟩,.early 5 2 30 5 2 0),
    (⟨none,some 71,none,some 8,some 47⟩,.early 1 4 0 3 2 32),
    (⟨none,some 71,none,some 8,some 49⟩,.stop 3 2 14 (-4)),
    (⟨none,some 71,none,some 8,some 22⟩,.early 3 4 73 3 5 43)])
  (.leaf [(⟨none,some 71,none,some 22,some 47⟩,.early 5 2 41 3 3 48),
    (⟨none,some 71,none,some 22,some 49⟩,.stop 3 2 20 (-4)),
    (⟨none,some 71,none,some 22,some 50⟩,.drift 3 3 33 false 7 0),
    (⟨none,some 71,none,some 22,some 22⟩,.early 5 2 39 3 3 46)])))
  (.fork .m 25
  (.leaf [(⟨none,some 71,none,some 23,some 49⟩,.early 3 2 15 2 4 0)])
  (.fork .m 43
  (.leaf [(⟨none,some 71,none,some 25,some 22⟩,.drift 5 2 0 false 29 6)])
  (.leaf [(⟨none,some 71,none,some 43,some 49⟩,.drift 3 3 18 true 3 0)])))))

theorem midSet00p5OK : test .mid midSet00p5=true := by decide +kernel

def midSet00p6 : Tree :=
  (.both (.fork .m 45
  (.fork .m 25
  (.leaf [(⟨none,some 72,none,some 23,some 13⟩,.drift 3 2 30 false 6 0),
    (⟨none,some 72,none,some 23,some 34⟩,.stop 3 2 28 2),
    (⟨none,some 72,none,some 23,some 51⟩,.early 5 2 41 2 6 0),
    (⟨none,some 72,none,some 23,some 53⟩,.stop 3 5 40 (-12)),
    (⟨none,some 72,none,some 23,some 59⟩,.stop 3 5 34 (-12)),
    (⟨none,some 72,none,some 23,some 66⟩,.drift 5 2 6 false 76 0),
    (⟨none,some 72,none,some 23,some 68⟩,.drift 5 2 6 false 72 0)])
  (.leaf [(⟨none,some 72,none,some 25,some 13⟩,.early 5 2 31 6 2 0),
    (⟨none,some 72,none,some 25,some 27⟩,.stop 5 2 28 (-6)),
    (⟨none,some 72,none,some 25,some 30⟩,.early 5 2 49 5 3 0),
    (⟨none,some 72,none,some 25,some 34⟩,.early 5 2 27 6 2 0),
    (⟨none,some 72,none,some 25,some 36⟩,.early 5 2 25 6 2 0),
    (⟨none,some 72,none,some 25,some 38⟩,.early 5 2 19 6 2 0),
    (⟨none,some 72,none,some 25,some 40⟩,.early 5 2 21 6 2 0),
    (⟨none,some 72,none,some 25,some 42⟩,.early 5 2 41 5 3 0),
    (⟨none,some 72,none,some 25,some 47⟩,.early 3 2 9 3 2 3),
    (⟨none,some 72,none,some 25,some 55⟩,.stop 5 4 54 4),
    (⟨none,some 72,none,some 25,some 66⟩,.drift 5 2 0 false 27 6),
    (⟨none,some 72,none,some 25,some 68⟩,.drift 5 2 0 false 25 6),
    (⟨none,some 72,none,some 25,some 24⟩,.stop 5 2 26 (-6)),
    (⟨none,some 72,none,some 25,some 32⟩,.early 5 2 47 5 3 0),
    (⟨none,some 72,none,some 25,some 48⟩,.early 5 2 43 5 3 0),
    (⟨none,some 72,none,some 25,some 53⟩,.stop 5 2 24 (-6)),
    (⟨none,some 72,none,some 25,some 59⟩,.stop 5 2 22 (-6)),
    (⟨none,some 72,none,some 25,some 60⟩,.stop 5 2 22 (-6))]))
  (.fork .k 72
  (.leaf [(⟨none,some 71,none,some 58,some 17⟩,.early 5 2 32 5 2 0),
    (⟨none,some 71,none,some 58,some 47⟩,.stop 3 3 39 (-9)),
    (⟨none,some 71,none,some 58,some 49⟩,.stop 3 2 16 (-4))])
  (.leaf [(⟨none,some 72,none,some 45,some 60⟩,.early 3 5 53 7 2 0)]))) (.fork .k 32
  (.fork .k 24
  (.leaf [(⟨none,some 2,some 23,none,some 19⟩,.stop 7 2 22 (-1)),
    (⟨none,some 2,some 23,none,some 30⟩,.stop 7 2 28 (-1)),
    (⟨none,some 2,some 23,none,some 41⟩,.stop 7 2 20 (-1)),
    (⟨none,some 2,some 23,none,some 42⟩,.stop 7 2 20 (-1)),
    (⟨none,some 2,some 23,none,some 43⟩,.stop 7 2 17 (-3)),
    (⟨none,some 2,some 23,none,some 45⟩,.stop 7 2 28 (-1)),
    (⟨none,some 2,some 23,none,some 47⟩,.stop 7 2 31 (-3))])
  (.fork .k 30
  (.leaf [(⟨none,some 24,some 23,none,some 6⟩,.drift 7 2 0 false 37 8),
    (⟨none,some 24,some 23,none,some 31⟩,.drift 7 2 0 false 35 8),
    (⟨none,some 24,some 23,none,some 42⟩,.early 7 2 47 7 3 0),
    (⟨none,some 24,some 23,none,some 47⟩,.early 3 5 41 7 2 42)])
  (.leaf [(⟨none,some 30,some 23,none,some 6⟩,.drift 3 2 20 false 2 0),
    (⟨none,some 30,some 23,none,some 19⟩,.drift 3 2 17 false 2 0),
    (⟨none,some 30,some 23,none,some 25⟩,.drift 7 2 25 false 2 0),
    (⟨none,some 30,some 23,none,some 29⟩,.drift 3 2 16 false 2 0),
    (⟨none,some 30,some 23,none,some 30⟩,.drift 3 2 16 false 2 0),
    (⟨none,some 30,some 23,none,some 31⟩,.drift 3 2 16 false 2 0),
    (⟨none,some 30,some 23,none,some 41⟩,.drift 3 2 16 false 2 0),
    (⟨none,some 30,some 23,none,some 42⟩,.drift 3 2 16 false 2 0),
    (⟨none,some 30,some 23,none,some 43⟩,.drift 3 2 16 false 2 0),
    (⟨none,some 30,some 23,none,some 44⟩,.early 7 2 33 8 2 0),
    (⟨none,some 30,some 23,none,some 45⟩,.drift 3 2 20 false 2 0),
    (⟨none,some 30,some 23,none,some 47⟩,.drift 3 2 29 false 2 0),
    (⟨none,some 30,some 23,none,some 67⟩,.drift 3 2 18 false 2 0),
    (⟨none,some 30,some 23,none,some 37⟩,.stop 3 2 19 1),
    (⟨none,some 30,some 23,none,some 33⟩,.stop 3 2 20 2),
    (⟨none,some 30,some 23,none,some 39⟩,.early 3 2 18 3 2 0)])))
  (.fork .k 46
  (.fork .k 45
  (.leaf [(⟨none,some 32,some 23,none,some 6⟩,.drift 3 2 10 false 11 0),
    (⟨none,some 32,some 23,none,some 19⟩,.drift 3 2 10 false 8 0),
    (⟨none,some 32,some 23,none,some 29⟩,.drift 3 2 10 false 7 0),
    (⟨none,some 32,some 23,none,some 30⟩,.drift 3 2 10 false 7 0),
    (⟨none,some 32,some 23,none,some 31⟩,.drift 3 2 10 false 7 0),
    (⟨none,some 32,some 23,none,some 33⟩,.stop 3 2 18 2),
    (⟨none,some 32,some 23,none,some 37⟩,.stop 3 2 17 1),
    (⟨none,some 32,some 23,none,some 41⟩,.drift 3 2 10 false 6 0),
    (⟨none,some 32,some 23,none,some 43⟩,.early 3 2 25 4 2 0),
    (⟨none,some 32,some 23,none,some 44⟩,.early 7 2 31 8 2 0),
    (⟨none,some 32,some 23,none,some 45⟩,.drift 3 2 10 false 11 0),
    (⟨none,some 32,some 23,none,some 47⟩,.drift 3 2 20 false 11 2),
    (⟨none,some 32,some 23,none,some 67⟩,.drift 3 2 10 false 9 0),
    (⟨none,some 32,some 23,none,some 39⟩,.early 3 2 16 3 2 0)])
  (.leaf [(⟨none,some 45,some 23,none,some 6⟩,.drift 3 2 13 false 6 0),
    (⟨none,some 45,some 23,none,some 19⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 45,some 23,none,some 25⟩,.drift 7 2 21 false 6 0),
    (⟨none,some 45,some 23,none,some 29⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 45,some 23,none,some 30⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 45,some 23,none,some 31⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 45,some 23,none,some 33⟩,.stop 3 2 16 2),
    (⟨none,some 45,some 23,none,some 37⟩,.stop 3 2 15 1),
    (⟨none,some 45,some 23,none,some 41⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 45,some 23,none,some 42⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 45,some 23,none,some 43⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 45,some 23,none,some 45⟩,.drift 3 2 12 false 6 1),
    (⟨none,some 45,some 23,none,some 47⟩,.drift 3 2 18 false 6 1),
    (⟨none,some 45,some 23,none,some 67⟩,.drift 3 2 12 false 6 0)]))
  (.fork .k 47
  (.leaf [(⟨none,some 46,some 23,none,some 6⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 46,some 23,none,some 19⟩,.drift 3 2 9 false 6 1),
    (⟨none,some 46,some 23,none,some 29⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 46,some 23,none,some 30⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 46,some 23,none,some 31⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 46,some 23,none,some 33⟩,.stop 3 2 16 2),
    (⟨none,some 46,some 23,none,some 37⟩,.stop 3 2 15 1),
    (⟨none,some 46,some 23,none,some 41⟩,.drift 3 2 9 false 4 1),
    (⟨none,some 46,some 23,none,some 42⟩,.drift 3 2 9 false 4 1),
    (⟨none,some 46,some 23,none,some 43⟩,.early 3 2 13 3 2 9),
    (⟨none,some 46,some 23,none,some 45⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 46,some 23,none,some 47⟩,.drift 3 2 18 false 9 2),
    (⟨none,some 46,some 23,none,some 67⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 46,some 23,none,some 39⟩,.early 3 2 14 3 2 0)])
  (.leaf [(⟨none,some 47,some 23,none,some 6⟩,.stop 3 2 15 (-3)),
    (⟨none,some 47,some 23,none,some 19⟩,.early 3 2 10 3 2 4),
    (⟨none,some 47,some 23,none,some 25⟩,.early 7 2 41 8 2 0),
    (⟨none,some 47,some 23,none,some 30⟩,.drift 7 2 23 false 5 1),
    (⟨none,some 47,some 23,none,some 31⟩,.drift 3 2 4 true 21 1),
    (⟨none,some 47,some 23,none,some 41⟩,.drift 3 4 33 false 10 1),
    (⟨none,some 47,some 23,none,some 45⟩,.drift 7 2 19 false 9 1),
    (⟨none,some 47,some 23,none,some 47⟩,.drift 3 2 4 true 15 1),
    (⟨none,some 47,some 23,none,some 39⟩,.stop 3 4 49 (-11))])))))

theorem midSet00p6OK : test .mid midSet00p6=true := by decide +kernel

def midSet00p7 : Tree :=
  (.both (.fork .l 27
  (.fork .l 23
  (.fork .l 8
  (.fork .l 7
  (.leaf [(⟨none,some 71,some 5,none,some 46⟩,.early 3 4 8 2 5 2),
    (⟨none,some 71,some 5,none,some 52⟩,.early 3 4 10 2 5 2)])
  (.leaf [(⟨none,some 71,some 7,none,some 45⟩,.drift 3 2 0 false 19 4),
    (⟨none,some 71,some 7,none,some 46⟩,.early 1 5 0 3 3 34),
    (⟨none,some 71,some 7,none,some 52⟩,.early 1 5 0 3 3 36)]))
  (.fork .k 72
  (.fork .l 22
  (.leaf [(⟨none,some 71,some 8,none,some 45⟩,.stop 3 2 14 (-4))])
  (.leaf [(⟨none,some 71,some 22,none,some 17⟩,.drift 3 2 18 false 4 0),
    (⟨none,some 71,some 22,none,some 45⟩,.stop 3 2 20 (-4)),
    (⟨none,some 71,some 22,none,some 46⟩,.drift 3 3 33 false 7 0),
    (⟨none,some 71,some 22,none,some 52⟩,.drift 3 3 35 false 9 0)]))
  (.leaf [(⟨none,some 72,some 22,none,some 33⟩,.drift 3 2 12 false 10 0),
    (⟨none,some 72,some 22,none,some 41⟩,.drift 3 2 10 false 8 0),
    (⟨none,some 72,some 22,none,some 42⟩,.drift 3 2 10 false 8 0),
    (⟨none,some 72,some 22,none,some 48⟩,.drift 3 2 10 false 10 0),
    (⟨none,some 72,some 22,none,some 13⟩,.drift 3 4 31 false 6 0)])))
  (.fork .l 24
  (.fork .k 71
  (.fork .k 64
  (.leaf [(⟨none,some 52,some 23,none,some 42⟩,.drift 7 2 19 false 6 1),
    (⟨none,some 52,some 23,none,some 43⟩,.early 7 2 17 7 2 11),
    (⟨none,some 52,some 23,none,some 33⟩,.stop 7 2 31 2)])
  (.leaf [(⟨none,some 64,some 23,none,some 29⟩,.stop 7 2 47 (-8)),
    (⟨none,some 64,some 23,none,some 30⟩,.stop 7 2 30 (-3)),
    (⟨none,some 64,some 23,none,some 43⟩,.stop 7 2 42 6),
    (⟨none,some 64,some 23,none,some 44⟩,.early 2 8 0 3 7 48),
    (⟨none,some 64,some 23,none,some 47⟩,.stop 7 3 72 3),
    (⟨none,some 64,some 23,none,some 25⟩,.stop 7 2 37 (-7)),
    (⟨none,some 64,some 23,none,some 37⟩,.stop 7 2 45 (-8)),
    (⟨none,some 64,some 23,none,some 40⟩,.early 2 8 0 3 7 46),
    (⟨none,some 64,some 23,none,some 39⟩,.stop 7 3 68 10),
    (⟨none,some 64,some 23,none,some 72⟩,.early 2 8 0 3 7 50)]))
  (.fork .k 72
  (.leaf [(⟨none,some 71,some 23,none,some 45⟩,.early 3 2 15 2 4 0)])
  (.leaf [(⟨none,some 72,some 23,none,some 41⟩,.drift 3 2 10 false 6 0),
    (⟨none,some 72,some 23,none,some 33⟩,.stop 3 2 20 2)])))
  (.fork .k 72
  (.fork .l 25
  (.leaf [(⟨none,some 71,some 24,none,some 45⟩,.early 3 5 43 7 2 34),
    (⟨none,some 71,some 24,none,some 46⟩,.stop 3 2 25 (-9)),
    (⟨none,some 71,some 24,none,some 52⟩,.early 1 5 0 3 3 40),
    (⟨none,some 71,some 24,none,some 17⟩,.early 3 2 20 3 2 0)])
  (.leaf [(⟨none,some 71,some 25,none,some 22⟩,.drift 7 2 0 false 37 8)]))
  (.leaf [(⟨none,some 72,some 25,none,some 36⟩,.early 7 2 33 8 2 0),
    (⟨none,some 72,some 25,none,some 38⟩,.early 7 2 23 8 2 0),
    (⟨none,some 72,some 25,none,some 42⟩,.early 7 2 49 7 3 0),
    (⟨none,some 72,some 25,none,some 66⟩,.drift 7 2 0 false 35 8),
    (⟨none,some 72,some 25,none,some 68⟩,.drift 7 2 0 false 33 8)]))))
  (.fork .l 51
  (.fork .l 33
  (.fork .k 72
  (.fork .l 30
  (.leaf [(⟨none,some 71,some 27,none,some 46⟩,.drift 3 2 21 true 5 0),
    (⟨none,some 71,some 27,none,some 17⟩,.early 3 2 26 3 2 0)])
  (.leaf [(⟨none,some 71,some 30,none,some 17⟩,.drift 3 2 16 false 4 0),
    (⟨none,some 71,some 30,none,some 45⟩,.drift 3 2 15 false 4 0),
    (⟨none,some 71,some 30,none,some 46⟩,.drift 3 4 27 false 4 0),
    (⟨none,some 71,some 30,none,some 52⟩,.drift 3 4 27 false 6 0)]))
  (.leaf [(⟨none,some 72,some 30,none,some 41⟩,.drift 3 2 10 false 5 0),
    (⟨none,some 72,some 30,none,some 42⟩,.drift 3 2 10 false 5 0),
    (⟨none,some 72,some 30,none,some 27⟩,.stop 3 4 58 (-4)),
    (⟨none,some 72,some 30,none,some 33⟩,.drift 3 2 12 false 7 0),
    (⟨none,some 72,some 30,none,some 48⟩,.drift 3 2 10 false 7 0)]))
  (.fork .l 41
  (.leaf [(⟨none,some 71,some 33,none,some 46⟩,.early 2 4 0 3 3 18),
    (⟨none,some 71,some 33,none,some 52⟩,.early 2 4 0 3 3 20),
    (⟨none,some 71,some 33,none,some 17⟩,.stop 3 2 20 1)])
  (.fork .l 44
  (.leaf [(⟨none,some 71,some 41,none,some 46⟩,.early 2 4 0 3 3 16),
    (⟨none,some 71,some 41,none,some 52⟩,.early 2 4 0 3 3 18),
    (⟨none,some 71,some 41,none,some 17⟩,.drift 3 2 16 false 4 1)])
  (.leaf [(⟨none,some 71,some 44,none,some 45⟩,.drift 3 3 18 true 3 0)]))))
  (.fork .l 59
  (.fork .l 53
  (.leaf [(⟨none,some 71,some 51,none,some 46⟩,.stop 3 2 28 (-10)),
    (⟨none,some 71,some 51,none,some 52⟩,.early 1 5 0 3 3 42),
    (⟨none,some 71,some 51,none,some 17⟩,.early 3 2 22 3 2 0)])
  (.fork .l 58
  (.leaf [(⟨none,some 71,some 53,none,some 45⟩,.stop 3 2 27 (-7)),
    (⟨none,some 71,some 53,none,some 46⟩,.stop 3 2 21 (-9)),
    (⟨none,some 71,some 53,none,some 52⟩,.early 1 5 0 3 3 38)])
  (.leaf [(⟨none,some 71,some 58,none,some 45⟩,.stop 3 2 16 (-4)),
    (⟨none,some 71,some 58,none,some 17⟩,.drift 3 2 0 false 29 4)])))
  (.fork .l 60
  (.leaf [(⟨none,some 71,some 59,none,some 45⟩,.stop 3 2 25 (-7)),
    (⟨none,some 71,some 59,none,some 46⟩,.stop 3 2 17 (-9)),
    (⟨none,some 71,some 59,none,some 52⟩,.early 1 5 0 3 3 36),
    (⟨none,some 71,some 59,none,some 17⟩,.early 3 2 16 3 2 0)])
  (.fork .l 71
  (.leaf [(⟨none,some 71,some 60,none,some 45⟩,.stop 3 2 25 (-7)),
    (⟨none,some 71,some 60,none,some 46⟩,.stop 3 2 17 (-9))])
  (.leaf [(⟨none,some 71,some 71,none,some 45⟩,.early 3 2 8 3 2 6),
    (⟨none,some 71,some 71,none,some 46⟩,.stop 3 2 24 (-10)),
    (⟨none,some 71,some 71,none,some 52⟩,.early 1 5 0 3 3 40),
    (⟨none,some 71,some 71,none,some 17⟩,.early 3 2 20 3 2 0)])))))) (.fork .l 22
  (.fork .l 8
  (.leaf [(⟨none,some 2,some 7,some 23,some 30⟩,.stop 5 2 40 (-1))])
  (.leaf [(⟨none,some 2,some 8,some 23,some 30⟩,.stop 7 2 34 (-1)),
    (⟨none,some 2,some 8,some 23,some 32⟩,.stop 7 2 32 (-1)),
    (⟨none,some 2,some 8,some 23,some 46⟩,.stop 5 2 29 (-1)),
    (⟨none,some 2,some 8,some 23,some 60⟩,.stop 7 2 36 (-1))]))
  (.fork .l 23
  (.leaf [(⟨none,some 2,some 22,some 23,some 30⟩,.stop 5 2 25 (-1)),
    (⟨none,some 2,some 22,some 23,some 32⟩,.stop 5 2 23 (-1)),
    (⟨none,some 2,some 22,some 23,some 45⟩,.stop 5 2 21 (-1)),
    (⟨none,some 2,some 22,some 23,some 46⟩,.stop 5 2 21 (-1)),
    (⟨none,some 2,some 22,some 23,some 60⟩,.stop 5 2 27 (-1))])
  (.fork .m 45
  (.leaf [(⟨none,some 2,some 23,some 43,some 33⟩,.stop 5 2 20 (-1)),
    (⟨none,some 2,some 23,some 43,some 49⟩,.stop 5 2 24 (-1)),
    (⟨none,some 2,some 23,some 43,some 51⟩,.stop 5 2 21 (-5)),
    (⟨none,some 2,some 23,some 43,some 52⟩,.stop 5 2 21 (-5)),
    (⟨none,some 2,some 23,some 43,some 67⟩,.stop 5 2 28 (-1))])
  (.leaf [(⟨none,some 2,some 23,some 45,some 44⟩,.stop 7 2 32 (-1)),
    (⟨none,some 2,some 23,some 45,some 49⟩,.stop 5 2 23 (-1)),
    (⟨none,some 2,some 23,some 45,some 50⟩,.stop 5 2 23 (-1)),
    (⟨none,some 2,some 23,some 45,some 52⟩,.stop 5 2 25 (-1)),
    (⟨none,some 2,some 23,some 45,some 67⟩,.stop 5 2 20 (-1))])))))

theorem midSet00p7OK : test .mid midSet00p7=true := by decide +kernel

def midSet00 : Tree := (.both (.both (.both midSet00p0 midSet00p1) (.both midSet00p2 midSet00p3)) (.both (.both midSet00p4 midSet00p5) (.both midSet00p6 midSet00p7)))

theorem midSet00OK : test .mid midSet00=true :=
  (combine (combine (combine midSet00p0OK midSet00p1OK) (combine midSet00p2OK midSet00p3OK)) (combine (combine midSet00p4OK midSet00p5OK) (combine midSet00p6OK midSet00p7OK)))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.midSet00p0OK
#print axioms Goldbach18.Tree65.midSet00p1OK
#print axioms Goldbach18.Tree65.midSet00p2OK
#print axioms Goldbach18.Tree65.midSet00p3OK
#print axioms Goldbach18.Tree65.midSet00p4OK
#print axioms Goldbach18.Tree65.midSet00p5OK
#print axioms Goldbach18.Tree65.midSet00p6OK
#print axioms Goldbach18.Tree65.midSet00p7OK
#print axioms Goldbach18.Tree65.midSet00OK
