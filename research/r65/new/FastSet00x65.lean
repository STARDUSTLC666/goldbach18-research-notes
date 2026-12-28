import Tree65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 RMask64

def fastSet00p0 : Tree :=
  (.both (.leaf [(⟨none,none,none,some 23,some 0⟩,.stop 5 2 11 (-3)),
    (⟨none,none,none,some 23,some 1⟩,.stop 5 2 17 (-3)),
    (⟨none,none,none,some 23,some 6⟩,.early 5 2 12 5 2 2),
    (⟨none,none,none,some 23,some 9⟩,.stop 5 2 32 4),
    (⟨none,none,none,some 23,some 11⟩,.stop 5 2 34 4),
    (⟨none,none,none,some 23,some 13⟩,.early 5 2 29 6 2 0),
    (⟨none,none,none,some 23,some 15⟩,.stop 5 2 19 (-5)),
    (⟨none,none,none,some 23,some 21⟩,.stop 5 2 15 (-3)),
    (⟨none,none,none,some 23,some 23⟩,.early 5 2 12 5 2 10),
    (⟨none,none,none,some 23,some 24⟩,.stop 5 2 20 (-6)),
    (⟨none,none,none,some 23,some 27⟩,.stop 5 2 24 (-6)),
    (⟨none,none,none,some 23,some 31⟩,.early 5 2 12 5 2 4),
    (⟨none,none,none,some 23,some 34⟩,.early 5 2 25 6 2 0),
    (⟨none,none,none,some 23,some 36⟩,.early 5 2 23 6 2 0),
    (⟨none,none,none,some 23,some 38⟩,.early 5 2 17 6 2 0),
    (⟨none,none,none,some 23,some 40⟩,.early 5 2 19 6 2 0),
    (⟨none,none,none,some 23,some 44⟩,.drift 5 2 15 false 5 0),
    (⟨none,none,none,some 23,some 47⟩,.early 5 2 12 5 2 8),
    (⟨none,none,none,some 23,some 50⟩,.drift 5 2 15 false 3 1),
    (⟨none,none,none,some 23,some 53⟩,.stop 5 2 20 (-6)),
    (⟨none,none,none,some 23,some 55⟩,.stop 5 4 50 4),
    (⟨none,none,none,some 23,some 57⟩,.stop 5 2 13 (-3)),
    (⟨none,none,none,some 23,some 59⟩,.stop 5 2 18 (-6)),
    (⟨none,none,none,some 23,some 60⟩,.stop 5 2 18 (-6)),
    (⟨none,none,none,some 23,some 61⟩,.stop 5 2 32 4),
    (⟨none,none,none,some 23,some 63⟩,.stop 5 2 34 4),
    (⟨none,none,none,some 23,some 66⟩,.drift 5 2 0 false 25 6),
    (⟨none,none,none,some 23,some 68⟩,.drift 5 2 0 false 23 6),
    (⟨none,none,none,some 23,some 69⟩,.stop 5 2 21 (-5)),
    (⟨none,none,none,some 23,some 71⟩,.stop 5 2 14 (-6)),
    (⟨none,none,none,some 23,some 72⟩,.stop 5 2 14 (-6))]) (.both (.leaf [(⟨none,none,some 23,none,some 0⟩,.stop 7 2 15 (-3)),
    (⟨none,none,some 23,none,some 1⟩,.stop 7 2 21 (-3)),
    (⟨none,none,some 23,none,some 3⟩,.stop 7 2 46 6),
    (⟨none,none,some 23,none,some 6⟩,.early 7 2 16 7 2 2),
    (⟨none,none,some 23,none,some 9⟩,.stop 7 2 36 6),
    (⟨none,none,some 23,none,some 11⟩,.stop 7 2 38 6),
    (⟨none,none,some 23,none,some 13⟩,.early 7 2 37 8 2 0),
    (⟨none,none,some 23,none,some 21⟩,.stop 7 2 19 (-3)),
    (⟨none,none,some 23,none,some 23⟩,.early 7 2 16 7 2 14),
    (⟨none,none,some 23,none,some 31⟩,.early 7 2 16 7 2 4),
    (⟨none,none,some 23,none,some 34⟩,.early 7 2 33 8 2 0),
    (⟨none,none,some 23,none,some 36⟩,.early 7 2 31 8 2 0),
    (⟨none,none,some 23,none,some 38⟩,.early 7 2 21 8 2 0),
    (⟨none,none,some 23,none,some 40⟩,.early 7 2 23 8 2 0),
    (⟨none,none,some 23,none,some 43⟩,.early 7 2 16 7 2 12),
    (⟨none,none,some 23,none,some 46⟩,.drift 7 2 19 false 3 1),
    (⟨none,none,some 23,none,some 52⟩,.drift 7 2 19 false 5 0),
    (⟨none,none,some 23,none,some 57⟩,.stop 7 2 17 (-3)),
    (⟨none,none,some 23,none,some 61⟩,.stop 7 2 36 6),
    (⟨none,none,some 23,none,some 63⟩,.stop 7 2 38 6),
    (⟨none,none,some 23,none,some 66⟩,.drift 7 2 0 false 33 8),
    (⟨none,none,some 23,none,some 68⟩,.drift 7 2 0 false 31 8),
    (⟨none,none,some 23,none,some 70⟩,.stop 7 2 41 7)]) (.fork .l 8
  (.fork .m 23
  (.leaf [(⟨none,none,some 7,some 22,some 0⟩,.stop 7 2 23 (-3)),
    (⟨none,none,some 7,some 22,some 1⟩,.stop 7 2 29 (-3)),
    (⟨none,none,some 7,some 22,some 3⟩,.stop 7 2 54 6),
    (⟨none,none,some 7,some 22,some 6⟩,.early 7 2 24 7 2 2),
    (⟨none,none,some 7,some 22,some 7⟩,.early 7 2 24 7 2 14),
    (⟨none,none,some 7,some 22,some 9⟩,.stop 7 2 44 6),
    (⟨none,none,some 7,some 22,some 11⟩,.stop 7 2 46 6),
    (⟨none,none,some 7,some 22,some 13⟩,.early 7 2 45 8 2 0),
    (⟨none,none,some 7,some 22,some 21⟩,.stop 7 2 27 (-3)),
    (⟨none,none,some 7,some 22,some 23⟩,.early 7 2 24 7 2 22),
    (⟨none,none,some 7,some 22,some 31⟩,.early 7 2 24 7 2 4),
    (⟨none,none,some 7,some 22,some 34⟩,.early 7 2 41 8 2 0),
    (⟨none,none,some 7,some 22,some 36⟩,.early 7 2 39 8 2 0),
    (⟨none,none,some 7,some 22,some 38⟩,.early 7 2 29 8 2 0),
    (⟨none,none,some 7,some 22,some 40⟩,.early 7 2 31 8 2 0),
    (⟨none,none,some 7,some 22,some 43⟩,.early 7 2 24 7 2 12),
    (⟨none,none,some 7,some 22,some 45⟩,.stop 7 2 52 6),
    (⟨none,none,some 7,some 22,some 57⟩,.stop 7 2 25 (-3)),
    (⟨none,none,some 7,some 22,some 61⟩,.stop 7 2 44 6),
    (⟨none,none,some 7,some 22,some 63⟩,.stop 7 2 46 6),
    (⟨none,none,some 7,some 22,some 66⟩,.early 7 2 41 7 3 0),
    (⟨none,none,some 7,some 22,some 68⟩,.drift 7 2 0 false 39 8),
    (⟨none,none,some 7,some 22,some 70⟩,.stop 7 2 49 7)])
  (.leaf [(⟨none,none,some 7,some 23,some 32⟩,.early 7 2 24 7 2 6),
    (⟨none,none,some 7,some 23,some 45⟩,.stop 5 2 40 4),
    (⟨none,none,some 7,some 23,some 30⟩,.early 7 2 24 7 2 4),
    (⟨none,none,some 7,some 23,some 42⟩,.early 7 2 24 7 2 12),
    (⟨none,none,some 7,some 23,some 48⟩,.early 7 2 24 7 2 10),
    (⟨none,none,some 7,some 23,some 16⟩,.stop 7 2 52 5),
    (⟨none,none,some 7,some 23,some 19⟩,.stop 7 2 48 4),
    (⟨none,none,some 7,some 23,some 67⟩,.stop 7 2 52 5),
    (⟨none,none,some 7,some 23,some 46⟩,.early 5 2 81 5 3 0),
    (⟨none,none,some 7,some 23,some 52⟩,.early 5 2 89 5 3 0)]))
  (.leaf [(⟨none,none,some 8,some 23,some 33⟩,.stop 7 2 38 1)]))))

theorem fastSet00p0OK : test .fast fastSet00p0=true := by decide +kernel

def fastSet00p1 : Tree :=
  (.fork .m 30
  (.fork .l 24
  (.fork .m 23
  (.fork .m 22
  (.leaf [(⟨none,none,some 23,some 19,some 44⟩,.stop 7 2 26 8),
    (⟨none,none,some 23,some 19,some 49⟩,.stop 7 2 24 3),
    (⟨none,none,some 23,some 19,some 50⟩,.stop 7 2 24 8),
    (⟨none,none,some 23,some 19,some 30⟩,.stop 7 2 36 8),
    (⟨none,none,some 23,some 19,some 7⟩,.stop 7 2 48 4),
    (⟨none,none,some 23,some 19,some 32⟩,.stop 7 2 34 8)])
  (.leaf [(⟨none,none,some 23,some 22,some 7⟩,.early 7 2 24 7 2 14)]))
  (.fork .l 23
  (.leaf [(⟨none,none,some 19,some 23,some 45⟩,.stop 5 2 20 3),
    (⟨none,none,some 19,some 23,some 46⟩,.stop 5 2 20 6),
    (⟨none,none,some 19,some 23,some 52⟩,.stop 5 2 22 6)])
  (.leaf [(⟨none,none,some 23,some 23,some 16⟩,.early 3 9 0 7 5 84),
    (⟨none,none,some 23,some 23,some 67⟩,.early 3 9 0 7 5 84)])))
  (.fork .l 27
  (.leaf [(⟨none,none,some 24,some 23,some 43⟩,.stop 5 2 22 (-6))])
  (.leaf [(⟨none,none,some 27,some 23,some 43⟩,.stop 5 2 26 (-6)),
    (⟨none,none,some 27,some 23,some 46⟩,.early 5 2 30 5 2 0),
    (⟨none,none,some 27,some 23,some 52⟩,.early 5 2 32 5 2 0)])))
  (.fork .m 46
  (.fork .m 43
  (.leaf [(⟨none,none,some 23,some 30,some 7⟩,.early 7 2 24 7 2 4)])
  (.fork .m 45
  (.leaf [(⟨none,none,some 23,some 43,some 27⟩,.stop 5 2 26 (-6)),
    (⟨none,none,some 23,some 43,some 44⟩,.drift 5 2 17 false 7 0),
    (⟨none,none,some 23,some 43,some 47⟩,.early 5 2 14 5 2 8),
    (⟨none,none,some 23,some 43,some 50⟩,.drift 5 2 17 false 5 1),
    (⟨none,none,some 23,some 43,some 24⟩,.stop 5 2 22 (-6)),
    (⟨none,none,some 23,some 43,some 53⟩,.stop 5 2 22 (-6)),
    (⟨none,none,some 23,some 43,some 59⟩,.stop 5 2 20 (-6)),
    (⟨none,none,some 23,some 43,some 15⟩,.stop 5 2 21 (-5)),
    (⟨none,none,some 23,some 43,some 60⟩,.stop 5 2 20 (-6)),
    (⟨none,none,some 23,some 43,some 69⟩,.stop 5 2 23 (-5)),
    (⟨none,none,some 23,some 43,some 71⟩,.stop 5 2 16 (-6)),
    (⟨none,none,some 23,some 43,some 72⟩,.stop 5 2 16 (-6))])
  (.leaf [(⟨none,none,some 23,some 45,some 33⟩,.stop 5 2 20 1),
    (⟨none,none,some 23,some 45,some 53⟩,.stop 5 2 32 4),
    (⟨none,none,some 23,some 45,some 56⟩,.stop 5 2 26 (-7)),
    (⟨none,none,some 23,some 45,some 7⟩,.stop 5 2 40 4),
    (⟨none,none,some 23,some 45,some 15⟩,.stop 5 2 30 4),
    (⟨none,none,some 23,some 45,some 16⟩,.stop 5 2 41 5),
    (⟨none,none,some 23,some 45,some 19⟩,.stop 5 2 20 3),
    (⟨none,none,some 23,some 45,some 20⟩,.stop 5 2 26 3),
    (⟨none,none,some 23,some 45,some 37⟩,.stop 5 2 19 4),
    (⟨none,none,some 23,some 45,some 54⟩,.stop 7 5 51 (-15)),
    (⟨none,none,some 23,some 45,some 69⟩,.drift 5 2 15 false 1 0),
    (⟨none,none,some 23,some 45,some 71⟩,.stop 5 2 23 3),
    (⟨none,none,some 23,some 45,some 72⟩,.stop 5 2 23 (-4))])))
  (.fork .m 52
  (.fork .m 48
  (.leaf [(⟨none,none,some 23,some 46,some 27⟩,.early 5 2 30 5 2 0),
    (⟨none,none,some 23,some 46,some 32⟩,.early 5 2 51 8 2 0),
    (⟨none,none,some 23,some 46,some 44⟩,.drift 5 2 13 false 6 1),
    (⟨none,none,some 23,some 46,some 47⟩,.drift 5 2 13 false 5 1),
    (⟨none,none,some 23,some 46,some 49⟩,.drift 5 2 13 false 4 1),
    (⟨none,none,some 23,some 46,some 50⟩,.drift 5 2 13 false 4 1),
    (⟨none,none,some 23,some 46,some 24⟩,.early 5 2 18 5 2 0),
    (⟨none,none,some 23,some 46,some 33⟩,.stop 5 2 20 1),
    (⟨none,none,some 23,some 46,some 56⟩,.early 5 4 61 5 5 0),
    (⟨none,none,some 23,some 46,some 58⟩,.drift 5 2 0 false 33 6),
    (⟨none,none,some 23,some 46,some 59⟩,.early 5 2 16 5 2 0),
    (⟨none,none,some 23,some 46,some 16⟩,.early 5 2 47 4 4 0),
    (⟨none,none,some 23,some 46,some 19⟩,.stop 5 2 20 6),
    (⟨none,none,some 23,some 46,some 20⟩,.stop 5 2 26 6),
    (⟨none,none,some 23,some 46,some 37⟩,.stop 5 2 19 7),
    (⟨none,none,some 23,some 46,some 54⟩,.early 5 2 17 6 2 0),
    (⟨none,none,some 23,some 46,some 67⟩,.drift 5 2 0 false 31 6),
    (⟨none,none,some 23,some 46,some 69⟩,.drift 5 2 15 false 1 0),
    (⟨none,none,some 23,some 46,some 71⟩,.early 5 2 17 4 2 0),
    (⟨none,none,some 23,some 46,some 7⟩,.early 5 2 79 5 3 0)])
  (.leaf [(⟨none,none,some 23,some 48,some 7⟩,.early 7 2 24 7 2 10)]))
  (.fork .m 58
  (.leaf [(⟨none,none,some 23,some 52,some 27⟩,.early 5 2 32 5 2 0),
    (⟨none,none,some 23,some 52,some 32⟩,.early 5 2 53 8 2 0),
    (⟨none,none,some 23,some 52,some 44⟩,.drift 5 2 13 false 8 0),
    (⟨none,none,some 23,some 52,some 47⟩,.drift 5 2 13 false 7 0),
    (⟨none,none,some 23,some 52,some 49⟩,.drift 5 2 13 false 11 0),
    (⟨none,none,some 23,some 52,some 50⟩,.drift 5 2 13 false 6 0),
    (⟨none,none,some 23,some 52,some 24⟩,.early 5 2 20 5 2 0),
    (⟨none,none,some 23,some 52,some 33⟩,.stop 5 2 22 1),
    (⟨none,none,some 23,some 52,some 56⟩,.early 5 4 63 5 5 0),
    (⟨none,none,some 23,some 52,some 58⟩,.drift 5 2 0 false 35 6),
    (⟨none,none,some 23,some 52,some 59⟩,.early 5 2 18 5 2 0),
    (⟨none,none,some 23,some 52,some 16⟩,.early 5 2 49 4 4 0),
    (⟨none,none,some 23,some 52,some 19⟩,.stop 5 2 22 6),
    (⟨none,none,some 23,some 52,some 20⟩,.stop 5 2 28 6),
    (⟨none,none,some 23,some 52,some 37⟩,.stop 5 2 21 7),
    (⟨none,none,some 23,some 52,some 54⟩,.early 5 2 19 6 2 0),
    (⟨none,none,some 23,some 52,some 67⟩,.drift 5 2 0 false 33 6),
    (⟨none,none,some 23,some 52,some 69⟩,.drift 5 2 17 false 1 0),
    (⟨none,none,some 23,some 52,some 71⟩,.early 5 2 19 4 2 0),
    (⟨none,none,some 23,some 52,some 7⟩,.early 5 2 87 5 3 0)])
  (.leaf [(⟨none,none,some 23,some 58,some 32⟩,.early 7 2 51 7 3 0),
    (⟨none,none,some 23,some 58,some 50⟩,.early 7 2 41 7 3 0),
    (⟨none,none,some 23,some 58,some 44⟩,.early 7 2 43 7 3 0)])))))

theorem fastSet00p1OK : test .fast fastSet00p1=true := by decide +kernel

def fastSet00p2 : Tree :=
  (.fork .l 53
  (.fork .l 44
  (.fork .l 32
  (.leaf [(⟨none,none,some 30,some 23,some 70⟩,.drift 7 2 31 false 1 0),
    (⟨none,none,some 30,some 23,some 33⟩,.stop 7 2 36 1),
    (⟨none,none,some 30,some 23,some 58⟩,.early 7 2 53 7 3 0),
    (⟨none,none,some 30,some 23,some 16⟩,.early 7 2 71 6 4 0),
    (⟨none,none,some 30,some 23,some 19⟩,.stop 7 2 36 8),
    (⟨none,none,some 30,some 23,some 20⟩,.stop 7 2 42 8),
    (⟨none,none,some 30,some 23,some 37⟩,.stop 7 2 35 9),
    (⟨none,none,some 30,some 23,some 54⟩,.early 7 2 33 8 2 0),
    (⟨none,none,some 30,some 23,some 67⟩,.early 7 2 51 7 3 0),
    (⟨none,none,some 30,some 23,some 4⟩,.early 7 2 73 7 3 0)])
  (.fork .l 33
  (.leaf [(⟨none,none,some 32,some 23,some 46⟩,.early 5 2 49 8 2 0),
    (⟨none,none,some 32,some 23,some 52⟩,.early 5 2 51 8 2 0),
    (⟨none,none,some 32,some 23,some 70⟩,.drift 7 2 29 false 1 0),
    (⟨none,none,some 32,some 23,some 4⟩,.early 7 2 71 7 3 0),
    (⟨none,none,some 32,some 23,some 33⟩,.stop 7 2 34 1),
    (⟨none,none,some 32,some 23,some 58⟩,.early 7 2 51 7 3 0),
    (⟨none,none,some 32,some 23,some 16⟩,.early 7 2 69 6 4 0),
    (⟨none,none,some 32,some 23,some 19⟩,.stop 7 2 34 8),
    (⟨none,none,some 32,some 23,some 20⟩,.stop 7 2 40 8),
    (⟨none,none,some 32,some 23,some 37⟩,.stop 7 2 33 9),
    (⟨none,none,some 32,some 23,some 54⟩,.early 7 2 31 8 2 0),
    (⟨none,none,some 32,some 23,some 67⟩,.early 7 2 49 7 3 0)])
  (.leaf [(⟨none,none,some 33,some 23,some 45⟩,.stop 5 2 20 1),
    (⟨none,none,some 33,some 23,some 46⟩,.stop 5 2 20 1),
    (⟨none,none,some 33,some 23,some 52⟩,.stop 5 2 22 1)])))
  (.fork .l 49
  (.fork .l 47
  (.leaf [(⟨none,none,some 44,some 23,some 43⟩,.drift 5 2 17 false 7 0),
    (⟨none,none,some 44,some 23,some 46⟩,.drift 5 2 15 false 6 1),
    (⟨none,none,some 44,some 23,some 52⟩,.drift 5 2 15 false 8 0),
    (⟨none,none,some 44,some 23,some 70⟩,.drift 7 2 21 false 1 0),
    (⟨none,none,some 44,some 23,some 4⟩,.early 7 2 63 7 3 0),
    (⟨none,none,some 44,some 23,some 33⟩,.stop 7 2 26 1),
    (⟨none,none,some 44,some 23,some 58⟩,.early 7 2 43 7 3 0),
    (⟨none,none,some 44,some 23,some 16⟩,.early 7 2 61 6 4 0),
    (⟨none,none,some 44,some 23,some 19⟩,.stop 7 2 26 8),
    (⟨none,none,some 44,some 23,some 20⟩,.stop 7 2 32 8),
    (⟨none,none,some 44,some 23,some 37⟩,.stop 7 2 25 9),
    (⟨none,none,some 44,some 23,some 54⟩,.early 7 2 23 8 2 0),
    (⟨none,none,some 44,some 23,some 67⟩,.early 7 2 41 7 3 0)])
  (.leaf [(⟨none,none,some 47,some 23,some 43⟩,.early 5 2 14 5 2 8),
    (⟨none,none,some 47,some 23,some 45⟩,.early 5 2 21 5 2 15),
    (⟨none,none,some 47,some 23,some 46⟩,.drift 5 2 15 false 5 1),
    (⟨none,none,some 47,some 23,some 52⟩,.drift 5 2 15 false 7 0),
    (⟨none,none,some 47,some 23,some 70⟩,.stop 7 2 43 7),
    (⟨none,none,some 47,some 23,some 3⟩,.stop 7 2 48 6)]))
  (.fork .l 50
  (.leaf [(⟨none,none,some 49,some 23,some 70⟩,.drift 7 2 19 false 1 0),
    (⟨none,none,some 49,some 23,some 33⟩,.stop 7 2 24 1),
    (⟨none,none,some 49,some 23,some 7⟩,.stop 7 2 44 6),
    (⟨none,none,some 49,some 23,some 16⟩,.stop 7 2 45 7),
    (⟨none,none,some 49,some 23,some 19⟩,.stop 7 2 24 3),
    (⟨none,none,some 49,some 23,some 20⟩,.stop 7 2 30 3),
    (⟨none,none,some 49,some 23,some 37⟩,.stop 7 2 23 4)])
  (.leaf [(⟨none,none,some 50,some 23,some 43⟩,.drift 5 2 17 false 5 1),
    (⟨none,none,some 50,some 23,some 45⟩,.drift 5 2 15 false 4 0),
    (⟨none,none,some 50,some 23,some 46⟩,.drift 5 2 15 false 4 0),
    (⟨none,none,some 50,some 23,some 52⟩,.drift 5 2 15 false 6 0),
    (⟨none,none,some 50,some 23,some 70⟩,.drift 7 2 19 false 1 0),
    (⟨none,none,some 50,some 23,some 4⟩,.early 7 2 61 7 3 0),
    (⟨none,none,some 50,some 23,some 33⟩,.stop 7 2 24 1),
    (⟨none,none,some 50,some 23,some 58⟩,.early 7 2 41 7 3 0),
    (⟨none,none,some 50,some 23,some 16⟩,.early 7 2 59 6 4 0),
    (⟨none,none,some 50,some 23,some 19⟩,.stop 7 2 24 8),
    (⟨none,none,some 50,some 23,some 20⟩,.stop 7 2 30 8),
    (⟨none,none,some 50,some 23,some 37⟩,.stop 7 2 23 9),
    (⟨none,none,some 50,some 23,some 54⟩,.early 7 2 21 8 2 0),
    (⟨none,none,some 50,some 23,some 67⟩,.drift 7 2 0 false 39 8)]))))
  (.fork .l 60
  (.fork .l 58
  (.leaf [(⟨none,none,some 53,some 23,some 43⟩,.stop 5 2 22 (-6))])
  (.fork .l 59
  (.leaf [(⟨none,none,some 58,some 23,some 46⟩,.drift 5 2 0 false 33 6),
    (⟨none,none,some 58,some 23,some 52⟩,.drift 5 2 0 false 35 6),
    (⟨none,none,some 58,some 23,some 33⟩,.stop 7 2 40 1)])
  (.leaf [(⟨none,none,some 59,some 23,some 43⟩,.stop 5 2 20 (-6))])))
  (.fork .l 71
  (.fork .l 69
  (.leaf [(⟨none,none,some 60,some 23,some 43⟩,.stop 5 2 20 (-6))])
  (.leaf [(⟨none,none,some 69,some 23,some 43⟩,.stop 5 2 23 (-5)),
    (⟨none,none,some 69,some 23,some 45⟩,.drift 5 2 15 false 2 0),
    (⟨none,none,some 69,some 23,some 46⟩,.drift 5 2 15 false 2 0),
    (⟨none,none,some 69,some 23,some 52⟩,.drift 5 2 15 false 13 0)]))
  (.fork .l 72
  (.leaf [(⟨none,none,some 71,some 23,some 43⟩,.stop 5 2 16 (-6)),
    (⟨none,none,some 71,some 23,some 45⟩,.stop 5 2 23 3),
    (⟨none,none,some 71,some 23,some 46⟩,.early 5 2 17 4 2 0),
    (⟨none,none,some 71,some 23,some 52⟩,.early 5 2 19 4 2 0)])
  (.leaf [(⟨none,none,some 72,some 23,some 43⟩,.stop 5 2 16 (-6)),
    (⟨none,none,some 72,some 23,some 45⟩,.stop 5 2 23 (-4))])))))

theorem fastSet00p2OK : test .fast fastSet00p2=true := by decide +kernel

def fastSet00p3 : Tree :=
  (.both (.leaf [(⟨none,some 71,none,none,some 0⟩,.stop 3 2 6 (-4)),
    (⟨none,some 71,none,none,some 1⟩,.stop 3 2 7 (-3)),
    (⟨none,some 71,none,none,some 2⟩,.stop 3 2 7 (-3)),
    (⟨none,some 71,none,none,some 3⟩,.stop 3 2 13 (-9)),
    (⟨none,some 71,none,none,some 4⟩,.stop 3 2 13 (-9)),
    (⟨none,some 71,none,none,some 5⟩,.stop 3 2 11 (-3)),
    (⟨none,some 71,none,none,some 6⟩,.stop 3 2 11 (-3)),
    (⟨none,some 71,none,none,some 7⟩,.stop 3 2 31 (-7)),
    (⟨none,some 71,none,none,some 8⟩,.early 1 4 0 3 2 30),
    (⟨none,some 71,none,none,some 9⟩,.stop 3 2 28 2),
    (⟨none,some 71,none,none,some 10⟩,.early 1 4 0 3 2 22),
    (⟨none,some 71,none,none,some 11⟩,.stop 3 2 25 (-7)),
    (⟨none,some 71,none,none,some 12⟩,.early 1 4 0 3 2 24),
    (⟨none,some 71,none,none,some 13⟩,.stop 3 2 11 (-3)),
    (⟨none,some 71,none,none,some 14⟩,.stop 3 2 11 (-3)),
    (⟨none,some 71,none,none,some 15⟩,.stop 3 2 21 (-7)),
    (⟨none,some 71,none,none,some 16⟩,.stop 3 2 36 5),
    (⟨none,some 71,none,none,some 19⟩,.stop 3 2 11 (-5)),
    (⟨none,some 71,none,none,some 20⟩,.early 4 2 6 3 3 8),
    (⟨none,some 71,none,none,some 21⟩,.drift 3 2 0 false 17 4),
    (⟨none,some 71,none,none,some 23⟩,.early 3 2 8 3 2 6),
    (⟨none,some 71,none,none,some 24⟩,.stop 3 4 45 (-11)),
    (⟨none,some 71,none,none,some 26⟩,.early 3 4 7 2 5 3),
    (⟨none,some 71,none,none,some 28⟩,.early 1 5 0 3 3 32),
    (⟨none,some 71,none,none,some 29⟩,.stop 3 2 19 1),
    (⟨none,some 71,none,none,some 30⟩,.early 3 2 13 1 3 0),
    (⟨none,some 71,none,none,some 31⟩,.drift 3 2 20 true 3 1),
    (⟨none,some 71,none,none,some 33⟩,.drift 3 2 0 false 13 4),
    (⟨none,some 71,none,none,some 34⟩,.drift 3 2 0 false 13 4),
    (⟨none,some 71,none,none,some 35⟩,.stop 3 2 22 (-8)),
    (⟨none,some 71,none,none,some 37⟩,.early 2 4 0 3 3 24),
    (⟨none,some 71,none,none,some 39⟩,.stop 3 2 20 (-10)),
    (⟨none,some 71,none,none,some 41⟩,.early 3 2 7 3 2 5),
    (⟨none,some 71,none,none,some 42⟩,.stop 3 4 45 (-11)),
    (⟨none,some 71,none,none,some 48⟩,.stop 3 4 49 (-11)),
    (⟨none,some 71,none,none,some 51⟩,.stop 3 2 16 (-8)),
    (⟨none,some 71,none,none,some 53⟩,.stop 3 2 23 (-7)),
    (⟨none,some 71,none,none,some 54⟩,.stop 3 2 17 (-9)),
    (⟨none,some 71,none,none,some 55⟩,.stop 3 3 46 (-10)),
    (⟨none,some 71,none,none,some 57⟩,.drift 3 2 0 false 19 4),
    (⟨none,some 71,none,none,some 58⟩,.stop 3 3 35 (-9)),
    (⟨none,some 71,none,none,some 59⟩,.stop 3 4 41 (-11)),
    (⟨none,some 71,none,none,some 60⟩,.early 1 6 0 3 4 34),
    (⟨none,some 71,none,none,some 61⟩,.stop 3 2 23 (-7)),
    (⟨none,some 71,none,none,some 62⟩,.stop 3 2 17 (-9)),
    (⟨none,some 71,none,none,some 63⟩,.stop 3 2 25 (-7)),
    (⟨none,some 71,none,none,some 64⟩,.early 1 4 0 3 2 24),
    (⟨none,some 71,none,none,some 66⟩,.early 3 2 13 2 4 0),
    (⟨none,some 71,none,none,some 67⟩,.stop 3 3 31 (-9)),
    (⟨none,some 71,none,none,some 68⟩,.early 3 3 76 5 2 0),
    (⟨none,some 71,none,none,some 69⟩,.stop 3 2 23 3),
    (⟨none,some 71,none,none,some 71⟩,.stop 3 2 14 (-8)),
    (⟨none,some 71,none,none,some 72⟩,.stop 3 2 14 (-8))]) (.fork .k 30
  (.fork .k 24
  (.leaf [(⟨none,some 2,none,some 23,some 30⟩,.stop 5 2 24 (-1)),
    (⟨none,some 2,none,some 23,some 32⟩,.stop 5 2 22 (-1)),
    (⟨none,some 2,none,some 23,some 33⟩,.stop 5 2 18 (-1)),
    (⟨none,some 2,none,some 23,some 41⟩,.stop 5 2 16 (-1)),
    (⟨none,some 2,none,some 23,some 42⟩,.stop 5 2 16 (-1)),
    (⟨none,some 2,none,some 23,some 48⟩,.stop 5 2 18 (-1)),
    (⟨none,some 2,none,some 23,some 49⟩,.stop 5 2 24 (-1))])
  (.fork .k 28
  (.leaf [(⟨none,some 24,none,some 23,some 7⟩,.early 5 2 24 3 3 35),
    (⟨none,some 24,none,some 23,some 8⟩,.early 3 4 69 3 5 41),
    (⟨none,some 24,none,some 23,some 22⟩,.early 5 2 37 3 3 44),
    (⟨none,some 24,none,some 23,some 25⟩,.drift 5 2 0 false 29 6),
    (⟨none,some 24,none,some 23,some 30⟩,.early 5 2 26 5 2 0),
    (⟨none,some 24,none,some 23,some 32⟩,.early 5 2 24 5 2 0),
    (⟨none,some 24,none,some 23,some 42⟩,.early 5 2 18 5 2 0),
    (⟨none,some 24,none,some 23,some 48⟩,.early 5 2 20 5 2 0),
    (⟨none,some 24,none,some 23,some 51⟩,.stop 5 2 22 (-6)),
    (⟨none,some 24,none,some 23,some 54⟩,.stop 3 4 65 (-12)),
    (⟨none,some 24,none,some 23,some 56⟩,.stop 3 4 63 (-12)),
    (⟨none,some 24,none,some 23,some 58⟩,.early 3 4 71 3 5 41),
    (⟨none,some 24,none,some 23,some 20⟩,.drift 5 2 6 false 100 0),
    (⟨none,some 24,none,some 23,some 29⟩,.drift 5 2 6 false 74 0),
    (⟨none,some 24,none,some 23,some 37⟩,.drift 5 2 6 false 72 0)])
  (.leaf [(⟨none,some 28,none,some 23,some 30⟩,.early 5 2 57 5 3 0),
    (⟨none,some 28,none,some 23,some 32⟩,.early 5 2 55 5 3 0),
    (⟨none,some 28,none,some 23,some 42⟩,.early 5 2 49 5 3 0),
    (⟨none,some 28,none,some 23,some 48⟩,.early 5 2 51 5 3 0)])))
  (.fork .k 32
  (.leaf [(⟨none,some 30,none,some 23,some 7⟩,.early 5 2 16 5 2 4),
    (⟨none,some 30,none,some 23,some 8⟩,.drift 5 2 25 false 2 0),
    (⟨none,some 30,none,some 23,some 25⟩,.drift 5 2 21 false 2 0),
    (⟨none,some 30,none,some 23,some 30⟩,.drift 5 2 23 false 2 0),
    (⟨none,some 30,none,some 23,some 32⟩,.drift 5 2 21 false 2 0),
    (⟨none,some 30,none,some 23,some 33⟩,.drift 5 2 17 false 2 0),
    (⟨none,some 30,none,some 23,some 41⟩,.drift 5 2 15 false 2 0),
    (⟨none,some 30,none,some 23,some 42⟩,.drift 5 2 15 false 2 0),
    (⟨none,some 30,none,some 23,some 48⟩,.drift 5 2 17 false 2 0),
    (⟨none,some 30,none,some 23,some 49⟩,.drift 5 2 22 false 2 0),
    (⟨none,some 30,none,some 23,some 51⟩,.drift 5 2 25 false 2 0),
    (⟨none,some 30,none,some 23,some 58⟩,.drift 5 2 27 false 2 0)])
  (.fork .k 46
  (.leaf [(⟨none,some 32,none,some 23,some 7⟩,.early 5 2 16 5 2 6)])
  (.leaf [(⟨none,some 46,none,some 23,some 7⟩,.early 5 2 16 5 2 8)])))))

theorem fastSet00p3OK : test .fast fastSet00p3=true := by decide +kernel

def fastSet00p4 : Tree :=
  (.fork .k 52
  (.fork .k 49
  (.leaf [(⟨none,some 47,none,some 23,some 42⟩,.drift 5 2 15 false 5 1),
    (⟨none,some 47,none,some 23,some 48⟩,.drift 5 2 15 false 7 0),
    (⟨none,some 47,none,some 23,some 51⟩,.early 5 2 14 5 2 8),
    (⟨none,some 47,none,some 23,some 33⟩,.stop 5 2 26 1)])
  (.fork .k 50
  (.leaf [(⟨none,some 49,none,some 23,some 4⟩,.drift 3 2 1 false 11 3),
    (⟨none,some 49,none,some 23,some 7⟩,.stop 3 2 36 2),
    (⟨none,some 49,none,some 23,some 20⟩,.stop 3 2 22 4),
    (⟨none,some 49,none,some 23,some 22⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 49,none,some 23,some 29⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 49,none,some 23,some 30⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 49,none,some 23,some 32⟩,.drift 5 2 21 false 6 0),
    (⟨none,some 49,none,some 23,some 33⟩,.stop 3 2 16 1),
    (⟨none,some 49,none,some 23,some 37⟩,.stop 3 2 15 5),
    (⟨none,some 49,none,some 23,some 41⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 49,none,some 23,some 42⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 49,none,some 23,some 48⟩,.drift 3 2 14 false 6 0),
    (⟨none,some 49,none,some 23,some 49⟩,.drift 3 2 12 false 6 1),
    (⟨none,some 49,none,some 23,some 51⟩,.drift 3 2 13 false 6 0),
    (⟨none,some 49,none,some 23,some 54⟩,.drift 3 2 0 false 13 4),
    (⟨none,some 49,none,some 23,some 56⟩,.stop 3 2 31 (-8))])
  (.leaf [(⟨none,some 50,none,some 23,some 4⟩,.early 4 2 1 3 2 12),
    (⟨none,some 50,none,some 23,some 7⟩,.early 4 2 11 3 2 44),
    (⟨none,some 50,none,some 23,some 20⟩,.stop 3 2 22 4),
    (⟨none,some 50,none,some 23,some 22⟩,.drift 3 2 9 false 8 1),
    (⟨none,some 50,none,some 23,some 29⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 50,none,some 23,some 30⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 50,none,some 23,some 32⟩,.early 3 2 39 6 2 0),
    (⟨none,some 50,none,some 23,some 33⟩,.stop 3 2 16 1),
    (⟨none,some 50,none,some 23,some 37⟩,.stop 3 2 15 5),
    (⟨none,some 50,none,some 23,some 41⟩,.drift 3 2 9 false 4 1),
    (⟨none,some 50,none,some 23,some 42⟩,.drift 3 2 9 false 4 1),
    (⟨none,some 50,none,some 23,some 48⟩,.drift 3 2 9 false 6 1),
    (⟨none,some 50,none,some 23,some 49⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 50,none,some 23,some 51⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 50,none,some 23,some 54⟩,.early 3 2 13 4 2 0),
    (⟨none,some 50,none,some 23,some 56⟩,.early 3 4 49 3 5 0),
    (⟨none,some 50,none,some 23,some 58⟩,.drift 3 2 0 false 25 4)])))
  (.fork .k 71
  (.fork .k 64
  (.leaf [(⟨none,some 52,none,some 23,some 7⟩,.early 3 7 28 3 7 6),
    (⟨none,some 52,none,some 23,some 20⟩,.early 3 3 17 5 2 0),
    (⟨none,some 52,none,some 23,some 22⟩,.stop 3 3 53 7),
    (⟨none,some 52,none,some 23,some 25⟩,.early 3 2 9 3 2 3),
    (⟨none,some 52,none,some 23,some 29⟩,.early 3 2 17 4 2 0),
    (⟨none,some 52,none,some 23,some 37⟩,.early 3 2 15 4 2 0),
    (⟨none,some 52,none,some 23,some 56⟩,.early 3 3 71 7 2 0)])
  (.leaf [(⟨none,some 64,none,some 23,some 2⟩,.early 2 6 0 3 5 48),
    (⟨none,some 64,none,some 23,some 10⟩,.early 2 6 0 3 5 40),
    (⟨none,some 64,none,some 23,some 12⟩,.early 2 6 0 3 5 42),
    (⟨none,some 64,none,some 23,some 25⟩,.stop 5 2 22 (-6)),
    (⟨none,some 64,none,some 23,some 26⟩,.early 2 6 0 3 5 48),
    (⟨none,some 64,none,some 23,some 28⟩,.early 2 6 0 3 5 46),
    (⟨none,some 64,none,some 23,some 30⟩,.early 5 2 45 5 3 0),
    (⟨none,some 64,none,some 23,some 32⟩,.early 5 2 43 5 3 0),
    (⟨none,some 64,none,some 23,some 35⟩,.early 2 6 0 3 5 46),
    (⟨none,some 64,none,some 23,some 39⟩,.early 2 6 0 3 5 42),
    (⟨none,some 64,none,some 23,some 42⟩,.drift 5 2 0 false 37 6),
    (⟨none,some 64,none,some 23,some 48⟩,.drift 5 2 0 false 39 6),
    (⟨none,some 64,none,some 23,some 49⟩,.stop 5 2 57 5),
    (⟨none,some 64,none,some 23,some 51⟩,.early 2 6 0 3 5 44),
    (⟨none,some 64,none,some 23,some 62⟩,.early 2 6 0 3 5 40),
    (⟨none,some 64,none,some 23,some 64⟩,.early 2 6 0 3 5 42),
    (⟨none,some 64,none,some 23,some 7⟩,.stop 5 4 52 4),
    (⟨none,some 64,none,some 23,some 20⟩,.stop 5 2 58 (-7)),
    (⟨none,some 64,none,some 23,some 29⟩,.stop 5 2 32 (-7)),
    (⟨none,some 64,none,some 23,some 37⟩,.stop 5 2 30 (-7)),
    (⟨none,some 64,none,some 23,some 18⟩,.early 5 9 0 3 11 58),
    (⟨none,some 64,none,some 23,some 8⟩,.early 2 12 0 3 11 72),
    (⟨none,some 64,none,some 23,some 58⟩,.early 2 12 0 3 11 74),
    (⟨none,some 64,none,some 23,some 65⟩,.early 5 9 0 3 11 60),
    (⟨none,some 64,none,some 23,some 41⟩,.early 6 8 0 3 11 62)]))
  (.fork .m 8
  (.leaf [(⟨none,some 71,none,some 7,some 17⟩,.early 5 2 16 5 2 4),
    (⟨none,some 71,none,some 7,some 18⟩,.early 5 2 16 3 3 31),
    (⟨none,some 71,none,some 7,some 22⟩,.early 5 2 24 3 3 37),
    (⟨none,some 71,none,some 7,some 32⟩,.early 1 6 0 5 2 40),
    (⟨none,some 71,none,some 7,some 47⟩,.stop 3 2 33 (-7)),
    (⟨none,some 71,none,some 7,some 49⟩,.drift 3 2 0 false 19 4),
    (⟨none,some 71,none,some 7,some 50⟩,.early 1 5 0 3 3 34)])
  (.leaf [(⟨none,some 71,none,some 8,some 17⟩,.early 5 2 27 4 2 0),
    (⟨none,some 71,none,some 8,some 47⟩,.early 1 4 0 3 2 32),
    (⟨none,some 71,none,some 8,some 49⟩,.stop 3 2 12 (-4)),
    (⟨none,some 71,none,some 8,some 22⟩,.stop 5 2 139 9)]))))

theorem fastSet00p4OK : test .fast fastSet00p4=true := by decide +kernel

def fastSet00p5 : Tree :=
  (.both (.fork .m 25
  (.fork .m 23
  (.leaf [(⟨none,some 71,none,some 22,some 18⟩,.drift 3 2 26 false 4 0),
    (⟨none,some 71,none,some 22,some 22⟩,.early 5 2 37 3 3 46),
    (⟨none,some 71,none,some 22,some 47⟩,.early 5 2 39 3 3 48),
    (⟨none,some 71,none,some 22,some 49⟩,.stop 3 2 16 (-4)),
    (⟨none,some 71,none,some 22,some 50⟩,.drift 3 3 31 false 7 0)])
  (.leaf [(⟨none,some 71,none,some 23,some 22⟩,.early 5 2 39 3 3 46),
    (⟨none,some 71,none,some 23,some 32⟩,.early 5 2 23 4 2 0),
    (⟨none,some 71,none,some 23,some 49⟩,.early 3 2 15 2 4 0)]))
  (.fork .m 43
  (.leaf [(⟨none,some 71,none,some 25,some 17⟩,.stop 5 2 29 3),
    (⟨none,some 71,none,some 25,some 18⟩,.early 5 2 29 6 2 0),
    (⟨none,some 71,none,some 25,some 22⟩,.drift 5 2 0 false 29 6),
    (⟨none,some 71,none,some 25,some 32⟩,.stop 5 2 28 (-6))])
  (.fork .m 58
  (.leaf [(⟨none,some 71,none,some 43,some 49⟩,.stop 3 2 16 (-8))])
  (.leaf [(⟨none,some 71,none,some 58,some 17⟩,.early 5 2 29 4 2 0),
    (⟨none,some 71,none,some 58,some 47⟩,.stop 3 3 39 (-9)),
    (⟨none,some 71,none,some 58,some 49⟩,.stop 3 2 14 (-4))])))) (.fork .k 32
  (.fork .k 28
  (.fork .k 24
  (.leaf [(⟨none,some 2,some 23,none,some 41⟩,.stop 7 2 20 (-1)),
    (⟨none,some 2,some 23,none,some 42⟩,.stop 7 2 20 (-1)),
    (⟨none,some 2,some 23,none,some 45⟩,.stop 7 2 28 (-1)),
    (⟨none,some 2,some 23,none,some 48⟩,.stop 7 2 22 (-1))])
  (.leaf [(⟨none,some 24,some 23,none,some 25⟩,.drift 7 2 0 false 37 8),
    (⟨none,some 24,some 23,none,some 42⟩,.early 7 2 22 7 2 0),
    (⟨none,some 24,some 23,none,some 48⟩,.early 7 2 24 7 2 0),
    (⟨none,some 24,some 23,none,some 51⟩,.early 3 5 41 7 2 34),
    (⟨none,some 24,some 23,none,some 54⟩,.stop 3 2 47 (-10)),
    (⟨none,some 24,some 23,none,some 56⟩,.stop 3 2 45 (-10))]))
  (.fork .k 30
  (.leaf [(⟨none,some 28,some 23,none,some 42⟩,.early 7 2 61 7 3 0),
    (⟨none,some 28,some 23,none,some 48⟩,.early 7 2 63 7 3 0)])
  (.leaf [(⟨none,some 30,some 23,none,some 5⟩,.drift 3 2 20 false 2 0),
    (⟨none,some 30,some 23,none,some 22⟩,.drift 3 2 19 false 2 0),
    (⟨none,some 30,some 23,none,some 25⟩,.drift 7 2 25 false 2 0),
    (⟨none,some 30,some 23,none,some 30⟩,.drift 3 2 16 false 2 0),
    (⟨none,some 30,some 23,none,some 41⟩,.drift 3 2 16 false 2 0),
    (⟨none,some 30,some 23,none,some 42⟩,.drift 3 2 16 false 2 0),
    (⟨none,some 30,some 23,none,some 45⟩,.drift 3 2 20 false 2 0),
    (⟨none,some 30,some 23,none,some 48⟩,.drift 3 2 18 false 2 0),
    (⟨none,some 30,some 23,none,some 51⟩,.drift 3 2 17 false 2 0),
    (⟨none,some 30,some 23,none,some 54⟩,.early 3 2 17 4 2 0),
    (⟨none,some 30,some 23,none,some 56⟩,.early 3 4 53 3 5 0),
    (⟨none,some 30,some 23,none,some 24⟩,.early 3 2 18 3 2 0),
    (⟨none,some 30,some 23,none,some 27⟩,.early 3 2 26 3 2 0),
    (⟨none,some 30,some 23,none,some 33⟩,.stop 3 2 20 1),
    (⟨none,some 30,some 23,none,some 59⟩,.early 3 2 16 3 2 0),
    (⟨none,some 30,some 23,none,some 58⟩,.drift 3 2 0 false 29 4)])))
  (.fork .k 46
  (.fork .k 45
  (.leaf [(⟨none,some 32,some 23,none,some 5⟩,.drift 3 2 10 false 11 0),
    (⟨none,some 32,some 23,none,some 22⟩,.drift 3 2 10 false 10 0),
    (⟨none,some 32,some 23,none,some 30⟩,.drift 3 2 10 false 7 0),
    (⟨none,some 32,some 23,none,some 33⟩,.stop 3 2 18 1),
    (⟨none,some 32,some 23,none,some 41⟩,.drift 3 2 10 false 6 0),
    (⟨none,some 32,some 23,none,some 42⟩,.early 3 2 29 6 2 0),
    (⟨none,some 32,some 23,none,some 45⟩,.drift 3 2 10 false 11 0),
    (⟨none,some 32,some 23,none,some 48⟩,.early 3 2 31 6 2 0),
    (⟨none,some 32,some 23,none,some 54⟩,.early 3 2 15 4 2 0),
    (⟨none,some 32,some 23,none,some 56⟩,.early 3 4 51 3 5 0),
    (⟨none,some 32,some 23,none,some 58⟩,.drift 3 2 0 false 27 4),
    (⟨none,some 32,some 23,none,some 24⟩,.early 3 2 16 3 2 0),
    (⟨none,some 32,some 23,none,some 27⟩,.early 3 2 24 3 2 0),
    (⟨none,some 32,some 23,none,some 53⟩,.early 2 4 0 3 3 26),
    (⟨none,some 32,some 23,none,some 59⟩,.early 3 2 14 3 2 0)])
  (.leaf [(⟨none,some 45,some 23,none,some 5⟩,.drift 3 2 13 false 6 0),
    (⟨none,some 45,some 23,none,some 7⟩,.stop 3 2 36 2),
    (⟨none,some 45,some 23,none,some 22⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 45,some 23,none,some 25⟩,.drift 7 2 21 false 6 0),
    (⟨none,some 45,some 23,none,some 30⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 45,some 23,none,some 33⟩,.stop 3 2 16 1),
    (⟨none,some 45,some 23,none,some 41⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 45,some 23,none,some 42⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 45,some 23,none,some 45⟩,.drift 3 2 12 false 6 1),
    (⟨none,some 45,some 23,none,some 48⟩,.drift 3 2 14 false 6 0),
    (⟨none,some 45,some 23,none,some 51⟩,.drift 3 2 13 false 6 0),
    (⟨none,some 45,some 23,none,some 54⟩,.drift 3 2 0 false 13 4),
    (⟨none,some 45,some 23,none,some 56⟩,.stop 3 2 31 (-8)),
    (⟨none,some 45,some 23,none,some 53⟩,.stop 3 2 28 2)]))
  (.fork .k 47
  (.leaf [(⟨none,some 46,some 23,none,some 5⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 46,some 23,none,some 22⟩,.drift 3 2 9 false 8 1),
    (⟨none,some 46,some 23,none,some 30⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 46,some 23,none,some 33⟩,.stop 3 2 16 1),
    (⟨none,some 46,some 23,none,some 41⟩,.drift 3 2 9 false 4 1),
    (⟨none,some 46,some 23,none,some 42⟩,.drift 3 2 9 false 4 1),
    (⟨none,some 46,some 23,none,some 45⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 46,some 23,none,some 48⟩,.drift 3 2 9 false 6 1),
    (⟨none,some 46,some 23,none,some 51⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 46,some 23,none,some 54⟩,.early 3 2 13 4 2 0),
    (⟨none,some 46,some 23,none,some 56⟩,.early 3 4 49 3 5 0),
    (⟨none,some 46,some 23,none,some 58⟩,.drift 3 2 0 false 25 4),
    (⟨none,some 46,some 23,none,some 24⟩,.early 3 2 14 3 2 0),
    (⟨none,some 46,some 23,none,some 27⟩,.early 3 2 22 3 2 0),
    (⟨none,some 46,some 23,none,some 53⟩,.early 2 4 0 3 3 24),
    (⟨none,some 46,some 23,none,some 59⟩,.early 3 2 12 3 2 0)])
  (.leaf [(⟨none,some 47,some 23,none,some 5⟩,.stop 3 2 13 (-3)),
    (⟨none,some 47,some 23,none,some 7⟩,.stop 3 2 33 (-7)),
    (⟨none,some 47,some 23,none,some 8⟩,.early 1 4 0 3 2 32),
    (⟨none,some 47,some 23,none,some 33⟩,.stop 3 3 51 1),
    (⟨none,some 47,some 23,none,some 41⟩,.early 3 2 9 3 2 5),
    (⟨none,some 47,some 23,none,some 45⟩,.early 3 2 17 2 4 0),
    (⟨none,some 47,some 23,none,some 54⟩,.early 1 5 0 3 3 36),
    (⟨none,some 47,some 23,none,some 58⟩,.stop 3 3 39 (-9)),
    (⟨none,some 47,some 23,none,some 24⟩,.stop 3 4 49 (-11)),
    (⟨none,some 47,some 23,none,some 53⟩,.stop 3 2 25 (-7)),
    (⟨none,some 47,some 23,none,some 59⟩,.stop 3 4 45 (-11)),
    (⟨none,some 47,some 23,none,some 60⟩,.early 1 6 0 3 4 36)])))))

theorem fastSet00p5OK : test .fast fastSet00p5=true := by decide +kernel

def fastSet00p6 : Tree :=
  (.both (.fork .l 25
  (.fork .l 23
  (.fork .l 8
  (.fork .l 7
  (.leaf [(⟨none,some 71,some 5,none,some 46⟩,.early 3 4 8 2 5 2),
    (⟨none,some 71,some 5,none,some 52⟩,.early 3 4 10 2 5 2),
    (⟨none,some 71,some 5,none,some 18⟩,.drift 3 4 31 false 4 0)])
  (.leaf [(⟨none,some 71,some 7,none,some 32⟩,.early 1 7 0 3 5 52),
    (⟨none,some 71,some 7,none,some 45⟩,.drift 3 2 0 false 19 4),
    (⟨none,some 71,some 7,none,some 46⟩,.early 1 5 0 3 3 34),
    (⟨none,some 71,some 7,none,some 52⟩,.early 1 5 0 3 3 36)]))
  (.fork .l 22
  (.leaf [(⟨none,some 71,some 8,none,some 45⟩,.stop 3 2 12 (-4))])
  (.leaf [(⟨none,some 71,some 22,none,some 17⟩,.drift 3 2 18 false 4 0),
    (⟨none,some 71,some 22,none,some 18⟩,.drift 3 4 30 false 4 0),
    (⟨none,some 71,some 22,none,some 45⟩,.stop 3 2 16 (-4)),
    (⟨none,some 71,some 22,none,some 46⟩,.drift 3 3 31 false 7 0),
    (⟨none,some 71,some 22,none,some 52⟩,.drift 3 3 33 false 9 0)])))
  (.fork .k 71
  (.fork .k 64
  (.leaf [(⟨none,some 52,some 23,none,some 42⟩,.drift 7 2 19 false 6 1),
    (⟨none,some 52,some 23,none,some 48⟩,.drift 7 2 19 false 8 0),
    (⟨none,some 52,some 23,none,some 51⟩,.drift 7 2 21 false 7 0),
    (⟨none,some 52,some 23,none,some 33⟩,.stop 7 2 31 1)])
  (.leaf [(⟨none,some 64,some 23,none,some 2⟩,.early 2 8 0 3 7 56),
    (⟨none,some 64,some 23,none,some 4⟩,.early 2 8 0 3 7 54),
    (⟨none,some 64,some 23,none,some 10⟩,.early 2 8 0 3 7 44),
    (⟨none,some 64,some 23,none,some 12⟩,.early 2 8 0 3 7 46),
    (⟨none,some 64,some 23,none,some 25⟩,.stop 7 3 68 10),
    (⟨none,some 64,some 23,none,some 26⟩,.early 2 8 0 3 7 56),
    (⟨none,some 64,some 23,none,some 28⟩,.early 2 8 0 3 7 54),
    (⟨none,some 64,some 23,none,some 35⟩,.early 2 8 0 3 7 54),
    (⟨none,some 64,some 23,none,some 39⟩,.early 2 8 0 3 7 46),
    (⟨none,some 64,some 23,none,some 42⟩,.early 7 2 45 7 3 0),
    (⟨none,some 64,some 23,none,some 48⟩,.early 7 2 47 7 3 0),
    (⟨none,some 64,some 23,none,some 51⟩,.early 2 8 0 3 7 48),
    (⟨none,some 64,some 23,none,some 62⟩,.early 2 8 0 3 7 44),
    (⟨none,some 64,some 23,none,some 64⟩,.early 2 8 0 3 7 46),
    (⟨none,some 64,some 23,none,some 24⟩,.stop 7 3 66 10),
    (⟨none,some 64,some 23,none,some 53⟩,.stop 7 3 66 10),
    (⟨none,some 64,some 23,none,some 59⟩,.stop 7 3 64 10),
    (⟨none,some 64,some 23,none,some 55⟩,.stop 7 3 62 10)]))
  (.fork .l 24
  (.leaf [(⟨none,some 71,some 23,none,some 45⟩,.early 3 2 15 2 4 0)])
  (.leaf [(⟨none,some 71,some 24,none,some 45⟩,.early 3 5 43 7 2 32),
    (⟨none,some 71,some 24,none,some 46⟩,.stop 3 2 21 (-9)),
    (⟨none,some 71,some 24,none,some 52⟩,.early 1 5 0 3 3 38),
    (⟨none,some 71,some 24,none,some 17⟩,.early 3 2 18 3 2 0)]))))
  (.fork .l 53
  (.fork .l 30
  (.fork .l 27
  (.leaf [(⟨none,some 71,some 25,none,some 18⟩,.early 7 2 37 8 2 0),
    (⟨none,some 71,some 25,none,some 22⟩,.drift 7 2 0 false 37 8)])
  (.leaf [(⟨none,some 71,some 27,none,some 46⟩,.drift 3 2 21 true 5 0),
    (⟨none,some 71,some 27,none,some 18⟩,.early 3 4 31 3 3 8),
    (⟨none,some 71,some 27,none,some 17⟩,.early 3 2 26 3 2 0)]))
  (.fork .l 44
  (.leaf [(⟨none,some 71,some 30,none,some 45⟩,.drift 3 2 15 false 4 0),
    (⟨none,some 71,some 30,none,some 46⟩,.drift 3 4 27 false 4 0),
    (⟨none,some 71,some 30,none,some 52⟩,.drift 3 4 27 false 6 0),
    (⟨none,some 71,some 30,none,some 17⟩,.drift 3 2 16 false 4 0),
    (⟨none,some 71,some 30,none,some 18⟩,.drift 3 4 28 false 4 0)])
  (.leaf [(⟨none,some 71,some 44,none,some 45⟩,.stop 3 2 16 (-8))])))
  (.fork .l 59
  (.fork .l 58
  (.leaf [(⟨none,some 71,some 53,none,some 45⟩,.stop 3 2 25 (-7)),
    (⟨none,some 71,some 53,none,some 46⟩,.stop 3 2 21 (-9)),
    (⟨none,some 71,some 53,none,some 52⟩,.early 1 5 0 3 3 38)])
  (.leaf [(⟨none,some 71,some 58,none,some 45⟩,.stop 3 2 14 (-4)),
    (⟨none,some 71,some 58,none,some 17⟩,.drift 3 2 0 false 29 4)]))
  (.fork .l 60
  (.leaf [(⟨none,some 71,some 59,none,some 45⟩,.stop 3 2 23 (-7)),
    (⟨none,some 71,some 59,none,some 46⟩,.stop 3 2 17 (-9)),
    (⟨none,some 71,some 59,none,some 52⟩,.early 1 5 0 3 3 36),
    (⟨none,some 71,some 59,none,some 17⟩,.early 3 2 16 3 2 0)])
  (.leaf [(⟨none,some 71,some 60,none,some 32⟩,.stop 3 7 52 (-14)),
    (⟨none,some 71,some 60,none,some 45⟩,.stop 3 2 23 (-7)),
    (⟨none,some 71,some 60,none,some 46⟩,.stop 3 2 17 (-9))]))))) (.fork .l 23
  (.fork .l 22
  (.leaf [(⟨none,some 2,some 8,some 23,some 45⟩,.stop 7 2 30 (-1)),
    (⟨none,some 2,some 8,some 23,some 46⟩,.stop 7 2 30 (-1)),
    (⟨none,some 2,some 8,some 23,some 52⟩,.stop 7 2 32 (-1))])
  (.leaf [(⟨none,some 2,some 22,some 23,some 45⟩,.stop 5 2 21 (-1)),
    (⟨none,some 2,some 22,some 23,some 46⟩,.stop 5 2 21 (-1)),
    (⟨none,some 2,some 22,some 23,some 52⟩,.stop 5 2 23 (-1))]))
  (.fork .m 45
  (.leaf [(⟨none,some 2,some 23,some 43,some 30⟩,.stop 5 2 26 (-1)),
    (⟨none,some 2,some 23,some 43,some 32⟩,.stop 5 2 24 (-1)),
    (⟨none,some 2,some 23,some 43,some 33⟩,.stop 5 2 20 (-1)),
    (⟨none,some 2,some 23,some 43,some 49⟩,.stop 5 2 24 (-1))])
  (.fork .m 46
  (.leaf [(⟨none,some 2,some 23,some 45,some 8⟩,.stop 7 2 30 (-1)),
    (⟨none,some 2,some 23,some 45,some 22⟩,.stop 5 2 21 (-1)),
    (⟨none,some 2,some 23,some 45,some 27⟩,.stop 5 2 29 (-1)),
    (⟨none,some 2,some 23,some 45,some 30⟩,.stop 5 2 18 (-1)),
    (⟨none,some 2,some 23,some 45,some 32⟩,.stop 7 2 36 (-1)),
    (⟨none,some 2,some 23,some 45,some 44⟩,.stop 5 2 25 (-1)),
    (⟨none,some 2,some 23,some 45,some 47⟩,.stop 5 2 24 (-1)),
    (⟨none,some 2,some 23,some 45,some 49⟩,.stop 5 2 23 (-1)),
    (⟨none,some 2,some 23,some 45,some 50⟩,.stop 5 2 23 (-1))])
  (.leaf [(⟨none,some 2,some 23,some 46,some 8⟩,.stop 7 2 30 (-1)),
    (⟨none,some 2,some 23,some 46,some 22⟩,.stop 5 2 21 (-1)),
    (⟨none,some 2,some 23,some 46,some 30⟩,.stop 5 2 18 (-1))])))))

theorem fastSet00p6OK : test .fast fastSet00p6=true := by decide +kernel

def fastSet00p7 : Tree :=
  (.fork .l 30
  (.fork .m 43
  (.fork .l 22
  (.fork .l 8
  (.leaf [(⟨none,some 24,some 7,some 23,some 49⟩,.stop 7 2 29 (-5))])
  (.leaf [(⟨none,some 24,some 8,some 23,some 43⟩,.early 3 2 54 5 2 21),
    (⟨none,some 24,some 8,some 23,some 46⟩,.early 7 2 32 7 2 0),
    (⟨none,some 24,some 8,some 23,some 52⟩,.early 7 2 34 7 2 0),
    (⟨none,some 24,some 8,some 23,some 49⟩,.drift 5 2 33 false 152 0)]))
  (.fork .l 23
  (.leaf [(⟨none,some 24,some 22,some 23,some 46⟩,.early 5 2 49 11 3 0),
    (⟨none,some 24,some 22,some 23,some 49⟩,.stop 7 2 39 4),
    (⟨none,some 24,some 22,some 23,some 52⟩,.early 5 2 51 11 3 0)])
  (.leaf [(⟨none,some 24,some 23,some 23,some 45⟩,.drift 5 2 10 false 48 0),
    (⟨none,some 24,some 23,some 23,some 49⟩,.drift 5 2 10 false 48 0)])))
  (.fork .m 46
  (.fork .m 45
  (.leaf [(⟨none,some 24,some 23,some 43,some 8⟩,.early 3 2 56 5 2 21),
    (⟨none,some 24,some 23,some 43,some 30⟩,.early 5 2 28 5 2 0),
    (⟨none,some 24,some 23,some 43,some 32⟩,.early 5 2 26 5 2 0),
    (⟨none,some 24,some 23,some 43,some 58⟩,.early 3 2 60 5 2 23),
    (⟨none,some 24,some 23,some 43,some 45⟩,.drift 5 2 10 false 48 0)])
  (.leaf [(⟨none,some 24,some 23,some 45,some 30⟩,.drift 5 2 0 false 34 6),
    (⟨none,some 24,some 23,some 45,some 32⟩,.early 7 2 66 12 3 0),
    (⟨none,some 24,some 23,some 45,some 44⟩,.early 7 2 58 12 3 0),
    (⟨none,some 24,some 23,some 45,some 50⟩,.early 7 2 56 12 3 0),
    (⟨none,some 24,some 23,some 45,some 45⟩,.drift 5 2 10 false 48 1),
    (⟨none,some 24,some 23,some 45,some 47⟩,.drift 5 2 8 false 52 0),
    (⟨none,some 24,some 23,some 45,some 49⟩,.drift 5 2 120 false 46 0)]))
  (.fork .k 24
  (.leaf [(⟨none,some 2,some 23,some 52,some 8⟩,.stop 7 2 32 (-1)),
    (⟨none,some 2,some 23,some 52,some 22⟩,.stop 5 2 23 (-1)),
    (⟨none,some 2,some 23,some 52,some 30⟩,.stop 5 2 20 (-1))])
  (.fork .m 52
  (.leaf [(⟨none,some 24,some 23,some 46,some 8⟩,.early 7 2 32 7 2 0),
    (⟨none,some 24,some 23,some 46,some 22⟩,.early 5 2 49 11 3 0),
    (⟨none,some 24,some 23,some 46,some 45⟩,.early 5 2 48 10 3 0),
    (⟨none,some 24,some 23,some 46,some 60⟩,.early 3 7 12 5 2 57)])
  (.leaf [(⟨none,some 24,some 23,some 52,some 8⟩,.early 7 2 34 7 2 0),
    (⟨none,some 24,some 23,some 52,some 22⟩,.early 5 2 51 11 3 0),
    (⟨none,some 24,some 23,some 52,some 45⟩,.early 5 2 50 10 3 0),
    (⟨none,some 24,some 23,some 52,some 60⟩,.early 3 7 12 5 2 63)])))))
  (.fork .k 24
  (.fork .l 44
  (.fork .l 32
  (.leaf [(⟨none,some 2,some 30,some 23,some 43⟩,.stop 5 2 26 (-1)),
    (⟨none,some 2,some 30,some 23,some 45⟩,.stop 5 2 18 (-1)),
    (⟨none,some 2,some 30,some 23,some 46⟩,.stop 5 2 18 (-1)),
    (⟨none,some 2,some 30,some 23,some 52⟩,.stop 5 2 20 (-1))])
  (.leaf [(⟨none,some 2,some 32,some 23,some 43⟩,.stop 5 2 24 (-1))]))
  (.fork .l 49
  (.leaf [(⟨none,some 2,some 44,some 23,some 8⟩,.early 7 2 79 7 3 0)])
  (.fork .l 50
  (.leaf [(⟨none,some 2,some 49,some 23,some 43⟩,.stop 5 2 28 (-1)),
    (⟨none,some 2,some 49,some 23,some 45⟩,.stop 5 2 22 (-1)),
    (⟨none,some 2,some 49,some 23,some 46⟩,.stop 5 2 22 (-1)),
    (⟨none,some 2,some 49,some 23,some 52⟩,.stop 5 2 24 (-1))])
  (.leaf [(⟨none,some 2,some 50,some 23,some 8⟩,.early 7 2 77 7 3 0)]))))
  (.fork .l 44
  (.fork .l 32
  (.leaf [(⟨none,some 24,some 30,some 23,some 43⟩,.early 5 2 28 5 2 0),
    (⟨none,some 24,some 30,some 23,some 45⟩,.drift 5 2 0 false 34 6),
    (⟨none,some 24,some 30,some 23,some 49⟩,.early 7 2 68 12 3 0)])
  (.leaf [(⟨none,some 24,some 32,some 23,some 43⟩,.early 5 2 26 5 2 0),
    (⟨none,some 24,some 32,some 23,some 45⟩,.early 5 2 75 7 3 0),
    (⟨none,some 24,some 32,some 23,some 49⟩,.early 7 2 66 12 3 0)]))
  (.fork .l 47
  (.leaf [(⟨none,some 24,some 44,some 23,some 45⟩,.stop 7 2 57 (-3)),
    (⟨none,some 24,some 44,some 23,some 49⟩,.early 7 2 58 12 3 0)])
  (.leaf [(⟨none,some 24,some 47,some 23,some 49⟩,.drift 5 2 8 false 50 0)])))))

theorem fastSet00p7OK : test .fast fastSet00p7=true := by decide +kernel

def fastSet00 : Tree := (.both (.both (.both fastSet00p0 fastSet00p1) (.both fastSet00p2 fastSet00p3)) (.both (.both fastSet00p4 fastSet00p5) (.both fastSet00p6 fastSet00p7)))

theorem fastSet00OK : test .fast fastSet00=true :=
  (combine (combine (combine fastSet00p0OK fastSet00p1OK) (combine fastSet00p2OK fastSet00p3OK)) (combine (combine fastSet00p4OK fastSet00p5OK) (combine fastSet00p6OK fastSet00p7OK)))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.fastSet00p0OK
#print axioms Goldbach18.Tree65.fastSet00p1OK
#print axioms Goldbach18.Tree65.fastSet00p2OK
#print axioms Goldbach18.Tree65.fastSet00p3OK
#print axioms Goldbach18.Tree65.fastSet00p4OK
#print axioms Goldbach18.Tree65.fastSet00p5OK
#print axioms Goldbach18.Tree65.fastSet00p6OK
#print axioms Goldbach18.Tree65.fastSet00p7OK
#print axioms Goldbach18.Tree65.fastSet00OK
