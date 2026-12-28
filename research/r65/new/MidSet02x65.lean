import Tree65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 RMask64

def midSet02p0 : Tree :=
  (.fork .m 30
  (.fork .k 49
  (.fork .l 27
  (.fork .m 25
  (.leaf [(⟨none,some 47,some 23,some 23,some 29⟩,.drift 3 2 16 false 11 0),
    (⟨none,some 47,some 23,some 23,some 43⟩,.drift 3 2 4 true 20 1),
    (⟨none,some 47,some 23,some 23,some 49⟩,.drift 5 2 16 false 9 0),
    (⟨none,some 47,some 23,some 23,some 67⟩,.drift 3 2 18 false 7 0)])
  (.leaf [(⟨none,some 47,some 23,some 25,some 52⟩,.drift 3 2 4 true 27 1),
    (⟨none,some 47,some 23,some 25,some 44⟩,.drift 5 2 25 true 44 0)]))
  (.fork .l 30
  (.leaf [(⟨none,some 47,some 27,some 23,some 7⟩,.stop 5 2 44 (-7)),
    (⟨none,some 47,some 27,some 23,some 15⟩,.stop 5 2 44 (-7)),
    (⟨none,some 47,some 27,some 23,some 19⟩,.stop 3 2 34 (-8)),
    (⟨none,some 47,some 27,some 23,some 36⟩,.stop 3 2 28 (-6)),
    (⟨none,some 47,some 27,some 23,some 37⟩,.stop 3 2 19 (-5)),
    (⟨none,some 47,some 27,some 23,some 38⟩,.stop 3 2 26 (-6)),
    (⟨none,some 47,some 27,some 23,some 49⟩,.drift 5 2 13 false 16 0),
    (⟨none,some 47,some 27,some 23,some 66⟩,.stop 5 2 42 (-7)),
    (⟨none,some 47,some 27,some 23,some 67⟩,.early 3 2 18 3 2 4),
    (⟨none,some 47,some 27,some 23,some 68⟩,.stop 3 2 21 (-5))])
  (.fork .l 51
  (.leaf [(⟨none,some 47,some 30,some 23,some 5⟩,.drift 3 2 20 false 3 0),
    (⟨none,some 47,some 30,some 23,some 6⟩,.drift 3 2 20 false 3 0),
    (⟨none,some 47,some 30,some 23,some 19⟩,.drift 3 2 17 false 3 0),
    (⟨none,some 47,some 30,some 23,some 29⟩,.drift 3 2 16 false 3 0),
    (⟨none,some 47,some 30,some 23,some 30⟩,.drift 3 2 16 false 3 0),
    (⟨none,some 47,some 30,some 23,some 31⟩,.drift 3 2 16 false 3 0),
    (⟨none,some 47,some 30,some 23,some 32⟩,.drift 5 2 17 false 3 0),
    (⟨none,some 47,some 30,some 23,some 41⟩,.drift 3 2 16 false 3 1),
    (⟨none,some 47,some 30,some 23,some 43⟩,.drift 3 2 26 false 3 1),
    (⟨none,some 47,some 30,some 23,some 44⟩,.drift 3 2 5 false 21 1),
    (⟨none,some 47,some 30,some 23,some 45⟩,.drift 5 2 15 false 3 0),
    (⟨none,some 47,some 30,some 23,some 46⟩,.drift 5 2 15 false 3 0),
    (⟨none,some 47,some 30,some 23,some 47⟩,.drift 3 2 16 false 3 0),
    (⟨none,some 47,some 30,some 23,some 49⟩,.drift 3 2 20 false 3 0),
    (⟨none,some 47,some 30,some 23,some 53⟩,.drift 3 2 22 false 3 0),
    (⟨none,some 47,some 30,some 23,some 60⟩,.stop 3 2 24 (-3)),
    (⟨none,some 47,some 30,some 23,some 67⟩,.drift 3 2 18 false 3 0)])
  (.leaf [(⟨none,some 47,some 51,some 23,some 5⟩,.stop 3 2 19 (-3)),
    (⟨none,some 47,some 51,some 23,some 6⟩,.stop 3 2 19 (-3)),
    (⟨none,some 47,some 51,some 23,some 11⟩,.stop 3 2 23 (-7)),
    (⟨none,some 47,some 51,some 23,some 13⟩,.stop 3 2 19 (-3)),
    (⟨none,some 47,some 51,some 23,some 19⟩,.early 3 2 14 3 2 4),
    (⟨none,some 47,some 51,some 23,some 29⟩,.drift 3 2 16 false 16 0),
    (⟨none,some 47,some 51,some 23,some 30⟩,.drift 3 2 16 false 9 0),
    (⟨none,some 47,some 51,some 23,some 31⟩,.drift 3 2 4 true 34 1),
    (⟨none,some 47,some 51,some 23,some 32⟩,.drift 5 2 16 false 9 0),
    (⟨none,some 47,some 51,some 23,some 34⟩,.drift 3 2 0 false 19 5),
    (⟨none,some 47,some 51,some 23,some 36⟩,.early 4 2 5 3 3 13),
    (⟨none,some 47,some 51,some 23,some 37⟩,.stop 5 2 30 (-5)),
    (⟨none,some 47,some 51,some 23,some 38⟩,.early 4 2 7 3 3 13),
    (⟨none,some 47,some 51,some 23,some 41⟩,.drift 3 2 4 true 25 1),
    (⟨none,some 47,some 51,some 23,some 43⟩,.drift 3 2 4 true 25 1),
    (⟨none,some 47,some 51,some 23,some 45⟩,.drift 5 2 15 false 14 1),
    (⟨none,some 47,some 51,some 23,some 46⟩,.drift 5 2 15 false 7 1),
    (⟨none,some 47,some 51,some 23,some 47⟩,.drift 3 2 4 true 28 1),
    (⟨none,some 47,some 51,some 23,some 49⟩,.drift 5 2 14 false 13 0),
    (⟨none,some 47,some 51,some 23,some 59⟩,.stop 3 2 21 (-7)),
    (⟨none,some 47,some 51,some 23,some 60⟩,.stop 3 2 21 (-7)),
    (⟨none,some 47,some 51,some 23,some 67⟩,.drift 3 2 18 false 11 0),
    (⟨none,some 47,some 51,some 23,some 68⟩,.early 2 4 0 3 3 32)]))))
  (.fork .l 8
  (.leaf [(⟨none,some 49,some 5,some 23,some 32⟩,.drift 3 2 16 false 6 0),
    (⟨none,some 49,some 5,some 23,some 45⟩,.drift 3 2 14 false 6 0),
    (⟨none,some 49,some 5,some 23,some 46⟩,.drift 3 2 14 false 6 0)])
  (.fork .l 22
  (.leaf [(⟨none,some 49,some 8,some 23,some 48⟩,.drift 3 2 2 false 11 2)])
  (.leaf [(⟨none,some 49,some 22,some 23,some 32⟩,.drift 3 2 15 false 6 0),
    (⟨none,some 49,some 22,some 23,some 45⟩,.drift 3 2 13 false 6 0),
    (⟨none,some 49,some 22,some 23,some 46⟩,.drift 3 2 13 false 6 0)]))))
  (.fork .m 45
  (.fork .m 41
  (.fork .m 32
  (.leaf [(⟨none,some 47,some 23,some 30,some 29⟩,.drift 3 2 16 false 11 1),
    (⟨none,some 47,some 23,some 30,some 33⟩,.stop 5 2 33 2),
    (⟨none,some 47,some 23,some 30,some 42⟩,.early 3 3 23 5 2 0),
    (⟨none,some 47,some 23,some 30,some 43⟩,.early 3 2 12 3 2 4),
    (⟨none,some 47,some 23,some 30,some 49⟩,.drift 3 2 17 false 6 1),
    (⟨none,some 47,some 23,some 30,some 50⟩,.early 3 3 21 5 2 0),
    (⟨none,some 47,some 23,some 30,some 51⟩,.early 3 2 10 3 2 4),
    (⟨none,some 47,some 23,some 30,some 67⟩,.drift 3 2 18 false 7 1)])
  (.leaf [(⟨none,some 47,some 23,some 32,some 29⟩,.drift 5 2 36 false 11 1),
    (⟨none,some 47,some 23,some 32,some 33⟩,.early 5 2 10 3 3 27),
    (⟨none,some 47,some 23,some 32,some 42⟩,.early 3 3 21 5 2 0),
    (⟨none,some 47,some 23,some 32,some 49⟩,.drift 3 2 14 false 6 0),
    (⟨none,some 47,some 23,some 32,some 50⟩,.early 3 3 19 5 2 0),
    (⟨none,some 47,some 23,some 32,some 67⟩,.drift 5 2 36 false 7 1)]))
  (.fork .m 43
  (.leaf [(⟨none,some 47,some 23,some 41,some 29⟩,.drift 3 2 16 false 11 2),
    (⟨none,some 47,some 23,some 41,some 33⟩,.stop 5 2 24 2),
    (⟨none,some 47,some 23,some 41,some 42⟩,.drift 5 2 13 false 7 1),
    (⟨none,some 47,some 23,some 41,some 43⟩,.drift 3 2 4 true 24 1),
    (⟨none,some 47,some 23,some 41,some 49⟩,.drift 3 2 16 false 11 2),
    (⟨none,some 47,some 23,some 41,some 50⟩,.drift 3 2 15 false 5 1),
    (⟨none,some 47,some 23,some 41,some 51⟩,.drift 3 2 4 true 21 1),
    (⟨none,some 47,some 23,some 41,some 67⟩,.drift 5 2 16 false 7 2)])
  (.leaf [(⟨none,some 47,some 23,some 43,some 29⟩,.drift 3 2 17 false 11 1),
    (⟨none,some 47,some 23,some 43,some 33⟩,.stop 5 2 30 2),
    (⟨none,some 47,some 23,some 43,some 42⟩,.drift 5 2 17 false 7 1),
    (⟨none,some 47,some 23,some 43,some 43⟩,.drift 3 2 4 true 24 1),
    (⟨none,some 47,some 23,some 43,some 49⟩,.drift 3 2 4 true 21 1),
    (⟨none,some 47,some 23,some 43,some 51⟩,.drift 3 2 4 true 21 1),
    (⟨none,some 47,some 23,some 43,some 67⟩,.drift 3 2 19 false 7 1)])))
  (.fork .m 52
  (.fork .m 46
  (.leaf [(⟨none,some 47,some 23,some 45,some 29⟩,.drift 5 2 13 false 11 1),
    (⟨none,some 47,some 23,some 45,some 42⟩,.drift 5 2 13 false 12 1),
    (⟨none,some 47,some 23,some 45,some 43⟩,.drift 5 2 13 false 12 2),
    (⟨none,some 47,some 23,some 45,some 44⟩,.drift 5 2 13 false 14 2),
    (⟨none,some 47,some 23,some 45,some 49⟩,.drift 3 2 13 false 10 1),
    (⟨none,some 47,some 23,some 45,some 50⟩,.drift 3 2 13 false 10 1),
    (⟨none,some 47,some 23,some 45,some 52⟩,.drift 5 2 13 false 12 1),
    (⟨none,some 47,some 23,some 45,some 67⟩,.drift 5 2 13 false 7 1)])
  (.leaf [(⟨none,some 47,some 23,some 46,some 29⟩,.drift 5 2 13 false 11 1),
    (⟨none,some 47,some 23,some 46,some 42⟩,.drift 5 2 13 false 6 1),
    (⟨none,some 47,some 23,some 46,some 43⟩,.early 3 2 12 3 2 6),
    (⟨none,some 47,some 23,some 46,some 44⟩,.drift 5 2 13 false 8 2),
    (⟨none,some 47,some 23,some 46,some 67⟩,.drift 5 2 13 false 7 1)]))
  (.fork .m 58
  (.leaf [(⟨none,some 47,some 23,some 52,some 29⟩,.drift 5 2 15 false 11 1),
    (⟨none,some 47,some 23,some 52,some 42⟩,.drift 5 2 13 false 8 0),
    (⟨none,some 47,some 23,some 52,some 43⟩,.early 3 2 14 3 2 6),
    (⟨none,some 47,some 23,some 52,some 44⟩,.drift 5 2 13 false 12 0),
    (⟨none,some 47,some 23,some 52,some 49⟩,.drift 5 2 13 false 15 0),
    (⟨none,some 47,some 23,some 52,some 67⟩,.drift 5 2 15 false 7 1)])
  (.leaf [(⟨none,some 47,some 23,some 58,some 67⟩,.early 3 2 29 2 4 0)])))))

theorem midSet02p0OK : test .mid midSet02p0=true := by decide +kernel

def midSet02p1 : Tree :=
  (.fork .m 46
  (.fork .m 43
  (.leaf [(⟨none,some 49,some 23,some 23,some 45⟩,.drift 3 2 13 false 6 0),
    (⟨none,some 49,some 23,some 23,some 47⟩,.drift 3 2 19 false 6 0)])
  (.leaf [(⟨none,some 49,some 23,some 43,some 6⟩,.early 3 2 21 3 2 19),
    (⟨none,some 49,some 23,some 43,some 19⟩,.early 3 2 18 3 2 16),
    (⟨none,some 49,some 23,some 43,some 29⟩,.early 3 2 17 3 2 15),
    (⟨none,some 49,some 23,some 43,some 30⟩,.early 3 2 17 3 2 15),
    (⟨none,some 49,some 23,some 43,some 31⟩,.early 3 2 17 3 2 15),
    (⟨none,some 49,some 23,some 43,some 33⟩,.stop 3 2 18 2),
    (⟨none,some 49,some 23,some 43,some 37⟩,.stop 3 2 17 1),
    (⟨none,some 49,some 23,some 43,some 41⟩,.early 3 2 16 3 2 14),
    (⟨none,some 49,some 23,some 43,some 42⟩,.early 3 2 16 3 2 14),
    (⟨none,some 49,some 23,some 43,some 43⟩,.early 3 2 16 3 2 14),
    (⟨none,some 49,some 23,some 43,some 44⟩,.early 3 2 18 3 2 16),
    (⟨none,some 49,some 23,some 43,some 45⟩,.early 3 2 21 3 2 19),
    (⟨none,some 49,some 23,some 43,some 47⟩,.early 3 2 27 3 2 25),
    (⟨none,some 49,some 23,some 43,some 49⟩,.early 3 2 16 3 2 14),
    (⟨none,some 49,some 23,some 43,some 51⟩,.early 5 2 21 5 2 19),
    (⟨none,some 49,some 23,some 43,some 52⟩,.early 5 2 21 5 2 19),
    (⟨none,some 49,some 23,some 43,some 67⟩,.early 3 2 19 3 2 17)]))
  (.fork .l 23
  (.leaf [(⟨none,some 49,some 22,some 48,some 0⟩,.stop 3 2 16 (-1)),
    (⟨none,some 49,some 22,some 48,some 1⟩,.stop 3 2 17 (-1)),
    (⟨none,some 49,some 22,some 48,some 2⟩,.stop 3 2 17 (-1)),
    (⟨none,some 49,some 22,some 48,some 3⟩,.stop 3 2 17 (-1)),
    (⟨none,some 49,some 22,some 48,some 4⟩,.stop 3 2 17 7),
    (⟨none,some 49,some 22,some 48,some 5⟩,.drift 3 2 12 false 10 0),
    (⟨none,some 49,some 22,some 48,some 6⟩,.drift 3 2 12 false 10 0),
    (⟨none,some 49,some 22,some 48,some 7⟩,.drift 3 2 12 false 10 0),
    (⟨none,some 49,some 22,some 48,some 8⟩,.drift 3 2 15 false 3 0),
    (⟨none,some 49,some 22,some 48,some 9⟩,.drift 3 2 12 false 13 0),
    (⟨none,some 49,some 22,some 48,some 10⟩,.drift 3 2 12 false 12 0),
    (⟨none,some 49,some 22,some 48,some 11⟩,.drift 3 2 0 false 32 4),
    (⟨none,some 49,some 22,some 48,some 12⟩,.drift 3 2 12 false 14 0),
    (⟨none,some 49,some 22,some 48,some 13⟩,.drift 3 2 12 false 10 0),
    (⟨none,some 49,some 22,some 48,some 14⟩,.drift 3 2 12 false 10 0),
    (⟨none,some 49,some 22,some 48,some 15⟩,.drift 3 2 12 false 10 0),
    (⟨none,some 49,some 22,some 48,some 16⟩,.drift 3 2 15 false 3 0),
    (⟨none,some 49,some 22,some 48,some 17⟩,.drift 3 2 12 false 7 0),
    (⟨none,some 49,some 22,some 48,some 18⟩,.drift 3 2 12 false 7 0),
    (⟨none,some 49,some 22,some 48,some 19⟩,.drift 3 2 12 false 7 0),
    (⟨none,some 49,some 22,some 48,some 21⟩,.drift 3 2 12 false 9 0),
    (⟨none,some 49,some 22,some 48,some 22⟩,.drift 3 2 12 false 9 0),
    (⟨none,some 49,some 22,some 48,some 23⟩,.drift 3 2 12 false 9 0),
    (⟨none,some 49,some 22,some 48,some 29⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 49,some 22,some 48,some 30⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 49,some 22,some 48,some 31⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 49,some 22,some 48,some 32⟩,.drift 3 2 12 false 12 0),
    (⟨none,some 49,some 22,some 48,some 33⟩,.stop 3 2 21 2),
    (⟨none,some 49,some 22,some 48,some 34⟩,.stop 3 2 21 2),
    (⟨none,some 49,some 22,some 48,some 35⟩,.stop 3 2 21 7),
    (⟨none,some 49,some 22,some 48,some 37⟩,.stop 3 2 20 1),
    (⟨none,some 49,some 22,some 48,some 40⟩,.early 5 2 45 7 3 0),
    (⟨none,some 49,some 22,some 48,some 41⟩,.drift 3 2 12 false 5 0),
    (⟨none,some 49,some 22,some 48,some 42⟩,.drift 3 2 12 false 5 0),
    (⟨none,some 49,some 22,some 48,some 43⟩,.drift 3 2 12 false 5 0),
    (⟨none,some 49,some 22,some 48,some 44⟩,.drift 3 2 11 false 7 0),
    (⟨none,some 49,some 22,some 48,some 45⟩,.drift 3 2 12 false 10 0),
    (⟨none,some 49,some 22,some 48,some 46⟩,.drift 3 2 12 false 10 0),
    (⟨none,some 49,some 22,some 48,some 47⟩,.drift 3 2 12 false 10 0),
    (⟨none,some 49,some 22,some 48,some 48⟩,.drift 3 2 14 false 3 0),
    (⟨none,some 49,some 22,some 48,some 49⟩,.drift 3 2 13 false 4 1),
    (⟨none,some 49,some 22,some 48,some 50⟩,.drift 3 2 9 false 8 1),
    (⟨none,some 49,some 22,some 48,some 51⟩,.drift 3 2 9 false 8 1),
    (⟨none,some 49,some 22,some 48,some 52⟩,.drift 3 2 12 false 14 0),
    (⟨none,some 49,some 22,some 48,some 53⟩,.drift 3 2 12 false 12 0),
    (⟨none,some 49,some 22,some 48,some 54⟩,.stop 3 2 19 7),
    (⟨none,some 49,some 22,some 48,some 55⟩,.early 5 2 21 6 2 0),
    (⟨none,some 49,some 22,some 48,some 56⟩,.stop 3 2 45 (-3)),
    (⟨none,some 49,some 22,some 48,some 57⟩,.drift 3 2 12 false 11 0),
    (⟨none,some 49,some 22,some 48,some 58⟩,.drift 3 2 12 false 10 0),
    (⟨none,some 49,some 22,some 48,some 59⟩,.drift 3 2 0 false 30 4),
    (⟨none,some 49,some 22,some 48,some 60⟩,.stop 7 2 48 (-3)),
    (⟨none,some 49,some 22,some 48,some 61⟩,.drift 3 2 12 false 12 0),
    (⟨none,some 49,some 22,some 48,some 62⟩,.stop 3 2 19 7),
    (⟨none,some 49,some 22,some 48,some 63⟩,.early 5 2 21 6 2 0),
    (⟨none,some 49,some 22,some 48,some 64⟩,.stop 3 2 45 (-3)),
    (⟨none,some 49,some 22,some 48,some 65⟩,.drift 3 2 12 false 8 0),
    (⟨none,some 49,some 22,some 48,some 66⟩,.drift 3 2 12 false 8 0),
    (⟨none,some 49,some 22,some 48,some 67⟩,.drift 3 2 12 false 8 0),
    (⟨none,some 49,some 22,some 48,some 68⟩,.stop 3 2 22 8),
    (⟨none,some 49,some 22,some 48,some 69⟩,.drift 3 2 16 false 1 0),
    (⟨none,some 49,some 22,some 48,some 70⟩,.drift 3 2 16 false 1 0),
    (⟨none,some 49,some 22,some 48,some 71⟩,.early 5 2 25 6 2 0),
    (⟨none,some 49,some 22,some 48,some 72⟩,.early 5 2 49 7 3 0)])
  (.fork .m 48
  (.leaf [(⟨none,some 49,some 23,some 46,some 19⟩,.drift 3 2 9 false 7 0),
    (⟨none,some 49,some 23,some 46,some 29⟩,.drift 3 2 9 false 6 0),
    (⟨none,some 49,some 23,some 46,some 30⟩,.drift 3 2 9 false 6 0),
    (⟨none,some 49,some 23,some 46,some 41⟩,.drift 3 2 9 false 5 0),
    (⟨none,some 49,some 23,some 46,some 42⟩,.drift 3 2 9 false 5 0),
    (⟨none,some 49,some 23,some 46,some 43⟩,.drift 3 2 9 false 5 0),
    (⟨none,some 49,some 23,some 46,some 44⟩,.drift 3 2 9 false 7 0),
    (⟨none,some 49,some 23,some 46,some 45⟩,.drift 3 2 9 false 10 0),
    (⟨none,some 49,some 23,some 46,some 47⟩,.drift 3 2 19 false 10 2),
    (⟨none,some 49,some 23,some 46,some 67⟩,.drift 3 2 9 false 8 0)])
  (.leaf [(⟨none,some 49,some 23,some 48,some 6⟩,.drift 3 2 11 false 10 0),
    (⟨none,some 49,some 23,some 48,some 19⟩,.stop 3 2 34 4),
    (⟨none,some 49,some 23,some 48,some 25⟩,.stop 3 2 28 3),
    (⟨none,some 49,some 23,some 48,some 29⟩,.stop 3 2 30 1),
    (⟨none,some 49,some 23,some 48,some 30⟩,.drift 3 2 7 false 13 0),
    (⟨none,some 49,some 23,some 48,some 31⟩,.drift 3 2 11 false 8 0),
    (⟨none,some 49,some 23,some 48,some 33⟩,.stop 3 2 27 4),
    (⟨none,some 49,some 23,some 48,some 37⟩,.stop 3 2 28 1),
    (⟨none,some 49,some 23,some 48,some 39⟩,.stop 5 2 47 (-3)),
    (⟨none,some 49,some 23,some 48,some 41⟩,.stop 3 2 30 5),
    (⟨none,some 49,some 23,some 48,some 42⟩,.drift 3 2 12 false 9 1),
    (⟨none,some 49,some 23,some 48,some 43⟩,.early 5 2 27 7 2 13),
    (⟨none,some 49,some 23,some 48,some 44⟩,.drift 3 2 11 false 13 0),
    (⟨none,some 49,some 23,some 48,some 45⟩,.drift 3 2 8 false 9 0),
    (⟨none,some 49,some 23,some 48,some 47⟩,.early 7 2 41 3 7 0),
    (⟨none,some 49,some 23,some 48,some 49⟩,.drift 3 2 11 false 6 0),
    (⟨none,some 49,some 23,some 48,some 50⟩,.drift 3 2 11 false 6 0),
    (⟨none,some 49,some 23,some 48,some 67⟩,.early 5 2 24 7 2 18)]))))

theorem midSet02p1OK : test .mid midSet02p1=true := by decide +kernel

def midSet02p2 : Tree :=
  (.fork .l 30
  (.fork .l 24
  (.fork .m 43
  (.fork .l 22
  (.fork .l 8
  (.leaf [(⟨none,some 50,some 5,some 23,some 32⟩,.drift 3 2 9 false 12 1),
    (⟨none,some 50,some 5,some 23,some 45⟩,.drift 3 2 9 false 10 1),
    (⟨none,some 50,some 5,some 23,some 46⟩,.drift 3 2 9 false 10 1)])
  (.leaf [(⟨none,some 50,some 8,some 23,some 48⟩,.early 4 2 2 3 2 13)]))
  (.fork .l 23
  (.leaf [(⟨none,some 50,some 22,some 23,some 32⟩,.drift 3 2 9 false 11 1),
    (⟨none,some 50,some 22,some 23,some 45⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 50,some 22,some 23,some 46⟩,.drift 3 2 9 false 9 1)])
  (.fork .m 23
  (.leaf [(⟨none,some 50,some 23,some 8,some 33⟩,.stop 5 2 26 2),
    (⟨none,some 50,some 23,some 8,some 37⟩,.stop 5 2 25 1),
    (⟨none,some 50,some 23,some 8,some 39⟩,.early 5 2 24 5 2 0),
    (⟨none,some 50,some 23,some 8,some 42⟩,.drift 5 2 17 false 11 0),
    (⟨none,some 50,some 23,some 8,some 43⟩,.early 3 2 26 5 2 22),
    (⟨none,some 50,some 23,some 8,some 44⟩,.early 5 2 104 10 3 0)])
  (.leaf [(⟨none,some 50,some 23,some 23,some 45⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 50,some 23,some 23,some 47⟩,.drift 3 2 19 false 9 1)]))))
  (.fork .m 52
  (.fork .m 46
  (.leaf [(⟨none,some 50,some 23,some 43,some 6⟩,.drift 3 2 9 false 11 1),
    (⟨none,some 50,some 23,some 43,some 19⟩,.drift 3 2 9 false 8 1),
    (⟨none,some 50,some 23,some 43,some 29⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 50,some 23,some 43,some 30⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 50,some 23,some 43,some 31⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 50,some 23,some 43,some 33⟩,.stop 3 2 18 2),
    (⟨none,some 50,some 23,some 43,some 37⟩,.stop 3 2 17 1),
    (⟨none,some 50,some 23,some 43,some 41⟩,.drift 3 2 9 false 6 1),
    (⟨none,some 50,some 23,some 43,some 42⟩,.drift 3 2 9 false 6 1),
    (⟨none,some 50,some 23,some 43,some 43⟩,.early 3 2 15 3 2 9),
    (⟨none,some 50,some 23,some 43,some 44⟩,.drift 3 2 9 false 8 1),
    (⟨none,some 50,some 23,some 43,some 45⟩,.drift 3 2 9 false 11 1),
    (⟨none,some 50,some 23,some 43,some 47⟩,.drift 3 2 20 false 11 2),
    (⟨none,some 50,some 23,some 43,some 49⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 50,some 23,some 43,some 67⟩,.drift 3 2 9 false 9 1)])
  (.leaf [(⟨none,some 50,some 23,some 46,some 19⟩,.drift 3 2 9 false 7 0),
    (⟨none,some 50,some 23,some 46,some 29⟩,.drift 3 2 9 false 6 0),
    (⟨none,some 50,some 23,some 46,some 30⟩,.drift 3 2 9 false 6 0),
    (⟨none,some 50,some 23,some 46,some 41⟩,.drift 3 2 9 false 5 0),
    (⟨none,some 50,some 23,some 46,some 42⟩,.drift 3 2 9 false 5 0),
    (⟨none,some 50,some 23,some 46,some 43⟩,.drift 3 2 9 false 5 0),
    (⟨none,some 50,some 23,some 46,some 44⟩,.drift 3 2 9 false 7 0),
    (⟨none,some 50,some 23,some 46,some 45⟩,.drift 3 2 9 false 10 0),
    (⟨none,some 50,some 23,some 46,some 47⟩,.early 3 2 10 5 2 16),
    (⟨none,some 50,some 23,some 46,some 67⟩,.drift 3 2 9 false 8 0)]))
  (.fork .k 50
  (.leaf [(⟨none,some 49,some 23,some 52,some 19⟩,.drift 3 2 6 false 22 0),
    (⟨none,some 49,some 23,some 52,some 29⟩,.drift 3 2 6 false 19 0),
    (⟨none,some 49,some 23,some 52,some 30⟩,.drift 3 2 6 false 21 0),
    (⟨none,some 49,some 23,some 52,some 41⟩,.drift 5 2 9 false 13 1),
    (⟨none,some 49,some 23,some 52,some 42⟩,.drift 3 2 6 false 12 0),
    (⟨none,some 49,some 23,some 52,some 43⟩,.drift 3 2 6 false 12 0),
    (⟨none,some 49,some 23,some 52,some 44⟩,.drift 3 2 6 false 14 0),
    (⟨none,some 49,some 23,some 52,some 45⟩,.drift 3 2 6 false 25 0),
    (⟨none,some 49,some 23,some 52,some 47⟩,.early 3 2 55 5 2 15),
    (⟨none,some 49,some 23,some 52,some 49⟩,.drift 3 2 6 false 19 0),
    (⟨none,some 49,some 23,some 52,some 67⟩,.drift 3 2 6 false 23 0)])
  (.leaf [(⟨none,some 50,some 23,some 52,some 19⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 50,some 23,some 52,some 29⟩,.drift 3 2 9 false 8 1),
    (⟨none,some 50,some 23,some 52,some 30⟩,.drift 3 2 9 false 8 1),
    (⟨none,some 50,some 23,some 52,some 41⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 50,some 23,some 52,some 42⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 50,some 23,some 52,some 43⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 50,some 23,some 52,some 44⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 50,some 23,some 52,some 45⟩,.drift 3 2 9 false 12 1),
    (⟨none,some 50,some 23,some 52,some 47⟩,.early 3 2 12 5 2 18),
    (⟨none,some 50,some 23,some 52,some 49⟩,.drift 3 2 9 false 14 1),
    (⟨none,some 50,some 23,some 52,some 67⟩,.drift 3 2 9 false 10 1)]))))
  (.fork .k 50
  (.fork .l 27
  (.leaf [(⟨none,some 49,some 24,some 23,some 32⟩,.stop 3 2 20 4),
    (⟨none,some 49,some 24,some 23,some 45⟩,.stop 3 2 29 5),
    (⟨none,some 49,some 24,some 23,some 46⟩,.stop 3 2 18 4)])
  (.leaf [(⟨none,some 49,some 27,some 23,some 32⟩,.drift 3 2 16 false 6 0),
    (⟨none,some 49,some 27,some 23,some 46⟩,.drift 3 2 14 false 6 0),
    (⟨none,some 49,some 27,some 23,some 47⟩,.stop 3 2 27 1),
    (⟨none,some 49,some 27,some 23,some 48⟩,.stop 3 2 27 (-4))]))
  (.fork .l 27
  (.leaf [(⟨none,some 50,some 24,some 23,some 32⟩,.stop 3 2 20 4),
    (⟨none,some 50,some 24,some 23,some 45⟩,.stop 3 2 29 5),
    (⟨none,some 50,some 24,some 23,some 46⟩,.stop 3 2 18 4)])
  (.leaf [(⟨none,some 50,some 27,some 23,some 32⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 50,some 27,some 23,some 46⟩,.drift 3 2 9 false 7 1)]))))
  (.fork .l 49
  (.fork .l 41
  (.fork .k 50
  (.leaf [(⟨none,some 49,some 30,some 23,some 32⟩,.drift 3 2 15 false 6 0),
    (⟨none,some 49,some 30,some 23,some 45⟩,.drift 3 2 13 false 6 0),
    (⟨none,some 49,some 30,some 23,some 46⟩,.drift 3 2 13 false 6 0),
    (⟨none,some 49,some 30,some 23,some 47⟩,.drift 3 2 13 false 6 0)])
  (.fork .l 33
  (.leaf [(⟨none,some 50,some 30,some 23,some 32⟩,.drift 3 2 9 false 8 1),
    (⟨none,some 50,some 30,some 23,some 45⟩,.drift 3 2 9 false 6 1),
    (⟨none,some 50,some 30,some 23,some 46⟩,.drift 3 2 9 false 6 1),
    (⟨none,some 50,some 30,some 23,some 47⟩,.drift 3 2 9 false 6 1)])
  (.leaf [(⟨none,some 50,some 33,some 23,some 47⟩,.stop 3 2 17 1)])))
  (.fork .l 44
  (.fork .l 42
  (.leaf [(⟨none,some 50,some 41,some 23,some 32⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 50,some 41,some 23,some 45⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 50,some 41,some 23,some 46⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 50,some 41,some 23,some 47⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 50,some 41,some 23,some 48⟩,.drift 3 2 9 false 7 1)])
  (.leaf [(⟨none,some 50,some 42,some 23,some 32⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 50,some 42,some 23,some 45⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 50,some 42,some 23,some 46⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 50,some 42,some 23,some 47⟩,.drift 3 2 9 false 5 1),
    (⟨none,some 50,some 42,some 23,some 48⟩,.drift 3 2 9 false 7 1)]))
  (.fork .k 50
  (.leaf [(⟨none,some 49,some 44,some 23,some 45⟩,.drift 3 2 15 false 6 0),
    (⟨none,some 49,some 44,some 23,some 48⟩,.drift 3 2 16 false 6 0)])
  (.leaf [(⟨none,some 50,some 44,some 23,some 45⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 50,some 44,some 23,some 48⟩,.drift 3 2 9 false 8 2)]))))
  (.fork .l 53
  (.fork .l 50
  (.leaf [(⟨none,some 49,some 49,some 23,some 32⟩,.drift 3 2 15 false 6 1),
    (⟨none,some 49,some 49,some 23,some 45⟩,.drift 3 2 13 false 6 1),
    (⟨none,some 49,some 49,some 23,some 46⟩,.drift 3 2 13 false 6 1),
    (⟨none,some 49,some 49,some 23,some 48⟩,.drift 3 2 14 false 6 0)])
  (.fork .l 51
  (.leaf [(⟨none,some 49,some 50,some 23,some 48⟩,.drift 3 2 14 false 6 0)])
  (.leaf [(⟨none,some 49,some 51,some 23,some 32⟩,.drift 3 2 16 false 6 0),
    (⟨none,some 49,some 51,some 23,some 45⟩,.drift 3 2 13 false 6 1),
    (⟨none,some 49,some 51,some 23,some 46⟩,.drift 3 2 14 false 6 0),
    (⟨none,some 49,some 51,some 23,some 47⟩,.drift 3 2 14 false 6 0),
    (⟨none,some 49,some 51,some 23,some 48⟩,.drift 3 2 16 false 6 0)])))
  (.fork .l 59
  (.fork .l 58
  (.leaf [(⟨none,some 49,some 53,some 23,some 32⟩,.drift 3 2 18 false 6 0),
    (⟨none,some 49,some 53,some 23,some 45⟩,.drift 3 2 16 false 6 0),
    (⟨none,some 49,some 53,some 23,some 46⟩,.drift 3 2 16 false 6 0),
    (⟨none,some 49,some 53,some 23,some 47⟩,.stop 3 2 22 2)])
  (.leaf [(⟨none,some 49,some 58,some 23,some 32⟩,.stop 3 2 23 5),
    (⟨none,some 49,some 58,some 23,some 46⟩,.stop 3 2 21 5),
    (⟨none,some 49,some 58,some 23,some 48⟩,.drift 3 2 0 false 13 4)]))
  (.fork .l 71
  (.leaf [(⟨none,some 49,some 59,some 23,some 32⟩,.stop 3 2 16 4),
    (⟨none,some 49,some 59,some 23,some 45⟩,.drift 3 2 15 false 6 0),
    (⟨none,some 49,some 59,some 23,some 46⟩,.stop 3 2 14 4)])
  (.leaf [(⟨none,some 49,some 71,some 23,some 45⟩,.early 3 2 13 3 2 11)]))))))

theorem midSet02p2OK : test .mid midSet02p2=true := by decide +kernel

def midSet02p3 : Tree :=
  (.fork .l 41
  (.fork .l 23
  (.fork .l 8
  (.leaf [(⟨none,some 52,some 7,some 23,some 42⟩,.early 4 2 11 3 3 25),
    (⟨none,some 52,some 7,some 23,some 43⟩,.early 3 7 32 3 7 6),
    (⟨none,some 52,some 7,some 23,some 49⟩,.stop 5 2 51 5)])
  (.fork .l 22
  (.leaf [(⟨none,some 52,some 8,some 23,some 32⟩,.drift 5 2 15 false 18 3),
    (⟨none,some 52,some 8,some 23,some 41⟩,.stop 3 2 37 5),
    (⟨none,some 52,some 8,some 23,some 42⟩,.early 3 2 43 4 2 0),
    (⟨none,some 52,some 8,some 23,some 46⟩,.drift 5 2 13 false 16 3)])
  (.leaf [(⟨none,some 52,some 22,some 23,some 19⟩,.drift 3 2 14 false 12 0),
    (⟨none,some 52,some 22,some 23,some 32⟩,.drift 3 2 13 false 17 0),
    (⟨none,some 52,some 22,some 23,some 33⟩,.drift 3 2 14 false 12 0),
    (⟨none,some 52,some 22,some 23,some 41⟩,.drift 3 2 12 false 10 0),
    (⟨none,some 52,some 22,some 23,some 42⟩,.drift 3 2 12 false 10 0),
    (⟨none,some 52,some 22,some 23,some 45⟩,.drift 3 2 12 false 13 0),
    (⟨none,some 52,some 22,some 23,some 46⟩,.drift 3 2 12 false 13 0),
    (⟨none,some 52,some 22,some 23,some 49⟩,.drift 3 2 12 false 13 0)])))
  (.fork .l 25
  (.fork .m 41
  (.fork .m 33
  (.leaf [(⟨none,some 52,some 23,some 23,some 19⟩,.drift 3 2 14 false 12 0),
    (⟨none,some 52,some 23,some 23,some 41⟩,.stop 3 2 24 7),
    (⟨none,some 52,some 23,some 23,some 45⟩,.drift 3 2 12 false 13 0),
    (⟨none,some 52,some 23,some 23,some 47⟩,.drift 3 2 4 true 15 1),
    (⟨none,some 52,some 23,some 23,some 49⟩,.drift 3 2 12 false 16 0)])
  (.leaf [(⟨none,some 52,some 23,some 33,some 6⟩,.drift 3 2 12 false 13 0),
    (⟨none,some 52,some 23,some 33,some 19⟩,.drift 3 2 12 false 10 0),
    (⟨none,some 52,some 23,some 33,some 29⟩,.drift 3 2 12 false 9 0),
    (⟨none,some 52,some 23,some 33,some 30⟩,.drift 3 2 12 false 9 0),
    (⟨none,some 52,some 23,some 33,some 31⟩,.drift 3 2 12 false 9 0),
    (⟨none,some 52,some 23,some 33,some 37⟩,.stop 3 2 19 1),
    (⟨none,some 52,some 23,some 33,some 39⟩,.early 3 2 18 3 2 0),
    (⟨none,some 52,some 23,some 33,some 41⟩,.drift 3 2 12 false 8 0),
    (⟨none,some 52,some 23,some 33,some 44⟩,.stop 3 2 25 1),
    (⟨none,some 52,some 23,some 33,some 45⟩,.drift 3 2 12 false 13 0),
    (⟨none,some 52,some 23,some 33,some 47⟩,.drift 3 2 22 false 13 2),
    (⟨none,some 52,some 23,some 33,some 49⟩,.stop 3 2 21 3),
    (⟨none,some 52,some 23,some 33,some 50⟩,.stop 3 2 21 1),
    (⟨none,some 52,some 23,some 33,some 51⟩,.stop 3 2 21 1),
    (⟨none,some 52,some 23,some 33,some 52⟩,.drift 3 2 12 false 7 0),
    (⟨none,some 52,some 23,some 33,some 67⟩,.drift 3 2 12 false 11 0)]))
  (.fork .m 46
  (.leaf [(⟨none,some 52,some 23,some 41,some 6⟩,.drift 3 2 10 false 11 0),
    (⟨none,some 52,some 23,some 41,some 19⟩,.drift 3 2 10 false 8 0),
    (⟨none,some 52,some 23,some 41,some 29⟩,.drift 3 2 10 false 7 0),
    (⟨none,some 52,some 23,some 41,some 30⟩,.drift 3 2 10 false 7 0),
    (⟨none,some 52,some 23,some 41,some 31⟩,.drift 3 2 10 false 7 0),
    (⟨none,some 52,some 23,some 41,some 37⟩,.stop 3 2 17 1),
    (⟨none,some 52,some 23,some 41,some 39⟩,.early 3 2 16 3 2 0),
    (⟨none,some 52,some 23,some 41,some 41⟩,.drift 3 2 10 false 6 0),
    (⟨none,some 52,some 23,some 41,some 44⟩,.drift 3 2 16 false 11 0),
    (⟨none,some 52,some 23,some 41,some 45⟩,.drift 3 2 10 false 11 0),
    (⟨none,some 52,some 23,some 41,some 47⟩,.drift 3 2 20 false 11 2),
    (⟨none,some 52,some 23,some 41,some 49⟩,.drift 3 2 10 false 7 0),
    (⟨none,some 52,some 23,some 41,some 50⟩,.drift 3 2 10 false 7 0),
    (⟨none,some 52,some 23,some 41,some 51⟩,.drift 3 2 10 false 7 0),
    (⟨none,some 52,some 23,some 41,some 67⟩,.drift 3 2 10 false 9 0)])
  (.leaf [(⟨none,some 52,some 23,some 46,some 19⟩,.drift 3 2 10 false 9 0),
    (⟨none,some 52,some 23,some 46,some 29⟩,.drift 3 2 10 false 8 0),
    (⟨none,some 52,some 23,some 46,some 30⟩,.drift 3 2 10 false 8 0),
    (⟨none,some 52,some 23,some 46,some 41⟩,.drift 3 2 10 false 7 0),
    (⟨none,some 52,some 23,some 46,some 44⟩,.drift 3 2 8 false 8 0),
    (⟨none,some 52,some 23,some 46,some 45⟩,.drift 3 2 10 false 12 0),
    (⟨none,some 52,some 23,some 46,some 47⟩,.early 3 3 15 3 2 12),
    (⟨none,some 52,some 23,some 46,some 67⟩,.drift 3 2 10 false 10 0)])))
  (.fork .l 30
  (.leaf [(⟨none,some 52,some 25,some 23,some 43⟩,.early 3 2 13 3 2 3),
    (⟨none,some 52,some 25,some 23,some 48⟩,.early 5 2 33 4 4 0)])
  (.fork .l 32
  (.leaf [(⟨none,some 52,some 30,some 23,some 19⟩,.drift 3 2 14 false 9 0),
    (⟨none,some 52,some 30,some 23,some 29⟩,.stop 7 2 41 3),
    (⟨none,some 52,some 30,some 23,some 32⟩,.drift 3 2 13 false 14 0),
    (⟨none,some 52,some 30,some 23,some 41⟩,.drift 3 2 12 false 7 0),
    (⟨none,some 52,some 30,some 23,some 42⟩,.drift 3 2 12 false 7 0),
    (⟨none,some 52,some 30,some 23,some 45⟩,.drift 3 2 12 false 10 0),
    (⟨none,some 52,some 30,some 23,some 46⟩,.drift 3 2 12 false 10 0),
    (⟨none,some 52,some 30,some 23,some 47⟩,.drift 3 2 14 false 9 0),
    (⟨none,some 52,some 30,some 23,some 49⟩,.drift 3 2 12 false 10 0)])
  (.leaf [(⟨none,some 52,some 32,some 23,some 29⟩,.stop 7 2 39 3),
    (⟨none,some 52,some 32,some 23,some 41⟩,.stop 3 2 35 8),
    (⟨none,some 52,some 32,some 23,some 42⟩,.drift 7 2 22 false 27 0),
    (⟨none,some 52,some 32,some 23,some 43⟩,.early 5 2 47 8 2 0),
    (⟨none,some 52,some 32,some 23,some 49⟩,.drift 5 2 12 false 37 0)])))))
  (.fork .l 53
  (.fork .l 49
  (.fork .k 52
  (.leaf [(⟨none,some 50,some 48,some 23,some 32⟩,.drift 3 2 9 false 9 1),
    (⟨none,some 50,some 48,some 23,some 45⟩,.drift 3 2 6 false 10 0),
    (⟨none,some 50,some 48,some 23,some 46⟩,.drift 3 2 9 false 7 1),
    (⟨none,some 50,some 48,some 23,some 47⟩,.drift 3 2 9 false 7 2),
    (⟨none,some 50,some 48,some 23,some 48⟩,.drift 3 2 9 false 11 2)])
  (.leaf [(⟨none,some 52,some 41,some 23,some 19⟩,.drift 3 2 14 false 8 0),
    (⟨none,some 52,some 41,some 23,some 29⟩,.stop 7 2 38 1),
    (⟨none,some 52,some 41,some 23,some 32⟩,.drift 3 2 13 false 13 0),
    (⟨none,some 52,some 41,some 23,some 33⟩,.drift 3 2 14 false 8 0),
    (⟨none,some 52,some 41,some 23,some 37⟩,.stop 7 2 36 1),
    (⟨none,some 52,some 41,some 23,some 41⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 52,some 41,some 23,some 42⟩,.drift 3 2 12 false 6 0),
    (⟨none,some 52,some 41,some 23,some 45⟩,.stop 3 2 25 3),
    (⟨none,some 52,some 41,some 23,some 46⟩,.drift 3 2 12 false 9 0),
    (⟨none,some 52,some 41,some 23,some 47⟩,.early 5 2 29 4 4 0),
    (⟨none,some 52,some 41,some 23,some 48⟩,.drift 3 2 13 false 13 0),
    (⟨none,some 52,some 41,some 23,some 49⟩,.drift 3 2 12 false 9 0)]))
  (.fork .l 50
  (.leaf [(⟨none,some 50,some 49,some 23,some 32⟩,.drift 3 2 9 false 12 1),
    (⟨none,some 50,some 49,some 23,some 45⟩,.drift 3 2 9 false 10 1),
    (⟨none,some 50,some 49,some 23,some 46⟩,.drift 3 2 9 false 10 1),
    (⟨none,some 50,some 49,some 23,some 48⟩,.drift 3 2 9 false 6 1)])
  (.fork .l 51
  (.leaf [(⟨none,some 50,some 50,some 23,some 48⟩,.drift 3 2 9 false 6 1)])
  (.leaf [(⟨none,some 50,some 51,some 23,some 32⟩,.drift 3 2 9 false 8 1),
    (⟨none,some 50,some 51,some 23,some 45⟩,.drift 3 2 9 false 10 1),
    (⟨none,some 50,some 51,some 23,some 46⟩,.drift 3 2 9 false 6 1),
    (⟨none,some 50,some 51,some 23,some 47⟩,.early 3 2 15 3 2 9),
    (⟨none,some 50,some 51,some 23,some 48⟩,.drift 3 2 9 false 8 2)]))))
  (.fork .l 59
  (.fork .l 58
  (.leaf [(⟨none,some 50,some 53,some 23,some 32⟩,.drift 3 2 9 false 13 1),
    (⟨none,some 50,some 53,some 23,some 45⟩,.drift 3 2 9 false 12 1),
    (⟨none,some 50,some 53,some 23,some 46⟩,.drift 3 2 9 false 11 1),
    (⟨none,some 50,some 53,some 23,some 47⟩,.early 3 2 23 1 3 0)])
  (.leaf [(⟨none,some 50,some 58,some 23,some 32⟩,.stop 3 2 23 5),
    (⟨none,some 50,some 58,some 23,some 46⟩,.stop 3 2 21 5),
    (⟨none,some 50,some 58,some 23,some 48⟩,.early 3 2 13 4 2 0)]))
  (.fork .l 60
  (.leaf [(⟨none,some 50,some 59,some 23,some 32⟩,.stop 3 2 16 4),
    (⟨none,some 50,some 59,some 23,some 45⟩,.drift 3 2 9 false 11 1),
    (⟨none,some 50,some 59,some 23,some 46⟩,.stop 3 2 14 4)])
  (.fork .l 71
  (.leaf [(⟨none,some 50,some 60,some 23,some 32⟩,.stop 3 2 16 (-2)),
    (⟨none,some 50,some 60,some 23,some 45⟩,.stop 3 2 31 5),
    (⟨none,some 50,some 60,some 23,some 46⟩,.stop 3 2 14 (-2))])
  (.leaf [(⟨none,some 50,some 71,some 23,some 32⟩,.early 3 2 18 3 2 0),
    (⟨none,some 50,some 71,some 23,some 45⟩,.early 3 2 13 3 2 11),
    (⟨none,some 50,some 71,some 23,some 46⟩,.early 3 2 16 3 2 0)]))))))

theorem midSet02p3OK : test .mid midSet02p3=true := by decide +kernel

def midSet02p4 : Tree :=
  (.fork .k 64
  (.fork .l 49
  (.fork .l 47
  (.leaf [(⟨none,some 52,some 44,some 23,some 19⟩,.drift 3 2 14 false 15 0),
    (⟨none,some 52,some 44,some 23,some 29⟩,.stop 7 2 31 3),
    (⟨none,some 52,some 44,some 23,some 41⟩,.stop 3 2 27 8),
    (⟨none,some 52,some 44,some 23,some 42⟩,.drift 3 2 11 false 9 0),
    (⟨none,some 52,some 44,some 23,some 43⟩,.drift 7 2 17 false 9 0),
    (⟨none,some 52,some 44,some 23,some 45⟩,.drift 3 2 11 false 16 0),
    (⟨none,some 52,some 44,some 23,some 48⟩,.drift 3 2 15 false 13 0),
    (⟨none,some 52,some 44,some 23,some 49⟩,.drift 3 2 12 false 19 0)])
  (.leaf [(⟨none,some 52,some 47,some 23,some 19⟩,.drift 3 2 14 false 14 0),
    (⟨none,some 52,some 47,some 23,some 33⟩,.stop 3 2 24 2),
    (⟨none,some 52,some 47,some 23,some 41⟩,.stop 3 2 26 7),
    (⟨none,some 52,some 47,some 23,some 42⟩,.drift 3 2 11 false 8 0),
    (⟨none,some 52,some 47,some 23,some 43⟩,.early 3 2 14 3 2 6),
    (⟨none,some 52,some 47,some 23,some 49⟩,.drift 3 2 12 false 18 0)]))
  (.fork .l 50
  (.leaf [(⟨none,some 52,some 49,some 23,some 19⟩,.drift 3 2 14 false 13 0),
    (⟨none,some 52,some 49,some 23,some 29⟩,.stop 7 2 29 3),
    (⟨none,some 52,some 49,some 23,some 32⟩,.drift 3 2 13 false 18 0),
    (⟨none,some 52,some 49,some 23,some 41⟩,.drift 3 2 12 false 11 0),
    (⟨none,some 52,some 49,some 23,some 42⟩,.drift 3 2 12 false 11 0),
    (⟨none,some 52,some 49,some 23,some 43⟩,.drift 3 2 16 false 18 0),
    (⟨none,some 52,some 49,some 23,some 45⟩,.drift 3 2 12 false 14 0),
    (⟨none,some 52,some 49,some 23,some 46⟩,.drift 3 2 12 false 14 0),
    (⟨none,some 52,some 49,some 23,some 48⟩,.drift 3 2 13 false 13 0),
    (⟨none,some 52,some 49,some 23,some 49⟩,.drift 3 2 12 false 14 0)])
  (.fork .l 60
  (.leaf [(⟨none,some 52,some 50,some 23,some 19⟩,.drift 3 2 14 false 13 0),
    (⟨none,some 52,some 50,some 23,some 29⟩,.stop 7 2 29 3),
    (⟨none,some 52,some 50,some 23,some 41⟩,.stop 3 2 25 8),
    (⟨none,some 52,some 50,some 23,some 42⟩,.drift 3 2 11 false 7 0),
    (⟨none,some 52,some 50,some 23,some 43⟩,.drift 3 2 17 false 7 1),
    (⟨none,some 52,some 50,some 23,some 48⟩,.drift 3 2 13 false 9 0),
    (⟨none,some 52,some 50,some 23,some 49⟩,.drift 3 2 12 false 17 0)])
  (.leaf [(⟨none,some 52,some 60,some 23,some 19⟩,.stop 3 2 46 (-2)),
    (⟨none,some 52,some 60,some 23,some 32⟩,.stop 3 2 22 (-2)),
    (⟨none,some 52,some 60,some 23,some 33⟩,.stop 7 2 40 2),
    (⟨none,some 52,some 60,some 23,some 41⟩,.stop 7 2 42 11),
    (⟨none,some 52,some 60,some 23,some 43⟩,.stop 5 2 24 (-6)),
    (⟨none,some 52,some 60,some 23,some 45⟩,.stop 3 2 35 6),
    (⟨none,some 52,some 60,some 23,some 46⟩,.stop 3 2 18 (-2)),
    (⟨none,some 52,some 60,some 23,some 49⟩,.stop 5 2 40 (-3))]))))
  (.fork .l 22
  (.fork .l 8
  (.leaf [(⟨none,some 64,some 7,some 23,some 30⟩,.stop 5 2 42 (-3))])
  (.fork .l 19
  (.leaf [(⟨none,some 64,some 8,some 23,some 17⟩,.stop 7 2 65 (-6)),
    (⟨none,some 64,some 8,some 23,some 60⟩,.early 7 2 57 5 5 0),
    (⟨none,some 64,some 8,some 23,some 19⟩,.stop 3 7 77 (-4)),
    (⟨none,some 64,some 8,some 23,some 41⟩,.stop 3 7 76 (-5))])
  (.leaf [(⟨none,some 64,some 19,some 23,some 48⟩,.early 3 4 16 3 5 24)])))
  (.fork .l 23
  (.leaf [(⟨none,some 64,some 22,some 23,some 30⟩,.stop 7 2 44 (-3)),
    (⟨none,some 64,some 22,some 23,some 45⟩,.stop 3 5 51 8),
    (⟨none,some 64,some 22,some 23,some 41⟩,.stop 7 2 60 (-6)),
    (⟨none,some 64,some 22,some 23,some 33⟩,.stop 7 2 62 (-6)),
    (⟨none,some 64,some 22,some 23,some 10⟩,.drift 7 2 17 false 26 7),
    (⟨none,some 64,some 22,some 23,some 12⟩,.drift 7 2 17 false 28 7),
    (⟨none,some 64,some 22,some 23,some 26⟩,.drift 7 2 17 false 30 7),
    (⟨none,some 64,some 22,some 23,some 35⟩,.drift 7 2 17 false 28 7),
    (⟨none,some 64,some 22,some 23,some 62⟩,.drift 7 2 17 false 26 7),
    (⟨none,some 64,some 22,some 23,some 70⟩,.drift 7 2 17 false 28 7),
    (⟨none,some 64,some 22,some 23,some 60⟩,.early 7 2 154 6 6 0)])
  (.fork .m 19
  (.leaf [(⟨none,some 64,some 23,some 17,some 45⟩,.stop 3 7 39 (-3)),
    (⟨none,some 64,some 23,some 17,some 49⟩,.stop 7 2 25 (-3)),
    (⟨none,some 64,some 23,some 17,some 50⟩,.stop 7 2 25 (-3)),
    (⟨none,some 64,some 23,some 17,some 51⟩,.stop 7 2 34 (-3)),
    (⟨none,some 64,some 23,some 17,some 52⟩,.stop 7 2 47 (-8)),
    (⟨none,some 64,some 23,some 17,some 67⟩,.stop 7 2 39 (-3))])
  (.leaf [(⟨none,some 64,some 23,some 19,some 45⟩,.stop 3 7 38 5)])))))

theorem midSet02p4OK : test .mid midSet02p4=true := by decide +kernel

def midSet02p5 : Tree :=
  (.fork .m 45
  (.leaf [(⟨none,some 64,some 23,some 43,some 49⟩,.stop 5 2 33 (-4)),
    (⟨none,some 64,some 23,some 43,some 51⟩,.stop 3 5 37 (-11)),
    (⟨none,some 64,some 23,some 43,some 42⟩,.stop 5 2 50 (-7)),
    (⟨none,some 64,some 23,some 43,some 34⟩,.stop 5 2 64 (-7)),
    (⟨none,some 64,some 23,some 43,some 36⟩,.stop 5 2 62 (-7)),
    (⟨none,some 64,some 23,some 43,some 38⟩,.stop 5 2 60 (-7)),
    (⟨none,some 64,some 23,some 43,some 67⟩,.early 5 2 49 5 3 0),
    (⟨none,some 64,some 23,some 43,some 68⟩,.stop 5 2 36 (-7)),
    (⟨none,some 64,some 23,some 43,some 13⟩,.stop 5 2 68 (-7)),
    (⟨none,some 64,some 23,some 43,some 6⟩,.stop 5 2 20 (-6)),
    (⟨none,some 64,some 23,some 43,some 31⟩,.stop 5 2 18 (-6)),
    (⟨none,some 64,some 23,some 43,some 7⟩,.stop 5 2 40 (-7)),
    (⟨none,some 64,some 23,some 43,some 15⟩,.stop 5 2 40 (-7)),
    (⟨none,some 64,some 23,some 43,some 66⟩,.stop 5 2 38 (-7))])
  (.fork .m 46
  (.leaf [(⟨none,some 64,some 23,some 45,some 49⟩,.stop 3 5 53 (-6)),
    (⟨none,some 64,some 23,some 45,some 50⟩,.stop 5 2 39 (-9)),
    (⟨none,some 64,some 23,some 45,some 51⟩,.stop 3 5 55 (-12)),
    (⟨none,some 64,some 23,some 45,some 52⟩,.stop 5 2 41 (-9)),
    (⟨none,some 64,some 23,some 45,some 42⟩,.stop 5 2 29 4),
    (⟨none,some 64,some 23,some 45,some 41⟩,.stop 5 2 26 (-4)),
    (⟨none,some 64,some 23,some 45,some 17⟩,.stop 5 2 21 (-3)),
    (⟨none,some 64,some 23,some 45,some 67⟩,.stop 5 2 36 (-9)),
    (⟨none,some 64,some 23,some 45,some 23⟩,.stop 3 5 53 (-12)),
    (⟨none,some 64,some 23,some 45,some 6⟩,.stop 3 5 36 (-8)),
    (⟨none,some 64,some 23,some 45,some 18⟩,.stop 5 2 28 (-4)),
    (⟨none,some 64,some 23,some 45,some 31⟩,.stop 5 2 27 (-4)),
    (⟨none,some 64,some 23,some 45,some 65⟩,.stop 5 2 29 (-4)),
    (⟨none,some 64,some 23,some 45,some 10⟩,.stop 5 2 40 (-9)),
    (⟨none,some 64,some 23,some 45,some 12⟩,.stop 5 2 42 (-9)),
    (⟨none,some 64,some 23,some 45,some 7⟩,.stop 3 5 83 (-12)),
    (⟨none,some 64,some 23,some 45,some 15⟩,.stop 3 5 83 (-12)),
    (⟨none,some 64,some 23,some 45,some 66⟩,.stop 3 5 81 (-12))])
  (.leaf [(⟨none,some 64,some 23,some 46,some 42⟩,.stop 5 2 29 7),
    (⟨none,some 64,some 23,some 46,some 19⟩,.stop 5 2 47 (-3)),
    (⟨none,some 64,some 23,some 46,some 41⟩,.stop 3 5 49 (-5)),
    (⟨none,some 64,some 23,some 46,some 17⟩,.stop 5 2 21 (-3)),
    (⟨none,some 64,some 23,some 46,some 13⟩,.early 3 5 37 5 4 0),
    (⟨none,some 64,some 23,some 46,some 23⟩,.early 3 5 31 3 6 0),
    (⟨none,some 64,some 23,some 46,some 6⟩,.early 3 5 60 3 5 0),
    (⟨none,some 64,some 23,some 46,some 18⟩,.stop 5 2 28 (-4)),
    (⟨none,some 64,some 23,some 46,some 31⟩,.early 3 5 58 3 5 0),
    (⟨none,some 64,some 23,some 46,some 56⟩,.early 3 5 56 3 5 0),
    (⟨none,some 64,some 23,some 46,some 64⟩,.early 3 5 56 3 5 0),
    (⟨none,some 64,some 23,some 46,some 7⟩,.early 3 5 35 4 5 0),
    (⟨none,some 64,some 23,some 46,some 15⟩,.early 3 5 35 4 5 0),
    (⟨none,some 64,some 23,some 46,some 65⟩,.stop 5 2 29 (-4)),
    (⟨none,some 64,some 23,some 46,some 66⟩,.early 3 5 33 4 5 0),
    (⟨none,some 64,some 23,some 46,some 10⟩,.early 3 5 42 3 5 0),
    (⟨none,some 64,some 23,some 46,some 12⟩,.early 3 5 44 3 5 0),
    (⟨none,some 64,some 23,some 46,some 26⟩,.early 3 5 46 3 5 0)])))

theorem midSet02p5OK : test .mid midSet02p5=true := by decide +kernel

def midSet02p6 : Tree :=
  (.fork .l 44
  (.fork .l 30
  (.leaf [(⟨none,some 64,some 23,some 52,some 49⟩,.early 5 2 51 7 3 0),
    (⟨none,some 64,some 23,some 52,some 42⟩,.stop 5 2 31 7),
    (⟨none,some 64,some 23,some 52,some 19⟩,.stop 5 2 51 (-3)),
    (⟨none,some 64,some 23,some 52,some 41⟩,.stop 3 5 51 (-5)),
    (⟨none,some 64,some 23,some 52,some 17⟩,.stop 5 2 23 (-3)),
    (⟨none,some 64,some 23,some 52,some 13⟩,.early 3 5 39 5 4 0),
    (⟨none,some 64,some 23,some 52,some 23⟩,.early 3 5 33 3 6 0),
    (⟨none,some 64,some 23,some 52,some 6⟩,.early 3 5 62 3 5 0),
    (⟨none,some 64,some 23,some 52,some 18⟩,.stop 5 2 30 (-4)),
    (⟨none,some 64,some 23,some 52,some 31⟩,.early 3 5 60 3 5 0),
    (⟨none,some 64,some 23,some 52,some 56⟩,.early 3 5 58 3 5 0),
    (⟨none,some 64,some 23,some 52,some 64⟩,.early 3 5 58 3 5 0),
    (⟨none,some 64,some 23,some 52,some 7⟩,.early 3 5 37 4 5 0),
    (⟨none,some 64,some 23,some 52,some 15⟩,.early 3 5 37 4 5 0),
    (⟨none,some 64,some 23,some 52,some 65⟩,.stop 5 2 31 (-4)),
    (⟨none,some 64,some 23,some 52,some 66⟩,.early 3 5 35 4 5 0),
    (⟨none,some 64,some 23,some 52,some 10⟩,.early 3 5 44 3 5 0),
    (⟨none,some 64,some 23,some 52,some 12⟩,.early 3 5 46 3 5 0),
    (⟨none,some 64,some 23,some 52,some 26⟩,.early 3 5 48 3 5 0)])
  (.fork .l 32
  (.leaf [(⟨none,some 64,some 30,some 23,some 30⟩,.stop 7 2 36 (-3)),
    (⟨none,some 64,some 30,some 23,some 32⟩,.stop 7 2 46 (-4)),
    (⟨none,some 64,some 30,some 23,some 45⟩,.stop 7 2 37 (-3)),
    (⟨none,some 64,some 30,some 23,some 46⟩,.stop 7 2 44 (-4)),
    (⟨none,some 64,some 30,some 23,some 17⟩,.stop 7 2 37 (-3)),
    (⟨none,some 64,some 30,some 23,some 23⟩,.early 3 7 47 3 8 0),
    (⟨none,some 64,some 30,some 23,some 19⟩,.stop 7 2 83 (-4)),
    (⟨none,some 64,some 30,some 23,some 47⟩,.stop 7 2 83 (-4)),
    (⟨none,some 64,some 30,some 23,some 60⟩,.early 3 11 126 12 3 0)])
  (.leaf [(⟨none,some 64,some 32,some 23,some 30⟩,.stop 7 2 34 (-3)),
    (⟨none,some 64,some 32,some 23,some 45⟩,.stop 5 2 60 (-6)),
    (⟨none,some 64,some 32,some 23,some 17⟩,.stop 7 2 35 (-3))])))
  (.fork .l 49
  (.fork .l 47
  (.leaf [(⟨none,some 64,some 44,some 23,some 30⟩,.stop 7 2 26 (-3)),
    (⟨none,some 64,some 44,some 23,some 45⟩,.stop 7 2 53 9),
    (⟨none,some 64,some 44,some 23,some 48⟩,.early 5 2 41 5 3 0),
    (⟨none,some 64,some 44,some 23,some 19⟩,.stop 7 2 69 (-4)),
    (⟨none,some 64,some 44,some 23,some 17⟩,.stop 7 2 27 (-3)),
    (⟨none,some 64,some 44,some 23,some 18⟩,.stop 7 2 34 (-4)),
    (⟨none,some 64,some 44,some 23,some 23⟩,.early 3 7 37 3 8 0),
    (⟨none,some 64,some 44,some 23,some 65⟩,.stop 7 2 35 (-4)),
    (⟨none,some 64,some 44,some 23,some 10⟩,.early 3 7 48 3 7 0),
    (⟨none,some 64,some 44,some 23,some 12⟩,.early 3 7 50 3 7 0),
    (⟨none,some 64,some 44,some 23,some 26⟩,.early 3 7 52 3 7 0)])
  (.leaf [(⟨none,some 64,some 47,some 23,some 30⟩,.stop 5 2 28 (-3))]))
  (.fork .l 50
  (.leaf [(⟨none,some 64,some 49,some 23,some 30⟩,.stop 7 2 24 (-3)),
    (⟨none,some 64,some 49,some 23,some 32⟩,.stop 7 2 45 (-9)),
    (⟨none,some 64,some 49,some 23,some 45⟩,.stop 5 2 53 6),
    (⟨none,some 64,some 49,some 23,some 46⟩,.stop 7 2 43 (-9)),
    (⟨none,some 64,some 49,some 23,some 48⟩,.stop 7 2 35 4),
    (⟨none,some 64,some 49,some 23,some 41⟩,.stop 7 2 30 (-4)),
    (⟨none,some 64,some 49,some 23,some 17⟩,.stop 7 2 25 (-3)),
    (⟨none,some 64,some 49,some 23,some 47⟩,.early 5 9 0 3 11 62)])
  (.leaf [(⟨none,some 64,some 50,some 23,some 30⟩,.stop 7 2 24 (-3)),
    (⟨none,some 64,some 50,some 23,some 48⟩,.drift 5 2 0 false 39 6),
    (⟨none,some 64,some 50,some 23,some 19⟩,.stop 7 2 63 (-4)),
    (⟨none,some 64,some 50,some 23,some 17⟩,.stop 7 2 25 (-3)),
    (⟨none,some 64,some 50,some 23,some 18⟩,.stop 7 2 32 (-4)),
    (⟨none,some 64,some 50,some 23,some 23⟩,.early 3 7 35 3 8 0),
    (⟨none,some 64,some 50,some 23,some 65⟩,.stop 7 2 33 (-4)),
    (⟨none,some 64,some 50,some 23,some 10⟩,.early 3 7 46 3 7 0),
    (⟨none,some 64,some 50,some 23,some 12⟩,.early 3 7 48 3 7 0),
    (⟨none,some 64,some 50,some 23,some 26⟩,.early 3 7 50 3 7 0)]))))

theorem midSet02p6OK : test .mid midSet02p6=true := by decide +kernel

def midSet02p7 : Tree :=
  (.fork .l 44
  (.fork .m 43
  (.fork .l 27
  (.fork .k 72
  (.fork .m 22
  (.leaf [(⟨none,some 71,some 8,some 8,some 22⟩,.early 3 2 53 5 2 18)])
  (.leaf [(⟨none,some 71,some 8,some 22,some 17⟩,.early 3 2 28 3 2 0)]))
  (.fork .l 8
  (.leaf [(⟨none,some 72,some 7,some 23,some 30⟩,.drift 5 2 6 false 103 0)])
  (.leaf [(⟨none,some 72,some 8,some 23,some 60⟩,.early 7 2 59 5 5 0),
    (⟨none,some 72,some 8,some 23,some 36⟩,.drift 7 2 7 false 131 1),
    (⟨none,some 72,some 8,some 23,some 38⟩,.drift 7 2 7 false 121 1),
    (⟨none,some 72,some 8,some 23,some 42⟩,.drift 5 2 6 false 118 0)])))
  (.fork .l 32
  (.fork .l 30
  (.leaf [(⟨none,some 71,some 27,some 23,some 47⟩,.stop 3 2 26 (-8))])
  (.leaf [(⟨none,some 71,some 30,some 23,some 47⟩,.early 3 2 12 3 2 4)]))
  (.fork .m 8
  (.leaf [(⟨none,some 71,some 32,some 7,some 45⟩,.early 5 2 16 5 2 6)])
  (.fork .m 22
  (.leaf [(⟨none,some 71,some 32,some 8,some 45⟩,.early 5 2 28 5 2 0)])
  (.leaf [(⟨none,some 71,some 32,some 22,some 17⟩,.drift 3 2 29 false 4 0),
    (⟨none,some 71,some 32,some 22,some 45⟩,.early 5 2 44 5 2 0)])))))
  (.fork .m 46
  (.fork .l 22
  (.fork .l 8
  (.leaf [(⟨none,some 71,some 7,some 43,some 17⟩,.early 5 2 18 5 2 4),
    (⟨none,some 71,some 7,some 43,some 50⟩,.early 1 5 0 3 3 36)])
  (.leaf [(⟨none,some 71,some 8,some 43,some 17⟩,.early 5 2 32 5 2 0),
    (⟨none,some 71,some 8,some 43,some 22⟩,.early 3 2 55 5 2 20)]))
  (.fork .l 23
  (.leaf [(⟨none,some 71,some 22,some 43,some 50⟩,.drift 3 3 35 false 9 0)])
  (.leaf [(⟨none,some 71,some 23,some 45,some 49⟩,.drift 3 2 13 false 8 0),
    (⟨none,some 71,some 23,some 45,some 50⟩,.drift 3 2 13 false 8 0),
    (⟨none,some 71,some 23,some 45,some 52⟩,.drift 5 2 11 false 15 0)])))
  (.fork .l 30
  (.fork .l 22
  (.leaf [(⟨none,some 71,some 8,some 58,some 22⟩,.early 3 2 55 5 2 20)])
  (.fork .m 52
  (.leaf [(⟨none,some 71,some 22,some 46,some 22⟩,.drift 5 2 14 false 6 0),
    (⟨none,some 71,some 22,some 46,some 47⟩,.drift 5 2 13 false 9 0),
    (⟨none,some 71,some 22,some 46,some 49⟩,.drift 3 2 11 false 8 0),
    (⟨none,some 71,some 22,some 46,some 50⟩,.drift 3 2 11 false 8 0)])
  (.leaf [(⟨none,some 71,some 22,some 52,some 22⟩,.drift 5 2 16 false 6 0),
    (⟨none,some 71,some 22,some 52,some 47⟩,.drift 5 2 13 false 11 0),
    (⟨none,some 71,some 22,some 52,some 50⟩,.drift 3 2 11 false 10 0)])))
  (.fork .m 52
  (.leaf [(⟨none,some 71,some 30,some 46,some 22⟩,.drift 5 2 14 false 6 0),
    (⟨none,some 71,some 30,some 46,some 47⟩,.drift 5 2 13 false 6 0),
    (⟨none,some 71,some 30,some 46,some 49⟩,.drift 3 2 11 false 5 0),
    (⟨none,some 71,some 30,some 46,some 50⟩,.drift 3 2 11 false 5 0)])
  (.leaf [(⟨none,some 71,some 30,some 52,some 22⟩,.drift 5 2 16 false 6 0),
    (⟨none,some 71,some 30,some 52,some 47⟩,.drift 5 2 13 false 8 0),
    (⟨none,some 71,some 30,some 52,some 50⟩,.drift 3 2 11 false 7 0)])))))
  (.fork .m 23
  (.fork .l 50
  (.fork .l 47
  (.leaf [(⟨none,some 71,some 44,some 22,some 17⟩,.drift 3 2 21 false 4 0),
    (⟨none,some 71,some 44,some 22,some 46⟩,.drift 3 2 11 false 10 0)])
  (.fork .l 49
  (.fork .m 22
  (.leaf [(⟨none,some 71,some 47,some 7,some 46⟩,.early 1 5 0 3 3 36)])
  (.leaf [(⟨none,some 71,some 47,some 22,some 17⟩,.drift 3 2 20 false 4 0),
    (⟨none,some 71,some 47,some 22,some 46⟩,.drift 3 3 35 false 9 0)]))
  (.leaf [(⟨none,some 71,some 49,some 22,some 17⟩,.drift 3 2 19 false 4 0),
    (⟨none,some 71,some 49,some 22,some 45⟩,.drift 3 2 11 false 8 0),
    (⟨none,some 71,some 49,some 22,some 46⟩,.drift 3 2 11 false 8 0)])))
  (.fork .m 22
  (.fork .m 8
  (.leaf [(⟨none,some 71,some 50,some 7,some 45⟩,.stop 5 2 30 (-6))])
  (.leaf [(⟨none,some 71,some 50,some 8,some 45⟩,.early 3 2 35 4 2 0)]))
  (.fork .l 60
  (.leaf [(⟨none,some 71,some 50,some 22,some 17⟩,.drift 3 2 19 false 4 0),
    (⟨none,some 71,some 50,some 22,some 45⟩,.drift 3 2 11 false 8 0),
    (⟨none,some 71,some 50,some 22,some 46⟩,.drift 3 2 11 false 8 0)])
  (.leaf [(⟨none,some 71,some 60,some 22,some 17⟩,.drift 3 2 35 false 4 0)]))))
  (.fork .l 58
  (.fork .l 51
  (.fork .l 49
  (.leaf [(⟨none,some 71,some 47,some 58,some 22⟩,.early 3 2 59 5 2 20)])
  (.leaf [(⟨none,some 71,some 49,some 23,some 45⟩,.drift 3 2 13 false 8 0),
    (⟨none,some 71,some 49,some 23,some 46⟩,.drift 3 2 13 false 8 0)]))
  (.fork .l 53
  (.leaf [(⟨none,some 71,some 51,some 23,some 45⟩,.drift 3 2 31 false 12 1)])
  (.leaf [(⟨none,some 71,some 53,some 23,some 47⟩,.stop 3 2 21 (-7))])))
  (.fork .m 58
  (.fork .k 71
  (.leaf [(⟨none,some 64,some 58,some 23,some 30⟩,.stop 5 2 48 (-7)),
    (⟨none,some 64,some 58,some 23,some 32⟩,.stop 5 2 46 (-7)),
    (⟨none,some 64,some 58,some 23,some 46⟩,.stop 5 2 44 (-7)),
    (⟨none,some 64,some 58,some 23,some 41⟩,.stop 3 7 67 (-6)),
    (⟨none,some 64,some 58,some 23,some 17⟩,.stop 7 2 67 (-6))])
  (.leaf [(⟨none,some 71,some 58,some 43,some 22⟩,.early 3 2 59 5 2 22)]))
  (.fork .l 60
  (.leaf [(⟨none,some 71,some 58,some 58,some 22⟩,.early 3 2 57 5 2 20)])
  (.leaf [(⟨none,some 71,some 60,some 58,some 22⟩,.early 3 2 47 5 2 20)]))))))

theorem midSet02p7OK : test .mid midSet02p7=true := by decide +kernel

def midSet02 : Tree := (.both (.both (.both midSet02p0 midSet02p1) (.both midSet02p2 midSet02p3)) (.both (.both midSet02p4 midSet02p5) (.both midSet02p6 midSet02p7)))

theorem midSet02OK : test .mid midSet02=true :=
  (combine (combine (combine midSet02p0OK midSet02p1OK) (combine midSet02p2OK midSet02p3OK)) (combine (combine midSet02p4OK midSet02p5OK) (combine midSet02p6OK midSet02p7OK)))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.midSet02p0OK
#print axioms Goldbach18.Tree65.midSet02p1OK
#print axioms Goldbach18.Tree65.midSet02p2OK
#print axioms Goldbach18.Tree65.midSet02p3OK
#print axioms Goldbach18.Tree65.midSet02p4OK
#print axioms Goldbach18.Tree65.midSet02p5OK
#print axioms Goldbach18.Tree65.midSet02p6OK
#print axioms Goldbach18.Tree65.midSet02p7OK
#print axioms Goldbach18.Tree65.midSet02OK
