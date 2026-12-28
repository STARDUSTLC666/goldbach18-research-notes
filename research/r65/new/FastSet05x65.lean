import Tree65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 RMask64

def fastSet05p0 : Tree :=
  (.fork .l 47
  (.fork .l 23
  (.fork .l 17
  (.fork .l 8
  (.leaf [(⟨some 50,none,some 5,some 23,some 54⟩,.early 7 2 23 8 2 0),
    (⟨some 50,none,some 5,some 23,some 58⟩,.early 7 2 43 7 3 0)])
  (.leaf [(⟨some 50,none,some 8,some 23,some 45⟩,.drift 2 2 8 false 4 0),
    (⟨some 50,none,some 8,some 23,some 54⟩,.stop 2 3 83 (-10))]))
  (.fork .l 19
  (.leaf [(⟨some 50,none,some 17,some 23,some 8⟩,.stop 2 7 44 1),
    (⟨some 50,none,some 17,some 23,some 54⟩,.early 2 2 41 4 3 0)])
  (.fork .l 22
  (.leaf [(⟨some 50,none,some 19,some 23,some 8⟩,.early 2 7 49 1 9 0),
    (⟨some 50,none,some 19,some 23,some 54⟩,.early 2 2 43 2 3 0),
    (⟨some 50,none,some 19,some 23,some 58⟩,.early 7 2 63 7 3 0)])
  (.leaf [(⟨some 50,none,some 22,some 23,some 54⟩,.early 2 2 75 5 2 0)]))))
  (.fork .g 52
  (.fork .m 43
  (.leaf [(⟨some 50,none,some 23,some 23,some 54⟩,.stop 2 2 77 (-11))])
  (.leaf [(⟨some 50,none,some 23,some 43,some 16⟩,.early 2 2 68 4 2 9),
    (⟨some 50,none,some 23,some 43,some 33⟩,.stop 2 2 16 1),
    (⟨some 50,none,some 23,some 43,some 54⟩,.stop 2 2 79 (-11)),
    (⟨some 50,none,some 23,some 43,some 56⟩,.stop 2 2 61 (-11)),
    (⟨some 50,none,some 23,some 43,some 67⟩,.early 2 2 81 4 2 6)]))
  (.fork .m 43
  (.leaf [(⟨some 52,none,some 23,some 19,some 8⟩,.early 2 5 47 1 7 0),
    (⟨some 52,none,some 23,some 19,some 19⟩,.stop 5 2 44 6),
    (⟨some 52,none,some 23,some 19,some 37⟩,.stop 5 2 43 7),
    (⟨some 52,none,some 23,some 19,some 47⟩,.stop 5 2 46 6),
    (⟨some 52,none,some 23,some 19,some 58⟩,.early 5 2 57 5 3 0),
    (⟨some 52,none,some 23,some 19,some 71⟩,.early 5 2 41 4 2 0)])
  (.fork .m 45
  (.leaf [(⟨some 52,none,some 23,some 43,some 16⟩,.early 2 2 68 4 2 9),
    (⟨some 52,none,some 23,some 43,some 19⟩,.stop 5 2 48 6),
    (⟨some 52,none,some 23,some 43,some 67⟩,.early 2 2 81 4 2 6)])
  (.leaf [(⟨some 52,none,some 23,some 45,some 67⟩,.early 5 2 62 7 2 22)])))))
  (.fork .l 71
  (.fork .l 58
  (.fork .l 49
  (.leaf [(⟨some 50,none,some 47,some 23,some 54⟩,.stop 2 3 79 (-10))])
  (.leaf [(⟨some 50,none,some 49,some 23,some 54⟩,.early 2 2 32 4 2 26)]))
  (.fork .g 52
  (.leaf [(⟨some 50,none,some 58,some 23,some 54⟩,.stop 2 3 85 (-10))])
  (.leaf [(⟨some 52,none,some 69,some 19,some 19⟩,.stop 7 2 46 2),
    (⟨some 52,none,some 69,some 19,some 25⟩,.drift 2 2 8 false 7 0),
    (⟨some 52,none,some 69,some 19,some 28⟩,.stop 5 2 48 8),
    (⟨some 52,none,some 69,some 19,some 35⟩,.stop 5 2 43 7),
    (⟨some 52,none,some 69,some 19,some 39⟩,.early 5 2 41 6 2 0),
    (⟨some 52,none,some 69,some 19,some 41⟩,.stop 7 2 44 3),
    (⟨some 52,none,some 69,some 19,some 42⟩,.stop 7 2 44 3),
    (⟨some 52,none,some 69,some 19,some 50⟩,.stop 2 2 16 1),
    (⟨some 52,none,some 69,some 19,some 51⟩,.stop 7 2 42 (-4)),
    (⟨some 52,none,some 69,some 19,some 52⟩,.stop 5 2 53 7),
    (⟨some 52,none,some 69,some 19,some 54⟩,.stop 5 2 41 7),
    (⟨some 52,none,some 69,some 19,some 55⟩,.early 5 2 40 5 2 0),
    (⟨some 52,none,some 69,some 19,some 62⟩,.stop 5 2 41 7),
    (⟨some 52,none,some 69,some 19,some 63⟩,.early 5 2 40 5 2 0),
    (⟨some 52,none,some 69,some 19,some 71⟩,.early 5 2 41 4 2 0),
    (⟨some 52,none,some 69,some 19,some 72⟩,.stop 2 2 41 6)])))
  (.fork .g 50
  (.fork .l 72
  (.leaf [(⟨some 49,none,some 71,some 23,some 3⟩,.stop 5 2 20 (-6)),
    (⟨some 49,none,some 71,some 23,some 22⟩,.early 7 2 43 7 3 0)])
  (.leaf [(⟨some 49,none,some 72,some 23,some 3⟩,.stop 5 2 20 (-6)),
    (⟨some 49,none,some 72,some 23,some 22⟩,.stop 7 2 51 7)]))
  (.fork .l 72
  (.leaf [(⟨some 50,none,some 71,some 23,some 8⟩,.early 1 8 0 7 2 56),
    (⟨some 50,none,some 71,some 23,some 14⟩,.stop 7 2 29 (-3)),
    (⟨some 50,none,some 71,some 23,some 54⟩,.early 1 9 0 7 3 60)])
  (.leaf [(⟨some 50,none,some 72,some 23,some 8⟩,.early 2 7 69 1 9 0),
    (⟨some 50,none,some 72,some 23,some 58⟩,.early 2 6 10 7 2 49)])))))

theorem fastSet05p0OK : test .fast fastSet05p0=true := by decide +kernel

def fastSet05p1 : Tree :=
  (.fork .l 32
  (.fork .l 23
  (.fork .l 8
  (.leaf [(⟨some 53,none,some 7,some 23,some 4⟩,.stop 7 2 68 9),
    (⟨some 53,none,some 7,some 23,some 33⟩,.stop 7 2 38 (-8)),
    (⟨some 53,none,some 7,some 23,some 41⟩,.stop 7 2 36 (-8))])
  (.fork .l 22
  (.leaf [(⟨some 53,none,some 8,some 23,some 45⟩,.stop 5 4 85 5),
    (⟨some 53,none,some 8,some 23,some 54⟩,.early 2 25 222 27 2 0),
    (⟨some 53,none,some 8,some 23,some 56⟩,.early 2 25 220 27 2 0)])
  (.leaf [(⟨some 53,none,some 22,some 23,some 4⟩,.stop 2 7 72 9),
    (⟨some 53,none,some 22,some 23,some 54⟩,.stop 2 7 72 9),
    (⟨some 53,none,some 22,some 23,some 56⟩,.stop 2 7 70 9)])))
  (.fork .l 30
  (.fork .m 45
  (.leaf [(⟨some 53,none,some 23,some 43,some 16⟩,.stop 2 5 50 7),
    (⟨some 53,none,some 23,some 43,some 17⟩,.stop 5 2 33 (-6)),
    (⟨some 53,none,some 23,some 43,some 19⟩,.stop 5 2 44 (-6)),
    (⟨some 53,none,some 23,some 43,some 67⟩,.stop 2 5 50 7)])
  (.leaf [(⟨some 53,none,some 23,some 45,some 8⟩,.stop 5 4 85 5),
    (⟨some 53,none,some 23,some 45,some 58⟩,.stop 5 4 75 5),
    (⟨some 53,none,some 23,some 45,some 60⟩,.stop 5 2 28 (-7)),
    (⟨some 53,none,some 23,some 45,some 67⟩,.early 4 3 0 2 5 50)]))
  (.leaf [(⟨some 53,none,some 30,some 23,some 56⟩,.early 5 5 42 7 2 59)])))
  (.fork .l 49
  (.fork .l 44
  (.leaf [(⟨some 53,none,some 32,some 23,some 56⟩,.early 5 5 42 7 2 57)])
  (.fork .l 47
  (.leaf [(⟨some 53,none,some 44,some 23,some 56⟩,.early 7 2 83 10 2 0)])
  (.leaf [(⟨some 53,none,some 47,some 23,some 54⟩,.early 2 25 182 27 2 0),
    (⟨some 53,none,some 47,some 23,some 56⟩,.early 2 25 180 27 2 0)])))
  (.fork .l 50
  (.leaf [(⟨some 53,none,some 49,some 23,some 8⟩,.early 5 4 0 2 7 56),
    (⟨some 53,none,some 49,some 23,some 58⟩,.early 5 4 0 2 7 58)])
  (.fork .l 58
  (.leaf [(⟨some 53,none,some 50,some 23,some 56⟩,.early 7 2 81 10 2 0)])
  (.leaf [(⟨some 53,none,some 58,some 23,some 45⟩,.stop 5 4 75 5),
    (⟨some 53,none,some 58,some 23,some 54⟩,.early 2 25 224 27 2 0),
    (⟨some 53,none,some 58,some 23,some 56⟩,.early 2 25 222 27 2 0)])))))

theorem fastSet05p1OK : test .fast fastSet05p1=true := by decide +kernel

def fastSet05p2 : Tree :=
  (.fork .m 25
  (.fork .l 8
  (.fork .m 23
  (.leaf [(⟨some 59,none,some 7,some 22,some 2⟩,.early 1 8 0 2 7 58),
    (⟨some 59,none,some 7,some 22,some 4⟩,.early 1 8 0 2 7 56),
    (⟨some 59,none,some 7,some 22,some 10⟩,.early 1 8 0 2 7 46),
    (⟨some 59,none,some 7,some 22,some 12⟩,.early 1 8 0 2 7 48),
    (⟨some 59,none,some 7,some 22,some 14⟩,.stop 2 7 64 9),
    (⟨some 59,none,some 7,some 22,some 15⟩,.stop 2 7 43 (-13)),
    (⟨some 59,none,some 7,some 22,some 16⟩,.stop 2 7 62 9),
    (⟨some 59,none,some 7,some 22,some 18⟩,.early 4 5 0 2 7 52),
    (⟨some 59,none,some 7,some 22,some 19⟩,.stop 2 7 54 6),
    (⟨some 59,none,some 7,some 22,some 20⟩,.early 6 3 0 2 7 58),
    (⟨some 59,none,some 7,some 22,some 26⟩,.early 1 8 0 2 7 58),
    (⟨some 59,none,some 7,some 22,some 28⟩,.early 1 8 0 2 7 56),
    (⟨some 59,none,some 7,some 22,some 29⟩,.early 5 4 0 2 7 56),
    (⟨some 59,none,some 7,some 22,some 35⟩,.early 1 8 0 2 7 56),
    (⟨some 59,none,some 7,some 22,some 37⟩,.early 5 4 0 2 7 54),
    (⟨some 59,none,some 7,some 22,some 39⟩,.early 1 8 0 2 7 48),
    (⟨some 59,none,some 7,some 22,some 55⟩,.stop 7 2 66 9),
    (⟨some 59,none,some 7,some 22,some 62⟩,.early 1 8 0 2 7 46),
    (⟨some 59,none,some 7,some 22,some 64⟩,.early 1 8 0 2 7 48),
    (⟨some 59,none,some 7,some 22,some 65⟩,.early 4 5 0 2 7 54),
    (⟨some 59,none,some 7,some 22,some 67⟩,.stop 2 7 62 9),
    (⟨some 59,none,some 7,some 22,some 69⟩,.stop 2 7 45 (-13)),
    (⟨some 59,none,some 7,some 22,some 71⟩,.stop 2 7 52 (-14)),
    (⟨some 59,none,some 7,some 22,some 72⟩,.stop 2 7 66 9)])
  (.leaf [(⟨some 59,none,some 7,some 23,some 4⟩,.stop 7 2 64 9),
    (⟨some 59,none,some 7,some 23,some 20⟩,.stop 2 7 56 8),
    (⟨some 59,none,some 7,some 23,some 29⟩,.stop 2 7 56 7),
    (⟨some 59,none,some 7,some 23,some 37⟩,.stop 2 7 54 7),
    (⟨some 59,none,some 7,some 23,some 54⟩,.stop 7 2 66 9),
    (⟨some 59,none,some 7,some 23,some 33⟩,.stop 7 2 36 (-8)),
    (⟨some 59,none,some 7,some 23,some 41⟩,.stop 7 2 34 (-8)),
    (⟨some 59,none,some 7,some 23,some 56⟩,.stop 7 2 64 9)]))
  (.fork .l 22
  (.leaf [(⟨some 59,none,some 8,some 23,some 54⟩,.early 2 25 220 27 2 0),
    (⟨some 59,none,some 8,some 23,some 56⟩,.early 2 25 218 27 2 0)])
  (.fork .l 23
  (.leaf [(⟨some 59,none,some 22,some 23,some 4⟩,.stop 2 7 68 9),
    (⟨some 59,none,some 22,some 23,some 54⟩,.stop 2 7 70 9),
    (⟨some 59,none,some 22,some 23,some 56⟩,.stop 2 7 68 9),
    (⟨some 59,none,some 22,some 23,some 20⟩,.stop 2 7 60 8),
    (⟨some 59,none,some 22,some 23,some 29⟩,.stop 2 7 60 7),
    (⟨some 59,none,some 22,some 23,some 37⟩,.stop 2 7 58 7)])
  (.leaf [(⟨some 59,none,some 23,some 8,some 49⟩,.early 5 4 0 2 7 54)]))))
  (.fork .m 32
  (.fork .m 30
  (.leaf [(⟨some 59,none,some 23,some 25,some 49⟩,.stop 7 2 36 6)])
  (.leaf [(⟨some 59,none,some 23,some 30,some 49⟩,.early 2 7 39 7 3 0)]))
  (.fork .m 41
  (.leaf [(⟨some 59,none,some 23,some 32,some 49⟩,.early 2 7 37 7 3 0)])
  (.fork .m 43
  (.leaf [(⟨some 59,none,some 23,some 41,some 7⟩,.stop 7 2 36 (-8))])
  (.leaf [(⟨some 59,none,some 23,some 43,some 5⟩,.stop 5 2 22 (-6))])))))

theorem fastSet05p2OK : test .fast fastSet05p2=true := by decide +kernel

def fastSet05p3 : Tree :=
  (.both (.fork .l 44
  (.fork .l 27
  (.fork .m 52
  (.fork .m 46
  (.leaf [(⟨some 59,none,some 23,some 45,some 60⟩,.stop 5 2 26 (-7)),
    (⟨some 59,none,some 23,some 45,some 24⟩,.stop 5 2 28 (-6)),
    (⟨some 59,none,some 23,some 45,some 58⟩,.stop 5 2 71 8),
    (⟨some 59,none,some 23,some 45,some 59⟩,.stop 5 2 26 (-6)),
    (⟨some 59,none,some 23,some 45,some 5⟩,.stop 2 5 32 (-10)),
    (⟨some 59,none,some 23,some 45,some 8⟩,.stop 5 2 81 8)])
  (.leaf [(⟨some 59,none,some 23,some 46,some 53⟩,.early 2 5 22 2 5 4),
    (⟨some 59,none,some 23,some 46,some 5⟩,.early 2 5 20 2 5 2)]))
  (.fork .m 58
  (.leaf [(⟨some 59,none,some 23,some 52,some 53⟩,.early 2 5 24 2 5 4),
    (⟨some 59,none,some 23,some 52,some 5⟩,.early 2 5 22 2 5 2)])
  (.leaf [(⟨some 59,none,some 23,some 58,some 49⟩,.early 5 4 0 2 7 56)])))
  (.fork .l 30
  (.leaf [(⟨some 59,none,some 27,some 23,some 45⟩,.stop 5 2 33 3)])
  (.fork .l 32
  (.leaf [(⟨some 59,none,some 30,some 23,some 56⟩,.early 5 5 42 7 2 57),
    (⟨some 59,none,some 30,some 23,some 29⟩,.early 2 7 43 3 7 0)])
  (.leaf [(⟨some 59,none,some 32,some 23,some 29⟩,.early 2 7 41 3 7 0),
    (⟨some 59,none,some 32,some 23,some 56⟩,.early 5 5 42 7 2 55)]))))
  (.fork .l 50
  (.fork .l 47
  (.leaf [(⟨some 59,none,some 44,some 23,some 29⟩,.early 2 7 33 3 7 0),
    (⟨some 59,none,some 44,some 23,some 56⟩,.early 5 5 42 7 2 47)])
  (.fork .l 49
  (.leaf [(⟨some 59,none,some 47,some 23,some 4⟩,.early 1 8 0 2 7 50),
    (⟨some 59,none,some 47,some 23,some 20⟩,.early 6 3 0 2 7 52),
    (⟨some 59,none,some 47,some 23,some 29⟩,.early 5 4 0 2 7 50),
    (⟨some 59,none,some 47,some 23,some 37⟩,.early 5 4 0 2 7 48),
    (⟨some 59,none,some 47,some 23,some 54⟩,.early 2 25 180 27 2 0),
    (⟨some 59,none,some 47,some 23,some 56⟩,.early 2 25 178 27 2 0)])
  (.leaf [(⟨some 59,none,some 49,some 23,some 8⟩,.early 5 4 0 2 7 54),
    (⟨some 59,none,some 49,some 23,some 58⟩,.early 5 4 0 2 7 56)])))
  (.fork .l 58
  (.fork .l 53
  (.leaf [(⟨some 59,none,some 50,some 23,some 29⟩,.early 2 7 31 3 7 0),
    (⟨some 59,none,some 50,some 23,some 56⟩,.early 5 5 42 7 2 45)])
  (.leaf [(⟨some 59,none,some 53,some 23,some 46⟩,.early 2 5 22 2 5 4),
    (⟨some 59,none,some 53,some 23,some 52⟩,.early 2 5 24 2 5 4)]))
  (.fork .l 60
  (.leaf [(⟨some 59,none,some 58,some 23,some 45⟩,.stop 5 2 71 8),
    (⟨some 59,none,some 58,some 23,some 54⟩,.early 2 25 222 27 2 0),
    (⟨some 59,none,some 58,some 23,some 56⟩,.early 2 25 220 27 2 0)])
  (.leaf [(⟨some 59,none,some 60,some 23,some 45⟩,.stop 5 2 26 (-7))]))))) (.fork .g 59
  (.leaf [(⟨some 23,some 64,none,none,some 4⟩,.early 3 2 19 2 2 38),
    (⟨some 23,some 64,none,none,some 22⟩,.early 2 4 34 2 6 8),
    (⟨some 23,some 64,none,none,some 33⟩,.drift 2 2 0 false 27 4),
    (⟨some 23,some 64,none,none,some 41⟩,.drift 2 2 0 false 25 4)])
  (.leaf [(⟨some 59,some 71,none,none,some 25⟩,.early 2 3 11 2 2 7),
    (⟨some 59,some 71,none,none,some 56⟩,.stop 2 3 42 6),
    (⟨some 59,some 71,none,none,some 65⟩,.stop 3 2 18 (-5)),
    (⟨some 59,some 71,none,none,some 43⟩,.drift 2 3 9 true 2 0),
    (⟨some 59,some 71,none,none,some 70⟩,.stop 2 3 19 (-9)),
    (⟨some 59,some 71,none,none,some 27⟩,.stop 2 3 29 (-7)),
    (⟨some 59,some 71,none,none,some 44⟩,.drift 2 3 9 true 2 0),
    (⟨some 59,some 71,none,none,some 36⟩,.early 2 4 9 2 3 11),
    (⟨some 59,some 71,none,none,some 38⟩,.early 2 4 11 2 3 11),
    (⟨some 59,some 71,none,none,some 40⟩,.stop 2 3 38 5)])))

theorem fastSet05p3OK : test .fast fastSet05p3=true := by decide +kernel

def fastSet05p4 : Tree :=
  (.fork .g 23
  (.leaf [(⟨some 13,some 64,none,some 23,some 17⟩,.stop 2 6 37 (-3)),
    (⟨some 13,some 64,none,some 23,some 65⟩,.stop 2 6 43 (-4)),
    (⟨some 13,some 64,none,some 23,some 67⟩,.early 2 6 45 3 5 63)])
  (.fork .m 17
  (.leaf [(⟨some 23,some 64,none,some 5,some 44⟩,.early 2 2 43 2 9 0),
    (⟨some 23,some 64,none,some 5,some 49⟩,.stop 3 5 71 (-12)),
    (⟨some 23,some 64,none,some 5,some 50⟩,.early 2 2 41 2 9 0),
    (⟨some 23,some 64,none,some 5,some 2⟩,.early 2 6 0 3 5 50),
    (⟨some 23,some 64,none,some 5,some 8⟩,.stop 2 2 56 (-8)),
    (⟨some 23,some 64,none,some 5,some 10⟩,.early 2 6 0 3 5 42),
    (⟨some 23,some 64,none,some 5,some 12⟩,.early 2 6 0 3 5 44),
    (⟨some 23,some 64,none,some 5,some 25⟩,.stop 5 2 24 (-6)),
    (⟨some 23,some 64,none,some 5,some 26⟩,.early 2 6 0 3 5 50),
    (⟨some 23,some 64,none,some 5,some 28⟩,.early 2 6 0 3 5 48),
    (⟨some 23,some 64,none,some 5,some 39⟩,.early 2 6 0 3 5 44),
    (⟨some 23,some 64,none,some 5,some 42⟩,.drift 5 2 0 false 39 6),
    (⟨some 23,some 64,none,some 5,some 48⟩,.early 5 2 41 5 3 0),
    (⟨some 23,some 64,none,some 5,some 51⟩,.early 2 6 0 3 5 46),
    (⟨some 23,some 64,none,some 5,some 58⟩,.stop 2 2 60 (-8)),
    (⟨some 23,some 64,none,some 5,some 62⟩,.early 2 6 0 3 5 42),
    (⟨some 23,some 64,none,some 5,some 64⟩,.early 2 6 0 3 5 44)])
  (.leaf [(⟨some 23,some 64,none,some 17,some 2⟩,.stop 2 2 36 (-7)),
    (⟨some 23,some 64,none,some 17,some 8⟩,.stop 2 3 55 (-6)),
    (⟨some 23,some 64,none,some 17,some 28⟩,.stop 2 2 34 (-7)),
    (⟨some 23,some 64,none,some 17,some 42⟩,.early 5 2 61 7 3 0),
    (⟨some 23,some 64,none,some 17,some 44⟩,.stop 2 2 17 (-3)),
    (⟨some 23,some 64,none,some 17,some 48⟩,.early 5 2 63 7 3 0),
    (⟨some 23,some 64,none,some 17,some 49⟩,.stop 2 2 15 (-3)),
    (⟨some 23,some 64,none,some 17,some 50⟩,.stop 2 2 15 (-3)),
    (⟨some 23,some 64,none,some 17,some 58⟩,.stop 2 3 57 (-6)),
    (⟨some 23,some 64,none,some 17,some 24⟩,.stop 5 2 76 9),
    (⟨some 23,some 64,none,some 17,some 25⟩,.stop 5 2 78 9),
    (⟨some 23,some 64,none,some 17,some 53⟩,.stop 5 2 76 9),
    (⟨some 23,some 64,none,some 17,some 59⟩,.stop 5 2 74 9),
    (⟨some 23,some 64,none,some 17,some 51⟩,.drift 2 2 23 false 94 0)])))

theorem fastSet05p4OK : test .fast fastSet05p4=true := by decide +kernel

def fastSet05p5 : Tree :=
  (.fork .m 45
  (.fork .g 25
  (.fork .m 23
  (.leaf [(⟨some 23,some 64,none,some 19,some 2⟩,.stop 2 2 49 (-7)),
    (⟨some 23,some 64,none,some 19,some 10⟩,.early 3 5 47 2 5 51),
    (⟨some 23,some 64,none,some 19,some 12⟩,.early 3 5 49 2 5 53),
    (⟨some 23,some 64,none,some 19,some 25⟩,.stop 5 2 44 (-6)),
    (⟨some 23,some 64,none,some 19,some 26⟩,.early 3 5 63 2 5 67),
    (⟨some 23,some 64,none,some 19,some 28⟩,.stop 2 2 47 (-7)),
    (⟨some 23,some 64,none,some 19,some 39⟩,.early 3 5 46 2 5 50),
    (⟨some 23,some 64,none,some 19,some 42⟩,.early 5 2 59 5 3 0),
    (⟨some 23,some 64,none,some 19,some 48⟩,.early 5 2 61 5 3 0),
    (⟨some 23,some 64,none,some 19,some 51⟩,.early 3 5 51 2 5 55),
    (⟨some 23,some 64,none,some 19,some 62⟩,.early 3 5 46 2 5 50),
    (⟨some 23,some 64,none,some 19,some 64⟩,.early 3 5 49 2 5 53),
    (⟨some 23,some 64,none,some 19,some 8⟩,.stop 2 2 76 (-8)),
    (⟨some 23,some 64,none,some 19,some 58⟩,.stop 2 2 80 (-8))])
  (.leaf [(⟨some 23,some 64,none,some 23,some 8⟩,.stop 2 2 54 (-8)),
    (⟨some 23,some 64,none,some 23,some 58⟩,.stop 2 2 58 (-8))]))
  (.fork .g 30
  (.leaf [(⟨some 25,some 64,none,some 23,some 5⟩,.stop 5 2 24 (-6)),
    (⟨some 25,some 64,none,some 23,some 14⟩,.stop 2 5 52 7),
    (⟨some 25,some 64,none,some 23,some 17⟩,.stop 5 2 33 (-6)),
    (⟨some 25,some 64,none,some 23,some 18⟩,.early 4 3 0 2 5 44),
    (⟨some 25,some 64,none,some 23,some 22⟩,.stop 2 5 60 7),
    (⟨some 25,some 64,none,some 23,some 65⟩,.early 4 3 0 2 5 46),
    (⟨some 25,some 64,none,some 23,some 3⟩,.stop 5 4 54 4),
    (⟨some 25,some 64,none,some 23,some 67⟩,.stop 2 5 50 7),
    (⟨some 25,some 64,none,some 23,some 16⟩,.stop 2 5 50 7),
    (⟨some 25,some 64,none,some 23,some 19⟩,.stop 5 2 44 (-6)),
    (⟨some 25,some 64,none,some 23,some 70⟩,.stop 5 4 49 5),
    (⟨some 25,some 64,none,some 23,some 41⟩,.stop 5 4 83 5),
    (⟨some 25,some 64,none,some 23,some 4⟩,.early 1 12 0 2 11 68),
    (⟨some 25,some 64,none,some 23,some 8⟩,.early 1 12 0 2 11 70),
    (⟨some 25,some 64,none,some 23,some 58⟩,.early 1 12 0 2 11 72)])
  (.leaf [(⟨some 30,some 64,none,some 23,some 17⟩,.stop 2 3 27 (-3)),
    (⟨some 30,some 64,none,some 23,some 41⟩,.early 2 6 70 2 8 0),
    (⟨some 30,some 64,none,some 23,some 3⟩,.early 3 5 52 2 7 0),
    (⟨some 30,some 64,none,some 23,some 22⟩,.early 2 6 82 2 3 23)])))
  (.fork .m 46
  (.leaf [(⟨some 23,some 64,none,some 45,some 8⟩,.early 2 3 39 4 2 0),
    (⟨some 23,some 64,none,some 45,some 58⟩,.early 2 3 41 4 2 0)])
  (.fork .m 52
  (.leaf [(⟨some 23,some 64,none,some 46,some 8⟩,.early 2 4 20 2 3 21),
    (⟨some 23,some 64,none,some 46,some 58⟩,.early 2 4 22 2 3 23)])
  (.leaf [(⟨some 23,some 64,none,some 52,some 8⟩,.early 2 4 20 2 3 23),
    (⟨some 23,some 64,none,some 52,some 58⟩,.early 2 4 22 2 3 25)]))))

theorem fastSet05p5OK : test .fast fastSet05p5=true := by decide +kernel

def fastSet05p6 : Tree :=
  (.fork .g 40
  (.fork .g 36
  (.fork .g 34
  (.leaf [(⟨some 32,some 64,none,some 23,some 17⟩,.stop 2 3 25 (-3)),
    (⟨some 32,some 64,none,some 23,some 41⟩,.early 2 6 68 2 8 0),
    (⟨some 32,some 64,none,some 23,some 3⟩,.early 3 5 50 2 7 0),
    (⟨some 32,some 64,none,some 23,some 22⟩,.early 2 6 80 2 3 21)])
  (.leaf [(⟨some 34,some 64,none,some 23,some 17⟩,.stop 2 6 33 (-3)),
    (⟨some 34,some 64,none,some 23,some 65⟩,.stop 2 6 39 (-4)),
    (⟨some 34,some 64,none,some 23,some 67⟩,.early 2 6 41 3 5 59)]))
  (.fork .g 38
  (.leaf [(⟨some 36,some 64,none,some 23,some 17⟩,.stop 2 6 31 (-3)),
    (⟨some 36,some 64,none,some 23,some 65⟩,.stop 2 6 37 (-4)),
    (⟨some 36,some 64,none,some 23,some 67⟩,.early 2 6 39 3 5 57)])
  (.leaf [(⟨some 38,some 64,none,some 23,some 41⟩,.early 2 6 52 2 8 0),
    (⟨some 38,some 64,none,some 23,some 67⟩,.early 2 6 43 3 5 67),
    (⟨some 38,some 64,none,some 23,some 33⟩,.early 2 6 54 2 8 0),
    (⟨some 38,some 64,none,some 23,some 14⟩,.early 2 6 55 3 5 79),
    (⟨some 38,some 64,none,some 23,some 16⟩,.early 2 6 52 3 5 76)])))
  (.fork .g 45
  (.fork .g 44
  (.leaf [(⟨some 40,some 64,none,some 23,some 14⟩,.early 3 2 14 5 2 54),
    (⟨some 40,some 64,none,some 23,some 41⟩,.early 2 6 54 2 8 0),
    (⟨some 40,some 64,none,some 23,some 67⟩,.early 3 2 14 5 2 52),
    (⟨some 40,some 64,none,some 23,some 16⟩,.early 3 2 14 5 2 52),
    (⟨some 40,some 64,none,some 23,some 33⟩,.early 2 6 56 2 8 0),
    (⟨some 40,some 64,none,some 23,some 22⟩,.early 5 2 132 8 5 0)])
  (.leaf [(⟨some 44,some 64,none,some 23,some 5⟩,.early 2 4 72 2 6 26),
    (⟨some 44,some 64,none,some 23,some 17⟩,.stop 2 2 17 (-3)),
    (⟨some 44,some 64,none,some 23,some 18⟩,.early 2 4 46 2 6 12),
    (⟨some 44,some 64,none,some 23,some 22⟩,.early 2 4 51 2 6 13),
    (⟨some 44,some 64,none,some 23,some 41⟩,.early 2 4 42 2 6 12),
    (⟨some 44,some 64,none,some 23,some 56⟩,.early 2 4 57 5 3 33),
    (⟨some 44,some 64,none,some 23,some 65⟩,.stop 2 2 23 (-4)),
    (⟨some 44,some 64,none,some 23,some 67⟩,.early 2 6 64 3 5 58),
    (⟨some 44,some 64,none,some 23,some 14⟩,.early 2 5 205 13 2 0),
    (⟨some 44,some 64,none,some 23,some 8⟩,.stop 2 2 106 (-9)),
    (⟨some 44,some 64,none,some 23,some 58⟩,.stop 2 2 90 (-9))]))
  (.fork .g 46
  (.leaf [(⟨some 45,some 64,none,some 23,some 3⟩,.early 2 6 0 3 5 48)])
  (.leaf [(⟨some 46,some 64,none,some 23,some 3⟩,.early 3 5 48 2 7 0)]))))

theorem fastSet05p6OK : test .fast fastSet05p6=true := by decide +kernel

def fastSet05p7 : Tree :=
  (.fork .k 50
  (.fork .k 28
  (.fork .k 24
  (.leaf [(⟨some 59,some 2,none,some 23,some 22⟩,.stop 5 2 49 (-1)),
    (⟨some 59,some 2,none,some 23,some 25⟩,.stop 5 2 24 (-6)),
    (⟨some 59,some 2,none,some 23,some 51⟩,.early 1 6 0 2 5 44),
    (⟨some 59,some 2,none,some 23,some 7⟩,.stop 5 2 54 7),
    (⟨some 59,some 2,none,some 23,some 29⟩,.stop 5 2 34 (-7)),
    (⟨some 59,some 2,none,some 23,some 20⟩,.stop 5 2 60 (-7)),
    (⟨some 59,some 2,none,some 23,some 37⟩,.stop 5 2 32 (-7)),
    (⟨some 59,some 2,none,some 23,some 8⟩,.early 1 12 0 2 11 80),
    (⟨some 59,some 2,none,some 23,some 58⟩,.early 1 12 0 2 11 82)])
  (.leaf [(⟨some 59,some 24,none,some 23,some 41⟩,.stop 5 2 28 (-6)),
    (⟨some 59,some 24,none,some 23,some 4⟩,.stop 3 4 63 (-12)),
    (⟨some 59,some 24,none,some 23,some 33⟩,.stop 5 2 30 (-6))]))
  (.fork .k 45
  (.leaf [(⟨some 59,some 28,none,some 23,some 22⟩,.stop 2 5 56 7),
    (⟨some 59,some 28,none,some 23,some 25⟩,.stop 5 2 22 (-6)),
    (⟨some 59,some 28,none,some 23,some 49⟩,.stop 5 2 59 (-9)),
    (⟨some 59,some 28,none,some 23,some 51⟩,.early 1 6 0 2 5 42),
    (⟨some 59,some 28,none,some 23,some 7⟩,.stop 5 2 52 7),
    (⟨some 59,some 28,none,some 23,some 29⟩,.stop 5 2 32 (-7)),
    (⟨some 59,some 28,none,some 23,some 20⟩,.stop 5 2 58 (-7)),
    (⟨some 59,some 28,none,some 23,some 37⟩,.stop 5 2 30 (-7)),
    (⟨some 59,some 28,none,some 23,some 33⟩,.stop 3 5 48 1),
    (⟨some 59,some 28,none,some 23,some 8⟩,.early 1 12 0 2 11 78),
    (⟨some 59,some 28,none,some 23,some 58⟩,.early 1 12 0 2 11 80)])
  (.fork .k 49
  (.leaf [(⟨some 59,some 45,none,some 23,some 7⟩,.stop 5 2 37 (-9))])
  (.leaf [(⟨some 59,some 49,none,some 23,some 8⟩,.stop 3 2 38 (-5)),
    (⟨some 59,some 49,none,some 23,some 25⟩,.stop 3 2 28 2),
    (⟨some 59,some 49,none,some 23,some 58⟩,.stop 3 2 28 (-5))]))))
  (.fork .g 50
  (.fork .g 49
  (.leaf [(⟨some 47,some 64,none,some 23,some 8⟩,.stop 2 2 56 (-8)),
    (⟨some 47,some 64,none,some 23,some 22⟩,.early 2 4 36 2 6 10),
    (⟨some 47,some 64,none,some 23,some 41⟩,.drift 2 2 0 false 27 4),
    (⟨some 47,some 64,none,some 23,some 4⟩,.early 2 2 61 5 2 0),
    (⟨some 47,some 64,none,some 23,some 58⟩,.stop 2 2 60 (-8)),
    (⟨some 47,some 64,none,some 23,some 33⟩,.drift 2 2 0 false 29 4)])
  (.leaf [(⟨some 49,some 64,none,some 23,some 5⟩,.early 4 2 10 3 2 25),
    (⟨some 49,some 64,none,some 23,some 14⟩,.early 4 2 10 3 2 72),
    (⟨some 49,some 64,none,some 23,some 17⟩,.stop 2 2 15 (-3)),
    (⟨some 49,some 64,none,some 23,some 18⟩,.early 3 2 23 3 3 0),
    (⟨some 49,some 64,none,some 23,some 65⟩,.stop 2 2 21 (-4)),
    (⟨some 49,some 64,none,some 23,some 3⟩,.stop 2 11 82 5)]))
  (.fork .g 53
  (.leaf [(⟨some 50,some 64,none,some 23,some 5⟩,.early 2 3 52 5 8 0),
    (⟨some 50,some 64,none,some 23,some 17⟩,.stop 2 2 15 (-3)),
    (⟨some 50,some 64,none,some 23,some 18⟩,.early 2 4 44 2 6 10),
    (⟨some 50,some 64,none,some 23,some 22⟩,.early 2 4 49 2 6 11),
    (⟨some 50,some 64,none,some 23,some 41⟩,.early 2 4 40 2 6 10),
    (⟨some 50,some 64,none,some 23,some 56⟩,.early 2 4 55 5 3 33),
    (⟨some 50,some 64,none,some 23,some 65⟩,.stop 2 2 21 (-4)),
    (⟨some 50,some 64,none,some 23,some 3⟩,.early 3 2 44 2 4 0),
    (⟨some 50,some 64,none,some 23,some 67⟩,.early 2 6 62 3 5 56),
    (⟨some 50,some 64,none,some 23,some 46⟩,.early 2 4 4 3 2 18),
    (⟨some 50,some 64,none,some 23,some 52⟩,.early 2 4 4 3 2 20),
    (⟨some 50,some 64,none,some 23,some 14⟩,.early 2 5 201 13 2 0)])
  (.fork .g 59
  (.leaf [(⟨some 53,some 64,none,some 23,some 22⟩,.stop 2 5 58 7),
    (⟨some 53,some 64,none,some 23,some 41⟩,.stop 5 4 79 5)])
  (.leaf [(⟨some 59,some 50,none,some 23,some 25⟩,.early 2 4 0 3 3 24)])))))

theorem fastSet05p7OK : test .fast fastSet05p7=true := by decide +kernel

def fastSet05 : Tree := (.both (.both (.both fastSet05p0 fastSet05p1) (.both fastSet05p2 fastSet05p3)) (.both (.both fastSet05p4 fastSet05p5) (.both fastSet05p6 fastSet05p7)))

theorem fastSet05OK : test .fast fastSet05=true :=
  (combine (combine (combine fastSet05p0OK fastSet05p1OK) (combine fastSet05p2OK fastSet05p3OK)) (combine (combine fastSet05p4OK fastSet05p5OK) (combine fastSet05p6OK fastSet05p7OK)))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.fastSet05p0OK
#print axioms Goldbach18.Tree65.fastSet05p1OK
#print axioms Goldbach18.Tree65.fastSet05p2OK
#print axioms Goldbach18.Tree65.fastSet05p3OK
#print axioms Goldbach18.Tree65.fastSet05p4OK
#print axioms Goldbach18.Tree65.fastSet05p5OK
#print axioms Goldbach18.Tree65.fastSet05p6OK
#print axioms Goldbach18.Tree65.fastSet05p7OK
#print axioms Goldbach18.Tree65.fastSet05OK
