import Tree65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 RMask64

def fastSet04p0 : Tree :=
  (.both (.fork .g 59
  (.leaf [(⟨some 53,none,some 23,none,some 14⟩,.stop 2 7 58 9),
    (⟨some 53,none,some 23,none,some 18⟩,.early 4 5 0 2 7 46),
    (⟨some 53,none,some 23,none,some 29⟩,.early 5 4 0 2 7 50),
    (⟨some 53,none,some 23,none,some 65⟩,.early 4 5 0 2 7 48),
    (⟨some 53,none,some 23,none,some 15⟩,.stop 2 7 39 (-13)),
    (⟨some 53,none,some 23,none,some 54⟩,.early 2 25 180 27 2 0),
    (⟨some 53,none,some 23,none,some 56⟩,.early 2 25 178 27 2 0)])
  (.leaf [(⟨some 59,none,some 23,none,some 17⟩,.stop 7 3 72 (-7)),
    (⟨some 59,none,some 23,none,some 18⟩,.early 4 5 0 2 7 44),
    (⟨some 59,none,some 23,none,some 65⟩,.early 4 5 0 2 7 46),
    (⟨some 59,none,some 23,none,some 2⟩,.early 1 8 0 2 7 50),
    (⟨some 59,none,some 23,none,some 4⟩,.early 1 8 0 2 7 48),
    (⟨some 59,none,some 23,none,some 10⟩,.early 1 8 0 2 7 38),
    (⟨some 59,none,some 23,none,some 12⟩,.early 1 8 0 2 7 40),
    (⟨some 59,none,some 23,none,some 14⟩,.stop 2 7 56 9),
    (⟨some 59,none,some 23,none,some 16⟩,.stop 2 7 54 9),
    (⟨some 59,none,some 23,none,some 19⟩,.stop 2 7 46 6),
    (⟨some 59,none,some 23,none,some 20⟩,.early 6 3 0 2 7 50),
    (⟨some 59,none,some 23,none,some 26⟩,.early 1 8 0 2 7 50),
    (⟨some 59,none,some 23,none,some 28⟩,.early 1 8 0 2 7 48),
    (⟨some 59,none,some 23,none,some 29⟩,.early 5 4 0 2 7 48),
    (⟨some 59,none,some 23,none,some 35⟩,.early 1 8 0 2 7 48),
    (⟨some 59,none,some 23,none,some 37⟩,.early 5 4 0 2 7 46),
    (⟨some 59,none,some 23,none,some 39⟩,.early 1 8 0 2 7 40),
    (⟨some 59,none,some 23,none,some 62⟩,.early 1 8 0 2 7 38),
    (⟨some 59,none,some 23,none,some 64⟩,.early 1 8 0 2 7 40),
    (⟨some 59,none,some 23,none,some 67⟩,.stop 2 7 54 9),
    (⟨some 59,none,some 23,none,some 15⟩,.stop 2 7 35 (-13)),
    (⟨some 59,none,some 23,none,some 55⟩,.stop 7 2 58 9),
    (⟨some 59,none,some 23,none,some 69⟩,.stop 2 7 37 (-13)),
    (⟨some 59,none,some 23,none,some 71⟩,.stop 2 7 44 (-14)),
    (⟨some 59,none,some 23,none,some 72⟩,.stop 2 7 58 9),
    (⟨some 59,none,some 23,none,some 54⟩,.early 2 25 178 27 2 0),
    (⟨some 59,none,some 23,none,some 56⟩,.early 2 25 176 27 2 0)])) (.fork .l 22
  (.leaf [(⟨some 13,none,some 8,some 23,some 45⟩,.drift 2 6 30 false 4 0),
    (⟨some 13,none,some 8,some 23,some 18⟩,.drift 2 2 3 false 110 4)])
  (.fork .l 23
  (.leaf [(⟨some 13,none,some 22,some 23,some 18⟩,.early 7 2 71 8 2 0)])
  (.leaf [(⟨some 13,none,some 23,some 43,some 16⟩,.early 2 2 80 4 2 9),
    (⟨some 13,none,some 23,some 43,some 19⟩,.early 5 2 53 6 2 0)]))))

theorem fastSet04p0OK : test .fast fastSet04p0=true := by decide +kernel

def fastSet04p1 : Tree :=
  (.fork .l 30
  (.fork .l 17
  (.fork .m 23
  (.fork .l 8
  (.leaf [(⟨some 23,none,some 7,some 17,some 24⟩,.stop 7 2 49 (-5)),
    (⟨some 23,none,some 7,some 17,some 27⟩,.stop 2 4 29 (-5)),
    (⟨some 23,none,some 7,some 17,some 46⟩,.stop 2 5 34 1),
    (⟨some 23,none,some 7,some 17,some 52⟩,.stop 2 5 36 1),
    (⟨some 23,none,some 7,some 17,some 53⟩,.stop 7 2 49 (-5)),
    (⟨some 23,none,some 7,some 17,some 59⟩,.stop 7 2 47 (-5))])
  (.leaf [(⟨some 23,none,some 8,some 19,some 46⟩,.early 2 5 45 1 7 0),
    (⟨some 23,none,some 8,some 19,some 52⟩,.early 2 5 47 1 7 0)]))
  (.fork .l 7
  (.leaf [(⟨some 23,none,some 5,some 43,some 47⟩,.early 2 2 10 2 2 2)])
  (.leaf [(⟨some 23,none,some 7,some 23,some 46⟩,.early 2 6 9 2 5 36),
    (⟨some 23,none,some 7,some 23,some 52⟩,.early 2 6 9 2 5 40)])))
  (.fork .g 23
  (.fork .m 46
  (.leaf [(⟨some 13,none,some 23,some 45,some 67⟩,.early 5 2 74 7 2 22),
    (⟨some 13,none,some 23,some 45,some 8⟩,.drift 2 2 3 false 132 4),
    (⟨some 13,none,some 23,some 45,some 58⟩,.drift 2 2 3 false 104 4)])
  (.fork .m 52
  (.leaf [(⟨some 13,none,some 23,some 46,some 15⟩,.early 2 6 33 7 2 56)])
  (.leaf [(⟨some 13,none,some 23,some 52,some 15⟩,.early 2 6 35 7 2 56)])))
  (.fork .l 19
  (.leaf [(⟨some 23,none,some 17,some 43,some 6⟩,.early 5 2 34 7 2 2),
    (⟨some 23,none,some 17,some 43,some 31⟩,.early 5 2 34 7 2 4),
    (⟨some 23,none,some 17,some 43,some 35⟩,.early 2 4 36 2 6 0),
    (⟨some 23,none,some 17,some 43,some 38⟩,.early 5 2 39 8 2 0),
    (⟨some 23,none,some 17,some 43,some 40⟩,.early 5 2 41 8 2 0),
    (⟨some 23,none,some 17,some 43,some 47⟩,.drift 2 2 0 false 26 4),
    (⟨some 23,none,some 17,some 43,some 66⟩,.early 5 2 51 7 3 0),
    (⟨some 23,none,some 17,some 43,some 68⟩,.early 5 2 49 7 3 0)])
  (.leaf [(⟨some 23,none,some 19,some 43,some 13⟩,.early 5 2 53 6 2 0),
    (⟨some 23,none,some 19,some 43,some 24⟩,.stop 5 2 44 (-6)),
    (⟨some 23,none,some 19,some 43,some 27⟩,.stop 2 2 19 (-5)),
    (⟨some 23,none,some 19,some 43,some 34⟩,.early 5 2 49 6 2 0),
    (⟨some 23,none,some 19,some 43,some 35⟩,.early 2 4 38 2 4 0),
    (⟨some 23,none,some 19,some 43,some 36⟩,.early 5 2 47 6 2 0),
    (⟨some 23,none,some 19,some 43,some 38⟩,.early 5 2 41 6 2 0),
    (⟨some 23,none,some 19,some 43,some 40⟩,.early 5 2 43 6 2 0),
    (⟨some 23,none,some 19,some 43,some 44⟩,.stop 5 2 48 6),
    (⟨some 23,none,some 19,some 43,some 47⟩,.early 2 2 28 2 2 0),
    (⟨some 23,none,some 19,some 43,some 49⟩,.stop 2 2 16 3),
    (⟨some 23,none,some 19,some 43,some 50⟩,.stop 5 2 46 6),
    (⟨some 23,none,some 19,some 43,some 53⟩,.stop 5 2 44 (-6)),
    (⟨some 23,none,some 19,some 43,some 59⟩,.stop 5 2 42 (-6)),
    (⟨some 23,none,some 19,some 43,some 66⟩,.early 5 2 49 5 3 0),
    (⟨some 23,none,some 19,some 43,some 68⟩,.early 5 2 47 5 3 0),
    (⟨some 23,none,some 19,some 43,some 70⟩,.stop 2 4 37 6)]))))
  (.fork .l 58
  (.fork .g 23
  (.fork .l 47
  (.leaf [(⟨some 13,none,some 30,some 23,some 56⟩,.stop 7 2 196 (-15))])
  (.leaf [(⟨some 13,none,some 47,some 23,some 16⟩,.early 2 2 80 4 2 9)]))
  (.fork .m 19
  (.leaf [(⟨some 23,none,some 47,some 5,some 43⟩,.early 2 2 10 2 2 2)])
  (.leaf [(⟨some 23,none,some 47,some 19,some 43⟩,.early 2 2 28 2 2 0),
    (⟨some 23,none,some 47,some 19,some 45⟩,.stop 2 2 16 3),
    (⟨some 23,none,some 47,some 19,some 46⟩,.stop 5 2 44 6),
    (⟨some 23,none,some 47,some 19,some 52⟩,.stop 5 2 46 6)])))
  (.fork .m 19
  (.fork .l 69
  (.leaf [(⟨some 23,none,some 58,some 5,some 46⟩,.drift 5 2 0 false 35 6),
    (⟨some 23,none,some 58,some 5,some 52⟩,.drift 5 2 0 false 37 6)])
  (.leaf [(⟨some 23,none,some 69,some 17,some 52⟩,.stop 2 2 18 1)]))
  (.fork .g 23
  (.leaf [(⟨some 13,none,some 58,some 23,some 18⟩,.drift 2 2 3 false 92 4),
    (⟨some 13,none,some 58,some 23,some 45⟩,.drift 2 2 3 false 102 4)])
  (.leaf [(⟨some 23,none,some 58,some 19,some 46⟩,.early 5 2 55 5 3 0),
    (⟨some 23,none,some 58,some 19,some 52⟩,.early 5 2 57 5 3 0)])))))

theorem fastSet04p1OK : test .fast fastSet04p1=true := by decide +kernel

def fastSet04p2 : Tree :=
  (.fork .l 58
  (.fork .g 32
  (.fork .l 23
  (.fork .l 8
  (.leaf [(⟨some 30,none,some 7,some 23,some 14⟩,.early 2 6 33 7 2 38)])
  (.leaf [(⟨some 30,none,some 8,some 23,some 45⟩,.drift 2 3 20 false 4 0),
    (⟨some 30,none,some 8,some 23,some 54⟩,.stop 2 2 97 (-11)),
    (⟨some 30,none,some 8,some 23,some 56⟩,.stop 2 2 93 (-11))]))
  (.fork .l 47
  (.leaf [(⟨some 30,none,some 23,some 43,some 18⟩,.early 2 6 58 2 8 0),
    (⟨some 30,none,some 23,some 43,some 33⟩,.stop 2 3 28 1),
    (⟨some 30,none,some 23,some 43,some 67⟩,.early 2 2 85 4 2 6)])
  (.leaf [(⟨some 30,none,some 47,some 23,some 56⟩,.stop 2 2 85 (-11)),
    (⟨some 30,none,some 47,some 23,some 67⟩,.early 2 2 85 4 2 6),
    (⟨some 30,none,some 47,some 23,some 54⟩,.stop 2 2 89 (-11))])))
  (.fork .l 23
  (.fork .l 8
  (.leaf [(⟨some 32,none,some 7,some 23,some 14⟩,.early 2 6 33 7 2 38)])
  (.leaf [(⟨some 32,none,some 8,some 23,some 45⟩,.drift 2 3 18 false 4 0),
    (⟨some 32,none,some 8,some 23,some 54⟩,.stop 2 2 95 (-11)),
    (⟨some 32,none,some 8,some 23,some 56⟩,.stop 2 2 91 (-11))]))
  (.fork .l 47
  (.leaf [(⟨some 32,none,some 23,some 43,some 18⟩,.early 2 6 56 2 8 0),
    (⟨some 32,none,some 23,some 43,some 33⟩,.stop 2 3 26 1),
    (⟨some 32,none,some 23,some 43,some 67⟩,.early 2 2 83 4 2 6)])
  (.leaf [(⟨some 32,none,some 47,some 23,some 56⟩,.stop 2 2 83 (-11)),
    (⟨some 32,none,some 47,some 23,some 67⟩,.early 2 2 83 4 2 6),
    (⟨some 32,none,some 47,some 23,some 54⟩,.stop 2 2 87 (-11))]))))
  (.fork .g 30
  (.fork .m 19
  (.fork .m 17
  (.leaf [(⟨some 23,none,some 71,some 5,some 46⟩,.early 5 2 19 4 2 0),
    (⟨some 23,none,some 71,some 5,some 52⟩,.early 5 2 21 4 2 0)])
  (.leaf [(⟨some 23,none,some 71,some 17,some 27⟩,.stop 2 2 41 (-6)),
    (⟨some 23,none,some 71,some 17,some 46⟩,.early 2 2 37 2 3 0),
    (⟨some 23,none,some 71,some 17,some 52⟩,.early 2 2 39 2 3 0)]))
  (.fork .l 71
  (.leaf [(⟨some 23,none,some 69,some 19,some 52⟩,.stop 5 2 55 7)])
  (.leaf [(⟨some 23,none,some 71,some 19,some 46⟩,.early 5 2 39 4 2 0),
    (⟨some 23,none,some 71,some 19,some 52⟩,.early 5 2 41 4 2 0)])))
  (.fork .g 32
  (.fork .l 69
  (.leaf [(⟨some 30,none,some 58,some 23,some 45⟩,.early 2 6 66 2 8 0),
    (⟨some 30,none,some 58,some 23,some 54⟩,.stop 2 2 101 (-11)),
    (⟨some 30,none,some 58,some 23,some 56⟩,.stop 2 2 97 (-11))])
  (.leaf [(⟨some 30,none,some 69,some 23,some 16⟩,.stop 7 2 79 10),
    (⟨some 30,none,some 69,some 23,some 54⟩,.early 2 5 26 7 2 80),
    (⟨some 30,none,some 69,some 23,some 56⟩,.early 5 2 84 7 2 72),
    (⟨some 30,none,some 69,some 23,some 67⟩,.stop 2 2 94 7)]))
  (.leaf [(⟨some 32,none,some 58,some 23,some 45⟩,.early 2 6 64 2 8 0),
    (⟨some 32,none,some 58,some 23,some 54⟩,.stop 2 2 99 (-11)),
    (⟨some 32,none,some 58,some 23,some 56⟩,.stop 2 2 95 (-11))]))))

theorem fastSet04p2OK : test .fast fastSet04p2=true := by decide +kernel

def fastSet04p3 : Tree :=
  (.fork .g 36
  (.fork .l 30
  (.fork .m 45
  (.fork .l 22
  (.leaf [(⟨some 34,none,some 8,some 23,some 45⟩,.drift 2 6 26 false 4 0),
    (⟨some 34,none,some 8,some 23,some 18⟩,.drift 2 2 3 false 106 4)])
  (.fork .l 23
  (.leaf [(⟨some 34,none,some 22,some 23,some 18⟩,.early 7 2 67 8 2 0)])
  (.leaf [(⟨some 34,none,some 23,some 43,some 16⟩,.early 2 2 76 4 2 9),
    (⟨some 34,none,some 23,some 43,some 19⟩,.early 5 2 49 6 2 0)])))
  (.fork .m 46
  (.leaf [(⟨some 34,none,some 23,some 45,some 67⟩,.early 5 2 70 7 2 22),
    (⟨some 34,none,some 23,some 45,some 8⟩,.drift 2 2 3 false 128 4),
    (⟨some 34,none,some 23,some 45,some 58⟩,.drift 2 2 3 false 100 4)])
  (.fork .m 52
  (.leaf [(⟨some 34,none,some 23,some 46,some 15⟩,.early 2 6 29 7 2 52)])
  (.leaf [(⟨some 34,none,some 23,some 52,some 15⟩,.early 2 6 31 7 2 52)]))))
  (.fork .l 58
  (.fork .l 47
  (.leaf [(⟨some 34,none,some 30,some 23,some 56⟩,.stop 7 2 192 (-15))])
  (.leaf [(⟨some 34,none,some 47,some 23,some 16⟩,.early 2 2 76 4 2 9)]))
  (.fork .g 34
  (.leaf [(⟨some 32,none,some 69,some 23,some 16⟩,.stop 7 2 77 10),
    (⟨some 32,none,some 69,some 23,some 54⟩,.early 2 5 24 7 2 78)])
  (.leaf [(⟨some 34,none,some 58,some 23,some 18⟩,.drift 2 2 3 false 88 4),
    (⟨some 34,none,some 58,some 23,some 45⟩,.drift 2 2 3 false 98 4)]))))
  (.fork .m 43
  (.fork .l 30
  (.fork .l 22
  (.leaf [(⟨some 36,none,some 8,some 23,some 45⟩,.drift 2 6 24 false 4 0),
    (⟨some 36,none,some 8,some 23,some 18⟩,.drift 2 2 3 false 104 4)])
  (.leaf [(⟨some 36,none,some 22,some 23,some 18⟩,.early 7 2 65 8 2 0)]))
  (.fork .l 47
  (.leaf [(⟨some 36,none,some 30,some 23,some 56⟩,.stop 7 2 190 (-15))])
  (.fork .l 58
  (.leaf [(⟨some 36,none,some 47,some 23,some 16⟩,.early 2 2 74 4 2 9)])
  (.leaf [(⟨some 36,none,some 58,some 23,some 18⟩,.drift 2 2 3 false 86 4),
    (⟨some 36,none,some 58,some 23,some 45⟩,.drift 2 2 3 false 96 4)]))))
  (.fork .m 46
  (.fork .m 45
  (.leaf [(⟨some 36,none,some 23,some 43,some 16⟩,.early 2 2 74 4 2 9),
    (⟨some 36,none,some 23,some 43,some 19⟩,.early 5 2 47 6 2 0)])
  (.leaf [(⟨some 36,none,some 23,some 45,some 67⟩,.early 5 2 68 7 2 22),
    (⟨some 36,none,some 23,some 45,some 8⟩,.drift 2 2 3 false 126 4),
    (⟨some 36,none,some 23,some 45,some 58⟩,.drift 2 2 3 false 98 4)]))
  (.fork .m 52
  (.leaf [(⟨some 36,none,some 23,some 46,some 15⟩,.early 2 6 27 7 2 50)])
  (.leaf [(⟨some 36,none,some 23,some 52,some 15⟩,.early 2 6 29 7 2 50)])))))

theorem fastSet04p3OK : test .fast fastSet04p3=true := by decide +kernel

def fastSet04p4 : Tree :=
  (.fork .l 30
  (.fork .g 40
  (.fork .l 22
  (.fork .l 8
  (.leaf [(⟨some 38,none,some 7,some 23,some 14⟩,.early 7 3 38 2 7 29)])
  (.leaf [(⟨some 38,none,some 8,some 23,some 16⟩,.early 2 2 82 4 2 9),
    (⟨some 38,none,some 8,some 23,some 45⟩,.early 2 6 58 2 8 0)]))
  (.fork .l 23
  (.leaf [(⟨some 38,none,some 22,some 23,some 54⟩,.early 2 2 73 5 2 0),
    (⟨some 38,none,some 22,some 23,some 56⟩,.early 2 2 71 5 2 0)])
  (.fork .m 45
  (.leaf [(⟨some 38,none,some 23,some 43,some 14⟩,.early 2 2 83 4 2 10),
    (⟨some 38,none,some 23,some 43,some 16⟩,.early 2 2 78 4 2 9),
    (⟨some 38,none,some 23,some 43,some 18⟩,.early 2 6 40 2 8 0),
    (⟨some 38,none,some 23,some 43,some 19⟩,.early 5 2 41 6 2 0),
    (⟨some 38,none,some 23,some 43,some 65⟩,.early 2 6 42 2 8 0),
    (⟨some 38,none,some 23,some 43,some 67⟩,.early 2 2 75 4 2 6)])
  (.leaf [(⟨some 38,none,some 23,some 45,some 8⟩,.early 2 6 58 2 8 0),
    (⟨some 38,none,some 23,some 45,some 58⟩,.early 2 6 48 2 8 0),
    (⟨some 38,none,some 23,some 45,some 67⟩,.early 2 6 46 2 8 0)]))))
  (.fork .g 43
  (.fork .l 23
  (.fork .l 22
  (.leaf [(⟨some 40,none,some 8,some 23,some 45⟩,.early 2 6 60 2 8 0),
    (⟨some 40,none,some 8,some 23,some 54⟩,.stop 2 3 83 (-10)),
    (⟨some 40,none,some 8,some 23,some 56⟩,.stop 2 3 81 (-10))])
  (.leaf [(⟨some 40,none,some 22,some 23,some 54⟩,.early 2 2 75 5 2 0),
    (⟨some 40,none,some 22,some 23,some 56⟩,.early 2 2 73 5 2 0)]))
  (.fork .m 45
  (.leaf [(⟨some 40,none,some 23,some 43,some 18⟩,.early 2 6 42 2 8 0),
    (⟨some 40,none,some 23,some 43,some 19⟩,.early 5 2 43 6 2 0),
    (⟨some 40,none,some 23,some 43,some 65⟩,.early 2 6 44 2 8 0)])
  (.leaf [(⟨some 40,none,some 23,some 45,some 8⟩,.early 2 6 60 2 8 0),
    (⟨some 40,none,some 23,some 45,some 58⟩,.early 2 6 50 2 8 0),
    (⟨some 40,none,some 23,some 45,some 67⟩,.early 2 6 48 2 8 0)])))
  (.fork .m 19
  (.leaf [(⟨some 43,none,some 23,some 5,some 27⟩,.stop 2 2 19 (-3)),
    (⟨some 43,none,some 23,some 5,some 47⟩,.early 2 2 10 2 2 2)])
  (.leaf [(⟨some 43,none,some 23,some 19,some 27⟩,.stop 2 2 19 (-5)),
    (⟨some 43,none,some 23,some 19,some 47⟩,.early 2 2 28 2 2 0)]))))
  (.fork .l 49
  (.fork .l 44
  (.fork .l 32
  (.leaf [(⟨some 40,none,some 30,some 23,some 56⟩,.early 7 2 83 7 5 0)])
  (.leaf [(⟨some 40,none,some 32,some 23,some 56⟩,.early 7 2 81 7 5 0)]))
  (.fork .l 47
  (.leaf [(⟨some 40,none,some 44,some 23,some 56⟩,.early 7 2 73 7 5 0)])
  (.leaf [(⟨some 40,none,some 47,some 23,some 54⟩,.stop 2 3 79 (-10)),
    (⟨some 40,none,some 47,some 23,some 56⟩,.stop 2 2 77 (-11))])))
  (.fork .g 40
  (.fork .l 58
  (.leaf [(⟨some 38,none,some 49,some 23,some 54⟩,.early 2 2 30 4 2 26)])
  (.leaf [(⟨some 38,none,some 58,some 23,some 45⟩,.early 2 6 48 2 8 0)]))
  (.fork .l 50
  (.leaf [(⟨some 40,none,some 49,some 23,some 54⟩,.early 2 2 32 4 2 26)])
  (.fork .l 58
  (.leaf [(⟨some 40,none,some 50,some 23,some 56⟩,.early 7 2 71 7 5 0)])
  (.leaf [(⟨some 40,none,some 58,some 23,some 45⟩,.early 2 6 50 2 8 0),
    (⟨some 40,none,some 58,some 23,some 54⟩,.stop 2 3 85 (-10)),
    (⟨some 40,none,some 58,some 23,some 56⟩,.stop 2 3 83 (-10))]))))))

theorem fastSet04p4OK : test .fast fastSet04p4=true := by decide +kernel

def fastSet04p5 : Tree :=
  (.fork .l 32
  (.fork .l 23
  (.fork .l 19
  (.fork .l 7
  (.leaf [(⟨some 44,none,some 5,some 23,some 3⟩,.early 2 6 2 5 3 20),
    (⟨some 44,none,some 5,some 23,some 54⟩,.early 7 2 25 8 2 0),
    (⟨some 44,none,some 5,some 23,some 58⟩,.early 7 2 45 7 3 0)])
  (.fork .l 8
  (.leaf [(⟨some 44,none,some 7,some 23,some 3⟩,.early 1 7 0 5 3 50)])
  (.leaf [(⟨some 44,none,some 8,some 23,some 45⟩,.drift 2 2 10 false 4 0),
    (⟨some 44,none,some 8,some 23,some 54⟩,.stop 2 3 85 (-10))])))
  (.fork .g 45
  (.fork .l 22
  (.leaf [(⟨some 44,none,some 19,some 23,some 3⟩,.early 2 6 0 5 3 38),
    (⟨some 44,none,some 19,some 23,some 8⟩,.early 2 7 51 1 9 0),
    (⟨some 44,none,some 19,some 23,some 43⟩,.stop 5 2 50 6),
    (⟨some 44,none,some 19,some 23,some 54⟩,.early 2 2 45 2 3 0),
    (⟨some 44,none,some 19,some 23,some 58⟩,.early 7 2 65 7 3 0)])
  (.leaf [(⟨some 44,none,some 22,some 23,some 54⟩,.early 2 2 77 5 2 0)]))
  (.leaf [(⟨some 45,none,some 22,some 23,some 4⟩,.early 7 2 81 7 3 0),
    (⟨some 45,none,some 22,some 23,some 14⟩,.early 2 3 9 7 2 45),
    (⟨some 45,none,some 22,some 23,some 16⟩,.early 2 3 9 7 2 43),
    (⟨some 45,none,some 22,some 23,some 67⟩,.early 2 3 9 7 2 43),
    (⟨some 45,none,some 22,some 23,some 70⟩,.early 5 2 23 4 2 0)])))
  (.fork .g 45
  (.fork .m 46
  (.fork .m 43
  (.leaf [(⟨some 44,none,some 23,some 23,some 54⟩,.stop 2 2 79 (-11))])
  (.leaf [(⟨some 44,none,some 23,some 43,some 16⟩,.early 2 2 70 4 2 9),
    (⟨some 44,none,some 23,some 43,some 19⟩,.stop 5 2 50 6),
    (⟨some 44,none,some 23,some 43,some 33⟩,.stop 2 2 18 1),
    (⟨some 44,none,some 23,some 43,some 54⟩,.stop 2 2 81 (-11)),
    (⟨some 44,none,some 23,some 43,some 56⟩,.stop 2 2 63 (-11)),
    (⟨some 44,none,some 23,some 43,some 67⟩,.early 2 2 83 4 2 6)]))
  (.fork .m 52
  (.leaf [(⟨some 44,none,some 23,some 46,some 15⟩,.early 7 3 39 2 7 10)])
  (.leaf [(⟨some 44,none,some 23,some 52,some 15⟩,.early 7 3 39 2 7 10)])))
  (.fork .m 46
  (.leaf [(⟨some 45,none,some 23,some 19,some 27⟩,.stop 2 2 21 2),
    (⟨some 45,none,some 23,some 19,some 47⟩,.stop 2 2 16 3),
    (⟨some 45,none,some 23,some 19,some 60⟩,.stop 2 2 23 4)])
  (.fork .m 52
  (.leaf [(⟨some 45,none,some 23,some 46,some 60⟩,.early 2 2 51 4 3 0)])
  (.leaf [(⟨some 45,none,some 23,some 52,some 60⟩,.early 2 2 53 4 3 0)])))))
  (.fork .l 49
  (.fork .g 44
  (.leaf [(⟨some 43,none,some 47,some 23,some 5⟩,.early 2 2 10 2 2 2),
    (⟨some 43,none,some 47,some 23,some 14⟩,.early 2 2 66 3 2 0),
    (⟨some 43,none,some 47,some 23,some 16⟩,.early 2 2 64 3 2 0),
    (⟨some 43,none,some 47,some 23,some 18⟩,.drift 2 2 0 false 15 4),
    (⟨some 43,none,some 47,some 23,some 19⟩,.early 2 2 28 2 2 0),
    (⟨some 43,none,some 47,some 23,some 54⟩,.stop 2 3 62 (-11)),
    (⟨some 43,none,some 47,some 23,some 56⟩,.stop 2 3 58 (-11)),
    (⟨some 43,none,some 47,some 23,some 65⟩,.drift 2 2 0 false 17 4),
    (⟨some 43,none,some 47,some 23,some 67⟩,.early 2 2 64 3 2 0)])
  (.fork .l 47
  (.leaf [(⟨some 44,none,some 32,some 23,some 3⟩,.early 2 6 4 5 2 55)])
  (.leaf [(⟨some 44,none,some 47,some 23,some 54⟩,.stop 2 3 81 (-10))])))
  (.fork .l 58
  (.fork .g 44
  (.leaf [(⟨some 43,none,some 49,some 23,some 4⟩,.early 3 2 1 2 2 12),
    (⟨some 43,none,some 49,some 23,some 8⟩,.drift 2 2 0 false 33 4),
    (⟨some 43,none,some 49,some 23,some 54⟩,.early 2 2 13 3 2 0),
    (⟨some 43,none,some 49,some 23,some 58⟩,.drift 2 2 0 false 23 4),
    (⟨some 43,none,some 49,some 23,some 67⟩,.drift 2 2 0 false 21 4)])
  (.leaf [(⟨some 44,none,some 49,some 23,some 54⟩,.early 2 2 34 4 2 26)]))
  (.fork .l 71
  (.leaf [(⟨some 44,none,some 58,some 23,some 54⟩,.stop 2 2 95 (-11))])
  (.fork .l 72
  (.leaf [(⟨some 44,none,some 71,some 23,some 8⟩,.early 1 8 0 7 2 58),
    (⟨some 44,none,some 71,some 23,some 14⟩,.stop 7 2 31 (-3)),
    (⟨some 44,none,some 71,some 23,some 54⟩,.early 1 9 0 7 3 62),
    (⟨some 44,none,some 71,some 23,some 58⟩,.stop 7 2 82 9)])
  (.leaf [(⟨some 44,none,some 72,some 23,some 3⟩,.early 2 8 0 7 3 62),
    (⟨some 44,none,some 72,some 23,some 8⟩,.early 2 7 71 1 9 0),
    (⟨some 44,none,some 72,some 23,some 58⟩,.early 2 6 12 7 2 51)]))))))

theorem fastSet04p5OK : test .fast fastSet04p5=true := by decide +kernel

def fastSet04p6 : Tree :=
  (.fork .l 44
  (.fork .l 23
  (.fork .g 47
  (.leaf [(⟨some 46,none,some 5,some 23,some 56⟩,.early 2 6 4 5 2 28)])
  (.fork .l 8
  (.leaf [(⟨some 47,none,some 7,some 23,some 17⟩,.stop 2 3 32 (-5))])
  (.leaf [(⟨some 47,none,some 8,some 23,some 45⟩,.drift 2 2 0 false 33 4)])))
  (.fork .m 19
  (.fork .m 17
  (.leaf [(⟨some 46,none,some 23,some 5,some 16⟩,.early 5 2 49 4 4 0),
    (⟨some 46,none,some 23,some 5,some 37⟩,.stop 5 2 21 7),
    (⟨some 46,none,some 23,some 5,some 54⟩,.early 5 2 19 6 2 0),
    (⟨some 46,none,some 23,some 5,some 58⟩,.drift 5 2 0 false 35 6),
    (⟨some 46,none,some 23,some 5,some 67⟩,.drift 5 2 0 false 33 6)])
  (.leaf [(⟨some 46,none,some 23,some 17,some 7⟩,.stop 2 5 34 1),
    (⟨some 46,none,some 23,some 17,some 8⟩,.stop 2 5 40 1),
    (⟨some 46,none,some 23,some 17,some 37⟩,.stop 5 2 28 5),
    (⟨some 46,none,some 23,some 17,some 54⟩,.early 2 6 49 4 7 0),
    (⟨some 46,none,some 23,some 17,some 16⟩,.early 2 2 142 6 3 0)]))
  (.fork .m 43
  (.leaf [(⟨some 46,none,some 23,some 19,some 8⟩,.early 2 5 45 1 7 0),
    (⟨some 46,none,some 23,some 19,some 16⟩,.early 5 2 69 4 4 0),
    (⟨some 46,none,some 23,some 19,some 37⟩,.stop 5 2 41 7),
    (⟨some 46,none,some 23,some 19,some 54⟩,.early 5 2 39 6 2 0),
    (⟨some 46,none,some 23,some 19,some 58⟩,.early 5 2 55 5 3 0),
    (⟨some 46,none,some 23,some 19,some 60⟩,.early 2 7 53 3 7 0),
    (⟨some 46,none,some 23,some 19,some 67⟩,.early 5 2 53 5 3 0)])
  (.fork .m 45
  (.leaf [(⟨some 46,none,some 23,some 43,some 16⟩,.early 2 2 66 4 2 9),
    (⟨some 46,none,some 23,some 43,some 67⟩,.early 2 2 79 4 2 6)])
  (.leaf [(⟨some 46,none,some 23,some 45,some 67⟩,.early 5 2 60 7 2 22),
    (⟨some 46,none,some 23,some 45,some 8⟩,.drift 2 2 3 false 118 4),
    (⟨some 46,none,some 23,some 45,some 58⟩,.drift 2 2 3 false 90 4)])))))
  (.fork .g 46
  (.fork .l 47
  (.leaf [(⟨some 45,none,some 44,some 23,some 56⟩,.early 2 4 50 3 5 0)])
  (.fork .l 50
  (.leaf [(⟨some 45,none,some 47,some 23,some 8⟩,.drift 2 2 0 false 33 3),
    (⟨some 45,none,some 47,some 23,some 16⟩,.early 2 2 31 1 4 0),
    (⟨some 45,none,some 47,some 23,some 19⟩,.stop 2 2 16 3),
    (⟨some 45,none,some 47,some 23,some 33⟩,.stop 2 2 16 1),
    (⟨some 45,none,some 47,some 23,some 54⟩,.early 2 2 13 3 2 0),
    (⟨some 45,none,some 47,some 23,some 58⟩,.drift 2 2 0 false 23 3),
    (⟨some 45,none,some 47,some 23,some 67⟩,.drift 2 2 0 false 21 3)])
  (.leaf [(⟨some 45,none,some 50,some 23,some 56⟩,.early 2 4 48 3 5 0)])))
  (.fork .l 69
  (.leaf [(⟨some 46,none,some 47,some 23,some 16⟩,.early 2 2 66 4 2 9),
    (⟨some 46,none,some 47,some 23,some 33⟩,.stop 2 2 16 1),
    (⟨some 46,none,some 47,some 23,some 54⟩,.stop 2 3 81 (-10)),
    (⟨some 46,none,some 47,some 23,some 56⟩,.stop 2 2 63 (-11)),
    (⟨some 46,none,some 47,some 23,some 67⟩,.early 2 2 79 4 2 6)])
  (.fork .m 19
  (.leaf [(⟨some 46,none,some 69,some 17,some 24⟩,.drift 5 2 0 false 40 6),
    (⟨some 46,none,some 69,some 17,some 35⟩,.stop 5 2 28 5),
    (⟨some 46,none,some 69,some 17,some 39⟩,.early 2 6 49 4 7 0),
    (⟨some 46,none,some 69,some 17,some 52⟩,.stop 2 2 14 1),
    (⟨some 46,none,some 69,some 17,some 62⟩,.stop 5 2 26 5),
    (⟨some 46,none,some 69,some 17,some 68⟩,.stop 5 2 29 6),
    (⟨some 46,none,some 69,some 17,some 71⟩,.early 5 2 37 4 2 0)])
  (.leaf [(⟨some 46,none,some 69,some 19,some 28⟩,.stop 5 2 44 8),
    (⟨some 46,none,some 69,some 19,some 35⟩,.stop 5 2 41 7),
    (⟨some 46,none,some 69,some 19,some 39⟩,.early 5 2 39 6 2 0),
    (⟨some 46,none,some 69,some 19,some 41⟩,.stop 7 2 42 3),
    (⟨some 46,none,some 69,some 19,some 42⟩,.stop 7 2 42 3),
    (⟨some 46,none,some 69,some 19,some 50⟩,.stop 2 2 14 1),
    (⟨some 46,none,some 69,some 19,some 51⟩,.stop 7 2 40 (-4)),
    (⟨some 46,none,some 69,some 19,some 52⟩,.stop 5 2 51 7),
    (⟨some 46,none,some 69,some 19,some 55⟩,.early 5 2 38 5 2 0),
    (⟨some 46,none,some 69,some 19,some 62⟩,.stop 5 2 39 7),
    (⟨some 46,none,some 69,some 19,some 63⟩,.early 5 2 38 5 2 0),
    (⟨some 46,none,some 69,some 19,some 71⟩,.early 5 2 39 4 2 0),
    (⟨some 46,none,some 69,some 19,some 72⟩,.stop 2 2 39 6)])))))

theorem fastSet04p6OK : test .fast fastSet04p6=true := by decide +kernel

def fastSet04p7 : Tree :=
  (.fork .g 49
  (.fork .l 32
  (.fork .m 43
  (.fork .l 23
  (.leaf [(⟨some 47,none,some 22,some 23,some 17⟩,.drift 2 2 105 false 72 0)])
  (.leaf [(⟨some 47,none,some 23,some 17,some 5⟩,.stop 2 2 22 (-3)),
    (⟨some 47,none,some 23,some 17,some 7⟩,.stop 2 3 30 (-5)),
    (⟨some 47,none,some 23,some 17,some 8⟩,.early 2 2 41 1 4 0),
    (⟨some 47,none,some 23,some 17,some 14⟩,.stop 2 2 22 (-3)),
    (⟨some 47,none,some 23,some 17,some 15⟩,.stop 5 2 29 (-6)),
    (⟨some 47,none,some 23,some 17,some 16⟩,.stop 2 2 47 5),
    (⟨some 47,none,some 23,some 17,some 19⟩,.stop 2 2 22 (-5)),
    (⟨some 47,none,some 23,some 17,some 20⟩,.early 4 2 6 2 3 19),
    (⟨some 47,none,some 23,some 17,some 27⟩,.stop 5 2 34 (-7)),
    (⟨some 47,none,some 23,some 17,some 37⟩,.drift 2 2 0 false 35 4),
    (⟨some 47,none,some 23,some 17,some 41⟩,.early 3 2 5 2 2 18),
    (⟨some 47,none,some 23,some 17,some 54⟩,.early 2 3 45 1 5 0),
    (⟨some 47,none,some 23,some 17,some 56⟩,.early 2 2 53 5 2 0),
    (⟨some 47,none,some 23,some 17,some 60⟩,.stop 5 2 28 (-7)),
    (⟨some 47,none,some 23,some 17,some 65⟩,.drift 2 2 0 false 24 4),
    (⟨some 47,none,some 23,some 17,some 67⟩,.stop 5 2 35 (-6)),
    (⟨some 47,none,some 23,some 17,some 69⟩,.stop 2 2 34 3),
    (⟨some 47,none,some 23,some 17,some 71⟩,.stop 5 2 24 (-7)),
    (⟨some 47,none,some 23,some 17,some 72⟩,.stop 5 2 24 (-7))]))
  (.fork .m 45
  (.leaf [(⟨some 47,none,some 23,some 43,some 5⟩,.early 2 2 10 2 2 2),
    (⟨some 47,none,some 23,some 43,some 14⟩,.early 2 2 66 3 2 0),
    (⟨some 47,none,some 23,some 43,some 16⟩,.early 2 2 64 3 2 0),
    (⟨some 47,none,some 23,some 43,some 18⟩,.drift 2 2 0 false 15 4),
    (⟨some 47,none,some 23,some 43,some 19⟩,.early 2 2 28 2 2 0),
    (⟨some 47,none,some 23,some 43,some 54⟩,.stop 2 3 60 (-11)),
    (⟨some 47,none,some 23,some 43,some 56⟩,.stop 2 3 56 (-11)),
    (⟨some 47,none,some 23,some 43,some 65⟩,.drift 2 2 0 false 17 4),
    (⟨some 47,none,some 23,some 43,some 67⟩,.early 2 2 64 3 2 0)])
  (.leaf [(⟨some 47,none,some 23,some 45,some 8⟩,.drift 2 2 0 false 33 4),
    (⟨some 47,none,some 23,some 45,some 58⟩,.drift 2 2 0 false 23 4),
    (⟨some 47,none,some 23,some 45,some 67⟩,.drift 2 2 0 false 21 4)])))
  (.fork .l 71
  (.fork .l 69
  (.leaf [(⟨some 47,none,some 32,some 23,some 17⟩,.early 2 4 4 2 3 27)])
  (.fork .m 23
  (.leaf [(⟨some 47,none,some 69,some 17,some 6⟩,.early 3 2 2 2 2 17),
    (⟨some 47,none,some 69,some 17,some 7⟩,.early 2 4 28 3 5 0),
    (⟨some 47,none,some 69,some 17,some 9⟩,.stop 2 2 37 2),
    (⟨some 47,none,some 69,some 17,some 10⟩,.drift 2 2 0 false 33 4),
    (⟨some 47,none,some 69,some 17,some 11⟩,.stop 5 2 31 (-6)),
    (⟨some 47,none,some 69,some 17,some 12⟩,.drift 2 2 0 false 35 4),
    (⟨some 47,none,some 69,some 17,some 13⟩,.early 2 4 30 4 4 0),
    (⟨some 47,none,some 69,some 17,some 14⟩,.early 2 2 35 1 4 0),
    (⟨some 47,none,some 69,some 17,some 15⟩,.early 2 4 28 3 5 0),
    (⟨some 47,none,some 69,some 17,some 17⟩,.drift 2 2 6 false 11 1),
    (⟨some 47,none,some 69,some 17,some 18⟩,.drift 2 2 0 false 22 4),
    (⟨some 47,none,some 69,some 17,some 23⟩,.drift 2 2 0 false 24 4),
    (⟨some 47,none,some 69,some 17,some 24⟩,.early 2 5 62 7 2 62),
    (⟨some 47,none,some 69,some 17,some 26⟩,.drift 2 2 0 false 37 4),
    (⟨some 47,none,some 69,some 17,some 31⟩,.early 3 2 4 2 2 17),
    (⟨some 47,none,some 69,some 17,some 32⟩,.drift 2 2 21 false 4 0),
    (⟨some 47,none,some 69,some 17,some 34⟩,.early 2 4 26 4 4 0),
    (⟨some 47,none,some 69,some 17,some 35⟩,.drift 2 2 0 false 35 4),
    (⟨some 47,none,some 69,some 17,some 36⟩,.early 2 4 24 4 4 0),
    (⟨some 47,none,some 69,some 17,some 38⟩,.early 2 4 22 4 4 0),
    (⟨some 47,none,some 69,some 17,some 40⟩,.early 5 2 45 5 3 0),
    (⟨some 47,none,some 69,some 17,some 45⟩,.drift 2 2 20 false 2 0),
    (⟨some 47,none,some 69,some 17,some 46⟩,.drift 2 2 20 false 2 0),
    (⟨some 47,none,some 69,some 17,some 48⟩,.stop 5 2 31 (-6)),
    (⟨some 47,none,some 69,some 17,some 53⟩,.stop 5 2 31 (-6)),
    (⟨some 47,none,some 69,some 17,some 55⟩,.stop 5 2 28 (-7)),
    (⟨some 47,none,some 69,some 17,some 59⟩,.stop 5 2 29 (-6)),
    (⟨some 47,none,some 69,some 17,some 60⟩,.stop 5 2 29 (-6)),
    (⟨some 47,none,some 69,some 17,some 61⟩,.stop 2 2 37 2),
    (⟨some 47,none,some 69,some 17,some 62⟩,.drift 2 2 0 false 33 4),
    (⟨some 47,none,some 69,some 17,some 63⟩,.stop 5 2 28 (-7)),
    (⟨some 47,none,some 69,some 17,some 65⟩,.drift 2 2 0 false 24 4),
    (⟨some 47,none,some 69,some 17,some 66⟩,.early 2 4 26 3 5 0),
    (⟨some 47,none,some 69,some 17,some 68⟩,.early 2 4 24 3 5 0),
    (⟨some 47,none,some 69,some 17,some 69⟩,.stop 2 2 32 3)])
  (.leaf [(⟨some 47,none,some 69,some 23,some 17⟩,.drift 2 2 7 false 11 0)])))
  (.fork .l 72
  (.leaf [(⟨some 47,none,some 71,some 23,some 17⟩,.stop 5 2 24 (-7))])
  (.leaf [(⟨some 47,none,some 72,some 23,some 17⟩,.stop 5 2 24 (-7))]))))
  (.fork .m 43
  (.fork .l 58
  (.fork .l 19
  (.leaf [(⟨some 49,none,some 8,some 23,some 43⟩,.drift 2 2 0 false 33 3),
    (⟨some 49,none,some 8,some 23,some 45⟩,.drift 2 2 8 false 4 0)])
  (.leaf [(⟨some 49,none,some 19,some 23,some 43⟩,.stop 2 2 16 3)]))
  (.fork .l 69
  (.leaf [(⟨some 49,none,some 58,some 23,some 43⟩,.drift 2 2 0 false 23 3)])
  (.leaf [(⟨some 49,none,some 69,some 23,some 3⟩,.stop 5 2 27 (-5)),
    (⟨some 49,none,some 69,some 23,some 22⟩,.early 7 2 53 6 4 0)])))
  (.fork .m 46
  (.leaf [(⟨some 49,none,some 23,some 43,some 8⟩,.drift 2 2 0 false 33 3),
    (⟨some 49,none,some 23,some 43,some 16⟩,.early 2 2 31 1 4 0),
    (⟨some 49,none,some 23,some 43,some 19⟩,.stop 2 2 16 3),
    (⟨some 49,none,some 23,some 43,some 33⟩,.stop 2 2 16 1),
    (⟨some 49,none,some 23,some 43,some 54⟩,.early 2 2 13 3 2 0),
    (⟨some 49,none,some 23,some 43,some 58⟩,.drift 2 2 0 false 23 3),
    (⟨some 49,none,some 23,some 43,some 67⟩,.drift 2 2 0 false 21 3)])
  (.fork .m 52
  (.leaf [(⟨some 49,none,some 23,some 46,some 15⟩,.drift 2 2 0 false 21 3)])
  (.leaf [(⟨some 49,none,some 23,some 52,some 15⟩,.drift 2 2 0 false 23 3)])))))

theorem fastSet04p7OK : test .fast fastSet04p7=true := by decide +kernel

def fastSet04 : Tree := (.both (.both (.both fastSet04p0 fastSet04p1) (.both fastSet04p2 fastSet04p3)) (.both (.both fastSet04p4 fastSet04p5) (.both fastSet04p6 fastSet04p7)))

theorem fastSet04OK : test .fast fastSet04=true :=
  (combine (combine (combine fastSet04p0OK fastSet04p1OK) (combine fastSet04p2OK fastSet04p3OK)) (combine (combine fastSet04p4OK fastSet04p5OK) (combine fastSet04p6OK fastSet04p7OK)))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.fastSet04p0OK
#print axioms Goldbach18.Tree65.fastSet04p1OK
#print axioms Goldbach18.Tree65.fastSet04p2OK
#print axioms Goldbach18.Tree65.fastSet04p3OK
#print axioms Goldbach18.Tree65.fastSet04p4OK
#print axioms Goldbach18.Tree65.fastSet04p5OK
#print axioms Goldbach18.Tree65.fastSet04p6OK
#print axioms Goldbach18.Tree65.fastSet04p7OK
#print axioms Goldbach18.Tree65.fastSet04OK
