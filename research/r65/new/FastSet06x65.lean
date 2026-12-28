import Tree65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 RMask64

def fastSet06p0 : Tree :=
  (.both (.fork .m 25
  (.fork .m 23
  (.fork .m 8
  (.leaf [(⟨some 59,some 71,none,some 7,some 52⟩,.stop 2 3 44 7)])
  (.leaf [(⟨some 59,some 71,none,some 8,some 50⟩,.early 2 3 48 6 2 0),
    (⟨some 59,some 71,none,some 8,some 52⟩,.stop 2 3 16 (-10))]))
  (.fork .k 71
  (.leaf [(⟨some 59,some 52,none,some 23,some 8⟩,.early 2 5 24 3 3 47),
    (⟨some 59,some 52,none,some 23,some 30⟩,.early 2 5 31 3 3 26),
    (⟨some 59,some 52,none,some 23,some 32⟩,.early 2 5 29 3 3 24),
    (⟨some 59,some 52,none,some 23,some 42⟩,.early 3 4 9 2 5 21),
    (⟨some 59,some 52,none,some 23,some 48⟩,.early 3 4 10 2 5 22),
    (⟨some 59,some 52,none,some 23,some 54⟩,.early 2 5 26 3 3 41),
    (⟨some 59,some 52,none,some 23,some 58⟩,.early 2 5 26 3 3 51)])
  (.leaf [(⟨some 59,some 71,none,some 23,some 52⟩,.early 3 4 7 2 5 19)])))
  (.fork .m 46
  (.fork .m 43
  (.leaf [(⟨some 59,some 71,none,some 25,some 47⟩,.stop 3 2 25 (-7)),
    (⟨some 59,some 71,none,some 25,some 49⟩,.drift 3 2 19 false 10 0),
    (⟨some 59,some 71,none,some 25,some 50⟩,.early 5 2 39 3 3 0),
    (⟨some 59,some 71,none,some 25,some 52⟩,.drift 2 3 7 true 5 0)])
  (.leaf [(⟨some 59,some 71,none,some 43,some 52⟩,.drift 2 3 9 true 3 0)]))
  (.fork .m 52
  (.leaf [(⟨some 59,some 71,none,some 46,some 47⟩,.early 3 4 9 2 5 17),
    (⟨some 59,some 71,none,some 46,some 52⟩,.early 3 4 7 2 5 15)])
  (.fork .m 58
  (.leaf [(⟨some 59,some 71,none,some 52,some 47⟩,.early 3 4 9 2 5 17),
    (⟨some 59,some 71,none,some 52,some 49⟩,.drift 2 3 11 true 1 0),
    (⟨some 59,some 71,none,some 52,some 52⟩,.drift 2 3 11 true 1 0)])
  (.leaf [(⟨some 59,some 71,none,some 58,some 50⟩,.early 2 3 50 6 2 0),
    (⟨some 59,some 71,none,some 58,some 52⟩,.stop 2 3 18 (-10))]))))) (.fork .g 23
  (.leaf [(⟨some 13,some 64,some 23,none,some 54⟩,.stop 3 2 74 (-10)),
    (⟨some 13,some 64,some 23,none,some 56⟩,.stop 3 2 72 (-10)),
    (⟨some 13,some 64,some 23,none,some 17⟩,.stop 2 2 29 (-3)),
    (⟨some 13,some 64,some 23,none,some 65⟩,.stop 2 2 35 (-4)),
    (⟨some 13,some 64,some 23,none,some 60⟩,.stop 3 2 74 (-10)),
    (⟨some 13,some 64,some 23,none,some 18⟩,.drift 7 2 8 false 116 0),
    (⟨some 13,some 64,some 23,none,some 41⟩,.drift 7 2 8 false 130 0)])
  (.leaf [(⟨some 23,some 64,some 5,none,some 46⟩,.early 2 2 41 2 9 0),
    (⟨some 23,some 64,some 5,none,some 52⟩,.early 2 2 43 2 9 0),
    (⟨some 23,some 64,some 5,none,some 2⟩,.early 2 8 0 3 7 58),
    (⟨some 23,some 64,some 5,none,some 10⟩,.early 2 8 0 3 7 46),
    (⟨some 23,some 64,some 5,none,some 12⟩,.early 2 8 0 3 7 48),
    (⟨some 23,some 64,some 5,none,some 25⟩,.stop 7 2 64 9),
    (⟨some 23,some 64,some 5,none,some 26⟩,.early 2 8 0 3 7 58),
    (⟨some 23,some 64,some 5,none,some 28⟩,.early 2 8 0 3 7 56),
    (⟨some 23,some 64,some 5,none,some 39⟩,.early 2 8 0 3 7 48),
    (⟨some 23,some 64,some 5,none,some 42⟩,.early 3 7 34 2 7 11),
    (⟨some 23,some 64,some 5,none,some 48⟩,.early 7 2 49 7 3 0),
    (⟨some 23,some 64,some 5,none,some 51⟩,.early 2 8 0 3 7 50),
    (⟨some 23,some 64,some 5,none,some 62⟩,.early 2 8 0 3 7 46),
    (⟨some 23,some 64,some 5,none,some 64⟩,.early 2 8 0 3 7 48),
    (⟨some 23,some 64,some 5,none,some 24⟩,.stop 7 2 62 9),
    (⟨some 23,some 64,some 5,none,some 53⟩,.stop 7 2 62 9),
    (⟨some 23,some 64,some 5,none,some 59⟩,.stop 7 2 60 9),
    (⟨some 23,some 64,some 5,none,some 45⟩,.drift 2 2 0 false 41 4)])))

theorem fastSet06p0OK : test .fast fastSet06p0=true := by decide +kernel

def fastSet06p1 : Tree :=
  (.fork .l 30
  (.fork .g 25
  (.fork .l 22
  (.leaf [(⟨some 23,some 64,some 17,none,some 45⟩,.stop 2 2 15 (-3)),
    (⟨some 23,some 64,some 17,none,some 46⟩,.stop 2 2 15 (-3)),
    (⟨some 23,some 64,some 17,none,some 52⟩,.stop 2 2 17 (-3)),
    (⟨some 23,some 64,some 17,none,some 10⟩,.early 2 4 68 2 6 56),
    (⟨some 23,some 64,some 17,none,some 12⟩,.early 2 4 71 2 6 57),
    (⟨some 23,some 64,some 17,none,some 39⟩,.early 2 4 73 2 6 59),
    (⟨some 23,some 64,some 17,none,some 51⟩,.early 2 4 72 2 6 56),
    (⟨some 23,some 64,some 17,none,some 62⟩,.early 2 4 69 2 6 57),
    (⟨some 23,some 64,some 17,none,some 64⟩,.early 2 4 70 2 6 56),
    (⟨some 23,some 64,some 17,none,some 13⟩,.stop 2 2 29 (-3)),
    (⟨some 23,some 64,some 17,none,some 34⟩,.stop 2 2 25 (-3)),
    (⟨some 23,some 64,some 17,none,some 36⟩,.stop 2 2 23 (-3))])
  (.leaf [(⟨some 23,some 64,some 22,none,some 46⟩,.early 2 4 49 2 6 11),
    (⟨some 23,some 64,some 22,none,some 52⟩,.early 2 4 51 2 6 13),
    (⟨some 23,some 64,some 22,none,some 43⟩,.early 2 4 36 2 6 10)]))
  (.leaf [(⟨some 25,some 64,some 23,none,some 5⟩,.stop 7 2 70 9),
    (⟨some 25,some 64,some 23,none,some 14⟩,.stop 2 7 60 9),
    (⟨some 25,some 64,some 23,none,some 41⟩,.early 5 4 0 2 7 52),
    (⟨some 25,some 64,some 23,none,some 33⟩,.early 5 4 0 2 7 54),
    (⟨some 25,some 64,some 23,none,some 15⟩,.stop 3 7 42 (-14)),
    (⟨some 25,some 64,some 23,none,some 54⟩,.early 2 25 182 27 2 0),
    (⟨some 25,some 64,some 23,none,some 56⟩,.early 2 25 180 27 2 0)]))
  (.fork .l 69
  (.leaf [(⟨some 23,some 64,some 30,none,some 46⟩,.early 2 4 44 2 6 10),
    (⟨some 23,some 64,some 30,none,some 52⟩,.early 2 4 46 2 6 12)])
  (.fork .l 71
  (.leaf [(⟨some 23,some 64,some 69,none,some 10⟩,.stop 3 7 65 (-15)),
    (⟨some 23,some 64,some 69,none,some 12⟩,.stop 3 7 67 (-15)),
    (⟨some 23,some 64,some 69,none,some 39⟩,.stop 3 7 67 (-15)),
    (⟨some 23,some 64,some 69,none,some 51⟩,.stop 3 7 69 (-15)),
    (⟨some 23,some 64,some 69,none,some 62⟩,.stop 3 7 65 (-15)),
    (⟨some 23,some 64,some 69,none,some 64⟩,.stop 3 7 67 (-15))])
  (.leaf [(⟨some 23,some 64,some 71,none,some 10⟩,.stop 2 4 79 (-11)),
    (⟨some 23,some 64,some 71,none,some 12⟩,.stop 2 4 83 (-11)),
    (⟨some 23,some 64,some 71,none,some 39⟩,.stop 2 4 83 (-11)),
    (⟨some 23,some 64,some 71,none,some 62⟩,.stop 2 4 79 (-11)),
    (⟨some 23,some 64,some 71,none,some 64⟩,.stop 2 4 83 (-11))]))))

theorem fastSet06p1OK : test .fast fastSet06p1=true := by decide +kernel

def fastSet06p2 : Tree :=
  (.fork .g 36
  (.fork .g 32
  (.fork .l 69
  (.leaf [(⟨some 30,some 64,some 23,none,some 19⟩,.early 4 2 9 3 2 25),
    (⟨some 30,some 64,some 23,none,some 60⟩,.stop 2 2 85 (-11)),
    (⟨some 30,some 64,some 23,none,some 16⟩,.early 2 4 161 5 3 0)])
  (.leaf [(⟨some 30,some 64,some 69,none,some 14⟩,.early 2 5 66 5 10 0)]))
  (.fork .g 34
  (.fork .l 69
  (.leaf [(⟨some 32,some 64,some 23,none,some 19⟩,.early 4 2 9 3 2 23),
    (⟨some 32,some 64,some 23,none,some 16⟩,.early 2 4 159 5 3 0)])
  (.leaf [(⟨some 32,some 64,some 69,none,some 14⟩,.early 2 5 62 5 10 0)]))
  (.leaf [(⟨some 34,some 64,some 23,none,some 60⟩,.stop 3 2 70 (-10)),
    (⟨some 34,some 64,some 23,none,some 54⟩,.stop 3 2 70 (-10)),
    (⟨some 34,some 64,some 23,none,some 56⟩,.stop 3 2 68 (-10)),
    (⟨some 34,some 64,some 23,none,some 17⟩,.stop 2 2 25 (-3)),
    (⟨some 34,some 64,some 23,none,some 65⟩,.stop 2 2 31 (-4)),
    (⟨some 34,some 64,some 23,none,some 18⟩,.drift 7 2 8 false 112 0),
    (⟨some 34,some 64,some 23,none,some 41⟩,.drift 7 2 8 false 126 0)])))
  (.fork .g 40
  (.fork .g 38
  (.leaf [(⟨some 36,some 64,some 23,none,some 60⟩,.stop 3 2 68 (-10)),
    (⟨some 36,some 64,some 23,none,some 54⟩,.stop 3 2 68 (-10)),
    (⟨some 36,some 64,some 23,none,some 56⟩,.stop 3 2 66 (-10)),
    (⟨some 36,some 64,some 23,none,some 17⟩,.stop 2 2 23 (-3)),
    (⟨some 36,some 64,some 23,none,some 65⟩,.stop 2 2 29 (-4)),
    (⟨some 36,some 64,some 23,none,some 18⟩,.drift 7 2 8 false 110 0),
    (⟨some 36,some 64,some 23,none,some 41⟩,.drift 7 2 8 false 124 0)])
  (.leaf [(⟨some 38,some 64,some 23,none,some 60⟩,.stop 3 2 66 (-10)),
    (⟨some 38,some 64,some 23,none,some 54⟩,.stop 3 2 66 (-10)),
    (⟨some 38,some 64,some 23,none,some 56⟩,.stop 3 2 64 (-10)),
    (⟨some 38,some 64,some 23,none,some 41⟩,.drift 2 2 17 false 134 0)]))
  (.fork .g 43
  (.leaf [(⟨some 40,some 64,some 23,none,some 60⟩,.stop 2 2 77 (-11)),
    (⟨some 40,some 64,some 23,none,some 41⟩,.drift 2 2 19 false 136 0)])
  (.fork .g 45
  (.leaf [(⟨some 43,some 64,some 23,none,some 17⟩,.early 2 2 35 1 4 0),
    (⟨some 43,some 64,some 23,none,some 22⟩,.early 2 4 36 2 6 10),
    (⟨some 43,some 64,some 23,none,some 41⟩,.drift 2 2 0 false 27 4),
    (⟨some 43,some 64,some 23,none,some 60⟩,.early 2 2 24 3 3 24),
    (⟨some 43,some 64,some 23,none,some 33⟩,.drift 2 2 0 false 29 4)])
  (.leaf [(⟨some 45,some 64,some 23,none,some 17⟩,.stop 2 2 15 (-3)),
    (⟨some 45,some 64,some 23,none,some 18⟩,.early 3 2 23 3 3 0),
    (⟨some 45,some 64,some 23,none,some 41⟩,.stop 2 2 29 (-3)),
    (⟨some 45,some 64,some 23,none,some 65⟩,.stop 2 2 21 (-4)),
    (⟨some 45,some 64,some 23,none,some 29⟩,.early 3 2 25 4 2 0),
    (⟨some 45,some 64,some 23,none,some 49⟩,.early 4 2 10 3 2 23),
    (⟨some 45,some 64,some 23,none,some 14⟩,.drift 2 2 3 false 75 0)])))))

theorem fastSet06p2OK : test .fast fastSet06p2=true := by decide +kernel

def fastSet06p3 : Tree :=
  (.fork .g 47
  (.fork .l 69
  (.leaf [(⟨some 46,some 64,some 23,none,some 17⟩,.stop 2 2 15 (-3)),
    (⟨some 46,some 64,some 23,none,some 18⟩,.early 2 4 44 2 6 10),
    (⟨some 46,some 64,some 23,none,some 22⟩,.early 2 4 49 2 6 11),
    (⟨some 46,some 64,some 23,none,some 41⟩,.early 2 4 40 2 6 10),
    (⟨some 46,some 64,some 23,none,some 65⟩,.stop 2 2 21 (-4)),
    (⟨some 46,some 64,some 23,none,some 29⟩,.stop 2 4 72 (-13)),
    (⟨some 46,some 64,some 23,none,some 30⟩,.early 2 4 44 2 6 10),
    (⟨some 46,some 64,some 23,none,some 15⟩,.stop 3 2 57 (-11)),
    (⟨some 46,some 64,some 23,none,some 71⟩,.drift 3 2 7 true 11 1),
    (⟨some 46,some 64,some 23,none,some 14⟩,.early 2 3 145 11 2 0),
    (⟨some 46,some 64,some 23,none,some 45⟩,.early 2 3 172 2 11 12)])
  (.leaf [(⟨some 46,some 64,some 69,none,some 5⟩,.drift 2 2 0 false 36 3),
    (⟨some 46,some 64,some 69,none,some 14⟩,.early 2 5 38 3 10 0),
    (⟨some 46,some 64,some 69,none,some 17⟩,.stop 2 2 14 (-3)),
    (⟨some 46,some 64,some 69,none,some 18⟩,.stop 2 2 19 (-4)),
    (⟨some 46,some 64,some 69,none,some 19⟩,.early 2 4 43 2 6 9),
    (⟨some 46,some 64,some 69,none,some 56⟩,.early 2 4 40 2 6 10),
    (⟨some 46,some 64,some 69,none,some 65⟩,.stop 2 2 20 (-4)),
    (⟨some 46,some 64,some 69,none,some 67⟩,.early 2 4 43 2 6 9),
    (⟨some 46,some 64,some 69,none,some 6⟩,.early 2 5 38 3 10 0),
    (⟨some 46,some 64,some 69,none,some 9⟩,.drift 2 2 0 false 39 3),
    (⟨some 46,some 64,some 69,none,some 11⟩,.stop 3 2 59 (-11)),
    (⟨some 46,some 64,some 69,none,some 13⟩,.drift 2 2 0 false 36 3),
    (⟨some 46,some 64,some 69,none,some 21⟩,.drift 2 2 0 false 35 3),
    (⟨some 46,some 64,some 69,none,some 29⟩,.stop 2 2 20 3),
    (⟨some 46,some 64,some 69,none,some 30⟩,.stop 2 2 13 (-3)),
    (⟨some 46,some 64,some 69,none,some 44⟩,.early 2 5 11 7 2 39),
    (⟨some 46,some 64,some 69,none,some 48⟩,.stop 3 2 59 (-11)),
    (⟨some 46,some 64,some 69,none,some 53⟩,.stop 3 2 59 (-11)),
    (⟨some 46,some 64,some 69,none,some 59⟩,.stop 3 2 57 (-11)),
    (⟨some 46,some 64,some 69,none,some 60⟩,.stop 3 2 57 (-11)),
    (⟨some 46,some 64,some 69,none,some 31⟩,.early 2 4 39 2 6 9),
    (⟨some 46,some 64,some 69,none,some 64⟩,.early 2 4 39 2 6 9)]))
  (.fork .g 52
  (.fork .l 23
  (.leaf [(⟨some 47,some 64,some 8,none,some 43⟩,.drift 3 2 9 true 8 0)])
  (.fork .l 69
  (.leaf [(⟨some 47,some 64,some 23,none,some 17⟩,.stop 7 2 44 (-3))])
  (.leaf [(⟨some 47,some 64,some 69,none,some 0⟩,.stop 3 2 12 (-8)),
    (⟨some 47,some 64,some 69,none,some 1⟩,.stop 3 2 18 (-8)),
    (⟨some 47,some 64,some 69,none,some 2⟩,.drift 3 2 8 true 5 0),
    (⟨some 47,some 64,some 69,none,some 3⟩,.stop 3 2 13 (-9)),
    (⟨some 47,some 64,some 69,none,some 4⟩,.stop 3 2 13 (-9)),
    (⟨some 47,some 64,some 69,none,some 5⟩,.early 3 2 13 3 2 9),
    (⟨some 47,some 64,some 69,none,some 8⟩,.stop 3 2 17 (-9)),
    (⟨some 47,some 64,some 69,none,some 16⟩,.stop 3 2 17 (-9)),
    (⟨some 47,some 64,some 69,none,some 21⟩,.stop 3 2 16 (-8)),
    (⟨some 47,some 64,some 69,none,some 22⟩,.stop 3 2 21 (-9)),
    (⟨some 47,some 64,some 69,none,some 27⟩,.drift 3 2 10 true 3 0),
    (⟨some 47,some 64,some 69,none,some 28⟩,.drift 3 2 10 true 3 0),
    (⟨some 47,some 64,some 69,none,some 39⟩,.stop 3 2 16 (-10)),
    (⟨some 47,some 64,some 69,none,some 47⟩,.early 3 2 13 3 2 11),
    (⟨some 47,some 64,some 69,none,some 57⟩,.stop 3 2 14 (-8)),
    (⟨some 47,some 64,some 69,none,some 58⟩,.stop 3 2 19 (-9)),
    (⟨some 47,some 64,some 69,none,some 70⟩,.stop 3 2 15 (-9)),
    (⟨some 47,some 64,some 69,none,some 71⟩,.drift 3 2 12 true 1 0),
    (⟨some 47,some 64,some 69,none,some 72⟩,.drift 3 2 12 true 1 0)])))
  (.leaf [(⟨some 52,some 64,some 23,none,some 41⟩,.early 2 4 42 2 6 12),
    (⟨some 52,some 64,some 23,none,some 15⟩,.stop 3 7 65 (-15)),
    (⟨some 52,some 64,some 23,none,some 17⟩,.stop 2 2 17 (-3)),
    (⟨some 52,some 64,some 23,none,some 18⟩,.early 2 4 46 2 6 12),
    (⟨some 52,some 64,some 23,none,some 29⟩,.stop 2 4 74 (-13)),
    (⟨some 52,some 64,some 23,none,some 65⟩,.stop 2 2 23 (-4)),
    (⟨some 52,some 64,some 23,none,some 45⟩,.early 2 3 174 2 11 14)])))

theorem fastSet06p3OK : test .fast fastSet06p3=true := by decide +kernel

def fastSet06p4 : Tree :=
  (.fork .k 71
  (.fork .k 46
  (.fork .k 30
  (.fork .k 24
  (.leaf [(⟨some 59,some 2,some 23,none,some 25⟩,.stop 7 2 68 9),
    (⟨some 59,some 2,some 23,none,some 51⟩,.early 1 8 0 2 7 52)])
  (.fork .k 28
  (.leaf [(⟨some 59,some 24,some 23,none,some 41⟩,.stop 2 7 70 10),
    (⟨some 59,some 24,some 23,none,some 27⟩,.stop 2 7 70 10)])
  (.leaf [(⟨some 59,some 28,some 23,none,some 25⟩,.stop 7 2 64 9),
    (⟨some 59,some 28,some 23,none,some 51⟩,.early 1 8 0 2 7 50)])))
  (.fork .k 32
  (.leaf [(⟨some 59,some 30,some 23,none,some 53⟩,.early 2 3 22 2 3 4)])
  (.fork .k 45
  (.leaf [(⟨some 59,some 32,some 23,none,some 25⟩,.early 2 4 0 3 3 26)])
  (.leaf [(⟨some 59,some 45,some 23,none,some 8⟩,.stop 3 2 38 (-5)),
    (⟨some 59,some 45,some 23,none,some 58⟩,.stop 3 2 28 (-5)),
    (⟨some 59,some 45,some 23,none,some 60⟩,.stop 3 2 31 (-8)),
    (⟨some 59,some 45,some 23,none,some 24⟩,.early 2 3 18 2 2 4),
    (⟨some 59,some 45,some 23,none,some 59⟩,.early 2 3 16 2 2 4)]))))
  (.fork .k 50
  (.fork .k 47
  (.leaf [(⟨some 59,some 46,some 23,none,some 25⟩,.early 2 4 0 3 3 24)])
  (.fork .k 49
  (.leaf [(⟨some 59,some 47,some 23,none,some 25⟩,.stop 3 2 25 (-7)),
    (⟨some 59,some 47,some 23,none,some 32⟩,.early 3 5 55 2 7 20)])
  (.leaf [(⟨some 59,some 49,some 23,none,some 25⟩,.stop 7 2 33 2)])))
  (.fork .g 53
  (.leaf [(⟨some 52,some 64,some 69,none,some 6⟩,.early 2 5 42 3 10 0),
    (⟨some 52,some 64,some 69,none,some 11⟩,.stop 3 7 67 (-15)),
    (⟨some 52,some 64,some 69,none,some 14⟩,.early 2 5 42 3 10 0),
    (⟨some 52,some 64,some 69,none,some 17⟩,.stop 2 2 16 (-3)),
    (⟨some 52,some 64,some 69,none,some 18⟩,.stop 2 2 21 (-4)),
    (⟨some 52,some 64,some 69,none,some 29⟩,.stop 2 2 22 3),
    (⟨some 52,some 64,some 69,none,some 30⟩,.stop 2 2 15 (-3)),
    (⟨some 52,some 64,some 69,none,some 44⟩,.early 2 5 13 7 2 41),
    (⟨some 52,some 64,some 69,none,some 48⟩,.stop 3 7 67 (-15)),
    (⟨some 52,some 64,some 69,none,some 53⟩,.stop 3 7 67 (-15)),
    (⟨some 52,some 64,some 69,none,some 59⟩,.stop 3 7 65 (-15)),
    (⟨some 52,some 64,some 69,none,some 65⟩,.stop 2 2 22 (-4)),
    (⟨some 52,some 64,some 69,none,some 67⟩,.early 2 4 45 2 6 11)])
  (.fork .g 59
  (.leaf [(⟨some 53,some 64,some 23,none,some 41⟩,.early 5 4 0 2 7 50),
    (⟨some 53,some 64,some 23,none,some 5⟩,.stop 7 2 66 9),
    (⟨some 53,some 64,some 23,none,some 33⟩,.early 5 4 0 2 7 52)])
  (.leaf [(⟨some 59,some 50,some 23,none,some 25⟩,.stop 7 2 40 6)])))))
  (.fork .l 27
  (.fork .l 23
  (.fork .l 8
  (.leaf [(⟨some 59,some 71,some 5,none,some 45⟩,.early 2 3 12 2 2 6),
    (⟨some 59,some 71,some 5,none,some 32⟩,.stop 2 3 17 (-9)),
    (⟨some 59,some 71,some 5,none,some 22⟩,.stop 2 7 62 10),
    (⟨some 59,some 71,some 5,none,some 17⟩,.early 2 3 20 2 3 2)])
  (.fork .l 22
  (.leaf [(⟨some 59,some 71,some 8,none,some 46⟩,.early 2 3 48 6 2 0),
    (⟨some 59,some 71,some 8,none,some 32⟩,.early 2 3 50 6 2 0)])
  (.leaf [(⟨some 59,some 71,some 22,none,some 32⟩,.stop 2 3 50 6)])))
  (.fork .l 24
  (.leaf [(⟨some 59,some 71,some 23,none,some 32⟩,.early 3 5 53 2 7 20)])
  (.fork .l 25
  (.leaf [(⟨some 59,some 71,some 24,none,some 32⟩,.stop 2 3 17 (-9)),
    (⟨some 59,some 71,some 24,none,some 18⟩,.early 2 7 56 1 9 0),
    (⟨some 59,some 71,some 24,none,some 22⟩,.stop 2 7 62 10)])
  (.leaf [(⟨some 59,some 71,some 25,none,some 45⟩,.drift 3 2 19 false 10 0),
    (⟨some 59,some 71,some 25,none,some 46⟩,.stop 2 3 44 (-10)),
    (⟨some 59,some 71,some 25,none,some 52⟩,.early 7 2 53 5 3 0),
    (⟨some 59,some 71,some 25,none,some 32⟩,.early 2 4 14 2 3 24),
    (⟨some 59,some 71,some 25,none,some 17⟩,.early 2 4 0 3 3 28)]))))
  (.fork .l 44
  (.fork .l 30
  (.leaf [(⟨some 59,some 71,some 27,none,some 45⟩,.stop 3 2 32 (-10)),
    (⟨some 59,some 71,some 27,none,some 32⟩,.drift 2 3 7 true 7 0),
    (⟨some 59,some 71,some 27,none,some 22⟩,.stop 2 7 70 10),
    (⟨some 59,some 71,some 27,none,some 52⟩,.early 3 4 24 2 5 4)])
  (.fork .l 32
  (.leaf [(⟨some 59,some 71,some 30,none,some 32⟩,.early 3 5 51 2 7 18)])
  (.leaf [(⟨some 59,some 71,some 32,none,some 46⟩,.early 3 5 37 2 7 18),
    (⟨some 59,some 71,some 32,none,some 18⟩,.early 3 5 39 2 7 18),
    (⟨some 59,some 71,some 32,none,some 52⟩,.early 3 5 39 2 7 18)])))
  (.fork .l 47
  (.leaf [(⟨some 59,some 71,some 44,none,some 18⟩,.early 3 5 47 2 7 18),
    (⟨some 59,some 71,some 44,none,some 32⟩,.early 3 3 12 2 3 14)])
  (.fork .l 50
  (.leaf [(⟨some 59,some 71,some 47,none,some 45⟩,.drift 2 3 11 true 1 0)])
  (.leaf [(⟨some 59,some 71,some 50,none,some 18⟩,.early 3 5 49 2 7 18),
    (⟨some 59,some 71,some 50,none,some 32⟩,.early 3 3 14 2 3 14)]))))))

theorem fastSet06p4OK : test .fast fastSet06p4=true := by decide +kernel

def fastSet06p5 : Tree :=
  (.both (.fork .l 58
  (.leaf [(⟨some 59,some 71,some 53,none,some 32⟩,.stop 2 3 17 (-9)),
    (⟨some 59,some 71,some 53,none,some 18⟩,.early 2 7 56 1 9 0),
    (⟨some 59,some 71,some 53,none,some 22⟩,.stop 2 7 62 10),
    (⟨some 59,some 71,some 53,none,some 17⟩,.early 2 3 22 2 3 4)])
  (.fork .l 59
  (.leaf [(⟨some 59,some 71,some 58,none,some 46⟩,.early 2 3 50 6 2 0),
    (⟨some 59,some 71,some 58,none,some 32⟩,.early 2 3 52 6 2 0)])
  (.leaf [(⟨some 59,some 71,some 59,none,some 32⟩,.stop 2 3 15 (-9)),
    (⟨some 59,some 71,some 59,none,some 18⟩,.early 2 7 54 1 9 0),
    (⟨some 59,some 71,some 59,none,some 22⟩,.stop 2 7 60 10)]))) (.fork .l 22
  (.leaf [(⟨some 13,some 64,some 8,some 23,some 8⟩,.stop 3 2 80 (-10)),
    (⟨some 13,some 64,some 8,some 23,some 22⟩,.early 7 2 68 1 9 0),
    (⟨some 13,some 64,some 8,some 23,some 43⟩,.stop 3 2 82 (-10)),
    (⟨some 13,some 64,some 8,some 23,some 54⟩,.stop 3 2 80 (-10)),
    (⟨some 13,some 64,some 8,some 23,some 56⟩,.stop 3 2 78 (-10)),
    (⟨some 13,some 64,some 8,some 23,some 58⟩,.stop 3 2 82 (-10)),
    (⟨some 13,some 64,some 8,some 23,some 14⟩,.early 2 4 151 5 3 0),
    (⟨some 13,some 64,some 8,some 23,some 16⟩,.early 2 4 149 5 3 0)])
  (.leaf [(⟨some 13,some 64,some 22,some 23,some 8⟩,.stop 3 2 84 (-10)),
    (⟨some 13,some 64,some 22,some 23,some 22⟩,.early 5 2 47 2 2 23),
    (⟨some 13,some 64,some 22,some 23,some 41⟩,.early 7 3 83 2 7 58),
    (⟨some 13,some 64,some 22,some 23,some 43⟩,.early 5 2 49 2 2 23),
    (⟨some 13,some 64,some 22,some 23,some 46⟩,.early 2 6 80 3 7 50),
    (⟨some 13,some 64,some 22,some 23,some 52⟩,.early 2 6 82 3 7 56),
    (⟨some 13,some 64,some 22,some 23,some 54⟩,.stop 3 2 84 (-10)),
    (⟨some 13,some 64,some 22,some 23,some 56⟩,.stop 3 2 82 (-10)),
    (⟨some 13,some 64,some 22,some 23,some 58⟩,.early 7 2 55 2 2 49)])))

theorem fastSet06p5OK : test .fast fastSet06p5=true := by decide +kernel

def fastSet06p6 : Tree :=
  (.fork .m 43
  (.leaf [(⟨some 13,some 64,some 23,some 23,some 8⟩,.stop 3 2 82 (-10)),
    (⟨some 13,some 64,some 23,some 23,some 22⟩,.early 5 2 47 2 2 25),
    (⟨some 13,some 64,some 23,some 23,some 14⟩,.early 2 2 83 7 3 163),
    (⟨some 13,some 64,some 23,some 23,some 58⟩,.stop 2 2 102 (-9)),
    (⟨some 13,some 64,some 23,some 23,some 45⟩,.early 2 6 241 2 8 195)])
  (.leaf [(⟨some 13,some 64,some 23,some 43,some 8⟩,.stop 3 2 84 (-10)),
    (⟨some 13,some 64,some 23,some 43,some 22⟩,.early 5 2 49 2 2 25),
    (⟨some 13,some 64,some 23,some 43,some 67⟩,.early 2 6 47 3 5 65),
    (⟨some 13,some 64,some 23,some 43,some 14⟩,.early 2 2 83 7 3 165),
    (⟨some 13,some 64,some 23,some 43,some 58⟩,.stop 2 2 104 (-9)),
    (⟨some 13,some 64,some 23,some 43,some 45⟩,.early 2 6 245 2 8 199)]))

theorem fastSet06p6OK : test .fast fastSet06p6=true := by decide +kernel

def fastSet06p7 : Tree :=
  (.fork .l 30
  (.fork .m 46
  (.leaf [(⟨some 13,some 64,some 23,some 45,some 14⟩,.drift 5 2 6 false 165 0),
    (⟨some 13,some 64,some 23,some 45,some 45⟩,.early 2 6 237 2 8 191),
    (⟨some 13,some 64,some 23,some 45,some 47⟩,.early 2 6 241 2 8 195)])
  (.fork .m 52
  (.leaf [(⟨some 13,some 64,some 23,some 46,some 7⟩,.early 2 6 25 3 5 49),
    (⟨some 13,some 64,some 23,some 46,some 30⟩,.early 2 6 9 3 5 23),
    (⟨some 13,some 64,some 23,some 46,some 14⟩,.early 5 2 157 19 3 0)])
  (.leaf [(⟨some 13,some 64,some 23,some 52,some 7⟩,.early 2 6 23 3 5 55),
    (⟨some 13,some 64,some 23,some 52,some 30⟩,.early 2 6 9 3 5 25),
    (⟨some 13,some 64,some 23,some 52,some 14⟩,.early 5 2 163 19 3 0)])))
  (.fork .l 44
  (.leaf [(⟨some 13,some 64,some 30,some 23,some 41⟩,.stop 2 2 68 (-4)),
    (⟨some 13,some 64,some 30,some 23,some 46⟩,.early 2 6 9 3 5 23),
    (⟨some 13,some 64,some 30,some 23,some 52⟩,.early 2 6 9 3 5 25),
    (⟨some 13,some 64,some 30,some 23,some 14⟩,.early 7 2 106 15 2 0),
    (⟨some 13,some 64,some 30,some 23,some 22⟩,.early 7 2 174 14 3 0)])
  (.leaf [(⟨some 13,some 64,some 44,some 23,some 56⟩,.stop 3 2 82 (-11)),
    (⟨some 13,some 64,some 44,some 23,some 14⟩,.early 7 2 106 14 3 0),
    (⟨some 13,some 64,some 44,some 23,some 22⟩,.early 7 2 164 14 3 0)])))

theorem fastSet06p7OK : test .fast fastSet06p7=true := by decide +kernel

def fastSet06 : Tree := (.both (.both (.both fastSet06p0 fastSet06p1) (.both fastSet06p2 fastSet06p3)) (.both (.both fastSet06p4 fastSet06p5) (.both fastSet06p6 fastSet06p7)))

theorem fastSet06OK : test .fast fastSet06=true :=
  (combine (combine (combine fastSet06p0OK fastSet06p1OK) (combine fastSet06p2OK fastSet06p3OK)) (combine (combine fastSet06p4OK fastSet06p5OK) (combine fastSet06p6OK fastSet06p7OK)))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.fastSet06p0OK
#print axioms Goldbach18.Tree65.fastSet06p1OK
#print axioms Goldbach18.Tree65.fastSet06p2OK
#print axioms Goldbach18.Tree65.fastSet06p3OK
#print axioms Goldbach18.Tree65.fastSet06p4OK
#print axioms Goldbach18.Tree65.fastSet06p5OK
#print axioms Goldbach18.Tree65.fastSet06p6OK
#print axioms Goldbach18.Tree65.fastSet06p7OK
#print axioms Goldbach18.Tree65.fastSet06OK
