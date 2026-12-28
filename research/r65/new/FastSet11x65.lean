import Tree65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 RMask64

def fastSet11p0 : Tree :=
  (.fork .l 41
  (.fork .l 30
  (.fork .k 30
  (.fork .m 52
  (.leaf [(⟨some 59,some 28,some 23,some 46,some 22⟩,.early 5 2 63 7 2 37),
    (⟨some 59,some 28,some 23,some 46,some 30⟩,.early 3 5 44 2 7 39),
    (⟨some 59,some 28,some 23,some 46,some 41⟩,.stop 5 2 41 (-3)),
    (⟨some 59,some 28,some 23,some 46,some 60⟩,.early 7 3 40 5 2 71),
    (⟨some 59,some 28,some 23,some 46,some 45⟩,.early 5 2 120 11 2 30)])
  (.leaf [(⟨some 59,some 28,some 23,some 52,some 22⟩,.early 5 2 65 7 2 39),
    (⟨some 59,some 28,some 23,some 52,some 30⟩,.early 3 5 46 2 7 39),
    (⟨some 59,some 28,some 23,some 52,some 41⟩,.stop 5 2 45 (-3)),
    (⟨some 59,some 28,some 23,some 52,some 60⟩,.early 7 3 40 5 2 77),
    (⟨some 59,some 28,some 23,some 52,some 45⟩,.early 5 2 122 11 2 32)]))
  (.leaf [(⟨some 59,some 30,some 7,some 22,some 53⟩,.early 2 3 30 2 3 4)]))
  (.fork .l 32
  (.leaf [(⟨some 59,some 28,some 30,some 23,some 41⟩,.stop 5 2 36 (-4)),
    (⟨some 59,some 28,some 30,some 23,some 45⟩,.stop 5 2 32 (-9)),
    (⟨some 59,some 28,some 30,some 23,some 46⟩,.early 3 5 46 2 7 39),
    (⟨some 59,some 28,some 30,some 23,some 52⟩,.early 3 5 48 2 7 39)])
  (.fork .l 33
  (.leaf [(⟨some 59,some 28,some 32,some 23,some 41⟩,.stop 5 2 43 (-6)),
    (⟨some 59,some 28,some 32,some 23,some 45⟩,.early 3 5 79 7 2 0)])
  (.leaf [(⟨some 59,some 28,some 33,some 23,some 54⟩,.stop 7 2 126 (-15)),
    (⟨some 59,some 28,some 33,some 23,some 56⟩,.stop 7 2 122 (-15))]))))
  (.fork .l 49
  (.fork .l 44
  (.leaf [(⟨some 59,some 28,some 41,some 23,some 41⟩,.stop 5 2 30 (-3)),
    (⟨some 59,some 28,some 41,some 23,some 43⟩,.stop 5 2 34 (-3)),
    (⟨some 59,some 28,some 41,some 23,some 45⟩,.stop 5 2 28 (-8)),
    (⟨some 59,some 28,some 41,some 23,some 46⟩,.stop 5 2 39 (-3)),
    (⟨some 59,some 28,some 41,some 23,some 52⟩,.stop 5 2 43 (-3)),
    (⟨some 59,some 28,some 41,some 23,some 54⟩,.stop 7 2 122 (-15)),
    (⟨some 59,some 28,some 41,some 23,some 56⟩,.stop 7 2 118 (-15))])
  (.fork .l 47
  (.leaf [(⟨some 59,some 28,some 44,some 23,some 41⟩,.stop 5 2 40 (-4)),
    (⟨some 59,some 28,some 44,some 23,some 45⟩,.early 3 7 31 2 7 30)])
  (.leaf [(⟨some 59,some 28,some 47,some 23,some 41⟩,.stop 5 2 34 (-3))])))
  (.fork .l 50
  (.leaf [(⟨some 59,some 28,some 49,some 23,some 41⟩,.stop 5 2 47 (-9)),
    (⟨some 59,some 28,some 49,some 23,some 43⟩,.stop 5 2 67 (-9)),
    (⟨some 59,some 28,some 49,some 23,some 45⟩,.stop 2 5 52 (-16)),
    (⟨some 59,some 28,some 49,some 23,some 46⟩,.early 3 5 53 3 6 0),
    (⟨some 59,some 28,some 49,some 23,some 52⟩,.early 3 5 55 3 6 0),
    (⟨some 59,some 28,some 49,some 23,some 54⟩,.stop 7 2 112 (-15)),
    (⟨some 59,some 28,some 49,some 23,some 56⟩,.stop 7 2 106 (-15))])
  (.fork .l 58
  (.leaf [(⟨some 59,some 28,some 50,some 23,some 41⟩,.stop 5 2 38 (-4))])
  (.leaf [(⟨some 59,some 28,some 58,some 23,some 43⟩,.early 1 12 0 2 11 82)])))))

theorem fastSet11p0OK : test .fast fastSet11p0=true := by decide +kernel

def fastSet11p1 : Tree :=
  (.fork .l 32
  (.fork .m 30
  (.fork .l 8
  (.fork .m 23
  (.leaf [(⟨some 59,some 32,some 7,some 22,some 5⟩,.early 2 3 26 2 3 2),
    (⟨some 59,some 32,some 7,some 22,some 17⟩,.stop 3 2 31 (-3)),
    (⟨some 59,some 32,some 7,some 22,some 25⟩,.early 2 4 0 3 3 34),
    (⟨some 59,some 32,some 7,some 22,some 41⟩,.early 3 2 28 5 2 12),
    (⟨some 59,some 32,some 7,some 22,some 49⟩,.early 2 5 49 5 3 0),
    (⟨some 59,some 32,some 7,some 22,some 53⟩,.early 2 3 28 2 3 4),
    (⟨some 59,some 32,some 7,some 22,some 22⟩,.early 2 5 118 2 11 90),
    (⟨some 59,some 32,some 7,some 22,some 47⟩,.early 2 5 132 2 11 94)])
  (.leaf [(⟨some 59,some 32,some 7,some 23,some 25⟩,.stop 3 2 36 (-4)),
    (⟨some 59,some 32,some 7,some 23,some 49⟩,.stop 3 2 40 (-6)),
    (⟨some 59,some 32,some 7,some 23,some 22⟩,.early 2 5 128 2 11 94)]))
  (.fork .k 32
  (.leaf [(⟨some 59,some 30,some 8,some 23,some 4⟩,.early 3 4 59 3 5 0),
    (⟨some 59,some 30,some 8,some 23,some 29⟩,.stop 3 2 40 (-6)),
    (⟨some 59,some 30,some 8,some 23,some 37⟩,.stop 3 2 38 (-6))])
  (.fork .l 23
  (.leaf [(⟨some 59,some 32,some 8,some 23,some 4⟩,.early 3 4 57 3 5 0),
    (⟨some 59,some 32,some 8,some 23,some 25⟩,.stop 3 2 40 4),
    (⟨some 59,some 32,some 8,some 23,some 29⟩,.stop 3 2 38 (-6)),
    (⟨some 59,some 32,some 8,some 23,some 30⟩,.stop 7 2 79 11),
    (⟨some 59,some 32,some 8,some 23,some 37⟩,.stop 3 2 36 (-6)),
    (⟨some 59,some 32,some 8,some 23,some 41⟩,.stop 3 2 39 (-5)),
    (⟨some 59,some 32,some 8,some 23,some 45⟩,.early 5 3 51 2 7 12),
    (⟨some 59,some 32,some 8,some 23,some 49⟩,.early 2 3 61 4 2 0)])
  (.leaf [(⟨some 59,some 32,some 23,some 22,some 32⟩,.early 2 3 48 2 11 0),
    (⟨some 59,some 32,some 23,some 22,some 51⟩,.early 2 3 52 2 11 0)]))))
  (.fork .m 45
  (.fork .m 42
  (.leaf [(⟨some 59,some 32,some 23,some 30,some 8⟩,.stop 7 2 79 11),
    (⟨some 59,some 32,some 23,some 30,some 32⟩,.early 2 3 45 2 8 0),
    (⟨some 59,some 32,some 23,some 30,some 51⟩,.early 2 3 49 2 8 0)])
  (.leaf [(⟨some 59,some 32,some 23,some 42,some 49⟩,.early 3 2 32 7 2 8)]))
  (.fork .m 48
  (.leaf [(⟨some 59,some 32,some 23,some 45,some 32⟩,.early 2 3 49 2 10 0),
    (⟨some 59,some 32,some 23,some 45,some 51⟩,.early 2 3 53 2 10 0)])
  (.fork .m 51
  (.leaf [(⟨some 59,some 32,some 23,some 48,some 49⟩,.early 3 2 36 7 2 8)])
  (.leaf [(⟨some 59,some 32,some 23,some 51,some 49⟩,.early 2 7 39 7 3 0)])))))
  (.fork .l 47
  (.fork .k 32
  (.leaf [(⟨some 59,some 30,some 32,some 23,some 45⟩,.stop 3 2 73 7)])
  (.fork .l 44
  (.leaf [(⟨some 59,some 32,some 32,some 23,some 22⟩,.early 2 3 46 2 11 0),
    (⟨some 59,some 32,some 32,some 23,some 25⟩,.drift 3 2 0 false 39 4),
    (⟨some 59,some 32,some 32,some 23,some 30⟩,.early 2 3 43 2 8 0),
    (⟨some 59,some 32,some 32,some 23,some 41⟩,.stop 3 2 71 7),
    (⟨some 59,some 32,some 32,some 23,some 45⟩,.stop 3 2 71 7),
    (⟨some 59,some 32,some 32,some 23,some 49⟩,.early 2 3 47 2 10 0)])
  (.leaf [(⟨some 59,some 32,some 44,some 23,some 25⟩,.drift 3 2 0 false 31 4)])))
  (.fork .l 50
  (.leaf [(⟨some 59,some 32,some 47,some 23,some 25⟩,.early 2 4 0 3 3 28)])
  (.fork .l 51
  (.leaf [(⟨some 59,some 32,some 50,some 23,some 25⟩,.drift 3 2 0 false 29 4)])
  (.leaf [(⟨some 59,some 32,some 51,some 23,some 22⟩,.early 2 3 50 2 11 0),
    (⟨some 59,some 32,some 51,some 23,some 25⟩,.early 3 2 41 3 3 0),
    (⟨some 59,some 32,some 51,some 23,some 29⟩,.early 2 7 43 3 7 0),
    (⟨some 59,some 32,some 51,some 23,some 30⟩,.early 2 3 47 2 8 0),
    (⟨some 59,some 32,some 51,some 23,some 41⟩,.stop 3 2 75 7),
    (⟨some 59,some 32,some 51,some 23,some 49⟩,.early 2 3 51 2 10 0)])))))

theorem fastSet11p1OK : test .fast fastSet11p1=true := by decide +kernel

def fastSet11p2 : Tree :=
  (.fork .k 46
  (.fork .l 50
  (.fork .l 44
  (.leaf [(⟨some 59,some 45,some 27,some 23,some 4⟩,.early 2 3 23 2 2 5),
    (⟨some 59,some 45,some 27,some 23,some 8⟩,.stop 3 2 34 2),
    (⟨some 59,some 45,some 27,some 23,some 22⟩,.early 3 2 28 5 2 34),
    (⟨some 59,some 45,some 27,some 23,some 25⟩,.stop 5 2 26 1),
    (⟨some 59,some 45,some 27,some 23,some 29⟩,.stop 2 3 42 (-6)),
    (⟨some 59,some 45,some 27,some 23,some 30⟩,.early 5 2 26 5 2 0),
    (⟨some 59,some 45,some 27,some 23,some 32⟩,.early 5 2 24 5 2 0),
    (⟨some 59,some 45,some 27,some 23,some 41⟩,.stop 5 2 28 (-6)),
    (⟨some 59,some 45,some 27,some 23,some 42⟩,.early 5 2 18 5 2 0),
    (⟨some 59,some 45,some 27,some 23,some 48⟩,.early 5 2 20 5 2 0),
    (⟨some 59,some 45,some 27,some 23,some 49⟩,.early 2 3 31 2 3 0),
    (⟨some 59,some 45,some 27,some 23,some 51⟩,.stop 3 2 29 1),
    (⟨some 59,some 45,some 27,some 23,some 54⟩,.early 2 3 24 2 2 4),
    (⟨some 59,some 45,some 27,some 23,some 56⟩,.early 2 3 26 2 2 8)])
  (.fork .l 47
  (.leaf [(⟨some 59,some 45,some 44,some 23,some 25⟩,.drift 5 2 17 false 13 0),
    (⟨some 59,some 45,some 44,some 23,some 32⟩,.drift 5 2 6 false 130 0)])
  (.leaf [(⟨some 59,some 45,some 47,some 23,some 8⟩,.stop 3 2 40 (-5)),
    (⟨some 59,some 45,some 47,some 23,some 25⟩,.stop 3 2 30 2),
    (⟨some 59,some 45,some 47,some 23,some 58⟩,.stop 3 2 30 (-5))])))
  (.fork .k 45
  (.leaf [(⟨some 59,some 32,some 60,some 23,some 25⟩,.early 3 2 41 3 3 0)])
  (.fork .l 51
  (.leaf [(⟨some 59,some 45,some 50,some 23,some 25⟩,.drift 5 2 17 false 11 0),
    (⟨some 59,some 45,some 50,some 23,some 32⟩,.drift 5 2 6 false 126 0)])
  (.leaf [(⟨some 59,some 45,some 51,some 23,some 8⟩,.stop 3 2 42 (-5)),
    (⟨some 59,some 45,some 51,some 23,some 25⟩,.stop 5 2 31 2),
    (⟨some 59,some 45,some 51,some 23,some 32⟩,.early 2 3 36 4 2 0),
    (⟨some 59,some 45,some 51,some 23,some 58⟩,.stop 3 2 32 (-5))]))))
  (.fork .m 25
  (.fork .l 8
  (.fork .m 23
  (.leaf [(⟨some 59,some 46,some 7,some 22,some 5⟩,.early 2 3 24 2 3 2),
    (⟨some 59,some 46,some 7,some 22,some 17⟩,.stop 3 2 27 (-3)),
    (⟨some 59,some 46,some 7,some 22,some 25⟩,.early 2 4 0 3 3 32),
    (⟨some 59,some 46,some 7,some 22,some 41⟩,.early 3 2 24 5 2 12),
    (⟨some 59,some 46,some 7,some 22,some 49⟩,.early 3 4 0 2 5 68),
    (⟨some 59,some 46,some 7,some 22,some 53⟩,.early 2 3 26 2 3 4),
    (⟨some 59,some 46,some 7,some 22,some 22⟩,.early 2 5 112 2 11 76),
    (⟨some 59,some 46,some 7,some 22,some 47⟩,.early 2 5 126 2 11 80)])
  (.leaf [(⟨some 59,some 46,some 7,some 23,some 25⟩,.stop 3 2 32 (-4)),
    (⟨some 59,some 46,some 7,some 23,some 49⟩,.stop 2 7 66 7),
    (⟨some 59,some 46,some 7,some 23,some 22⟩,.early 2 5 122 2 11 80)]))
  (.fork .l 23
  (.leaf [(⟨some 59,some 46,some 8,some 23,some 4⟩,.early 3 4 55 3 5 0),
    (⟨some 59,some 46,some 8,some 23,some 25⟩,.stop 3 2 36 4),
    (⟨some 59,some 46,some 8,some 23,some 29⟩,.stop 3 2 36 (-6)),
    (⟨some 59,some 46,some 8,some 23,some 30⟩,.stop 7 2 77 11),
    (⟨some 59,some 46,some 8,some 23,some 37⟩,.stop 3 2 34 (-6)),
    (⟨some 59,some 46,some 8,some 23,some 41⟩,.stop 3 2 35 (-5))])
  (.leaf [(⟨some 59,some 46,some 23,some 22,some 32⟩,.early 2 3 44 2 11 0)])))
  (.fork .m 33
  (.fork .m 30
  (.leaf [(⟨some 59,some 46,some 23,some 25,some 7⟩,.stop 3 2 34 (-4)),
    (⟨some 59,some 46,some 23,some 25,some 8⟩,.stop 3 2 34 4),
    (⟨some 59,some 46,some 23,some 25,some 32⟩,.drift 3 2 0 false 37 4),
    (⟨some 59,some 46,some 23,some 25,some 44⟩,.drift 3 2 0 false 29 4),
    (⟨some 59,some 46,some 23,some 25,some 47⟩,.early 2 4 0 3 3 26),
    (⟨some 59,some 46,some 23,some 25,some 49⟩,.drift 3 2 9 false 12 1),
    (⟨some 59,some 46,some 23,some 25,some 50⟩,.drift 3 2 0 false 27 4),
    (⟨some 59,some 46,some 23,some 25,some 60⟩,.drift 3 2 0 false 37 4)])
  (.leaf [(⟨some 59,some 46,some 23,some 30,some 8⟩,.stop 7 2 77 11),
    (⟨some 59,some 46,some 23,some 30,some 32⟩,.early 2 3 41 2 8 0)]))
  (.fork .m 41
  (.leaf [(⟨some 59,some 46,some 23,some 33,some 7⟩,.stop 3 2 34 (-4))])
  (.fork .m 45
  (.leaf [(⟨some 59,some 46,some 23,some 41,some 8⟩,.stop 3 2 35 (-5)),
    (⟨some 59,some 46,some 23,some 41,some 32⟩,.early 3 7 9 2 7 38)])
  (.leaf [(⟨some 59,some 46,some 23,some 45,some 32⟩,.early 2 3 45 2 10 0)]))))))

theorem fastSet11p2OK : test .fast fastSet11p2=true := by decide +kernel

def fastSet11p3 : Tree :=
  (.fork .l 27
  (.fork .m 25
  (.fork .l 23
  (.fork .k 49
  (.leaf [(⟨some 59,some 47,some 22,some 23,some 7⟩,.stop 2 5 54 8),
    (⟨some 59,some 47,some 22,some 23,some 8⟩,.stop 2 7 72 10),
    (⟨some 59,some 47,some 22,some 23,some 22⟩,.stop 2 5 58 8),
    (⟨some 59,some 47,some 22,some 23,some 43⟩,.stop 2 5 60 8),
    (⟨some 59,some 47,some 22,some 23,some 58⟩,.stop 2 7 74 10)])
  (.fork .l 8
  (.leaf [(⟨some 59,some 49,some 5,some 23,some 43⟩,.early 2 3 18 2 2 2)])
  (.leaf [(⟨some 59,some 49,some 8,some 23,some 43⟩,.stop 3 2 40 (-5))])))
  (.fork .m 8
  (.leaf [(⟨some 59,some 47,some 23,some 7,some 22⟩,.drift 2 5 4 true 32 0)])
  (.fork .m 23
  (.leaf [(⟨some 59,some 47,some 23,some 8,some 42⟩,.early 5 4 17 2 7 41),
    (⟨some 59,some 47,some 23,some 8,some 44⟩,.early 5 4 18 2 7 42),
    (⟨some 59,some 47,some 23,some 8,some 48⟩,.early 5 4 17 2 7 41),
    (⟨some 59,some 47,some 23,some 8,some 50⟩,.early 5 4 17 2 7 41),
    (⟨some 59,some 47,some 23,some 8,some 56⟩,.early 5 4 37 2 7 39)])
  (.leaf [(⟨some 59,some 47,some 23,some 23,some 56⟩,.early 3 4 12 2 5 16)]))))
  (.fork .m 43
  (.fork .m 32
  (.leaf [(⟨some 59,some 47,some 23,some 25,some 27⟩,.stop 3 2 25 (-7)),
    (⟨some 59,some 47,some 23,some 25,some 30⟩,.early 1 4 0 3 2 26),
    (⟨some 59,some 47,some 23,some 25,some 42⟩,.early 5 2 51 3 3 0),
    (⟨some 59,some 47,some 23,some 25,some 44⟩,.early 5 2 51 3 3 0),
    (⟨some 59,some 47,some 23,some 25,some 47⟩,.stop 3 2 27 (-7)),
    (⟨some 59,some 47,some 23,some 25,some 48⟩,.early 5 2 57 3 3 0),
    (⟨some 59,some 47,some 23,some 25,some 50⟩,.early 5 2 45 3 3 0),
    (⟨some 59,some 47,some 23,some 25,some 51⟩,.stop 3 2 29 (-7)),
    (⟨some 59,some 47,some 23,some 25,some 56⟩,.stop 5 2 47 8)])
  (.leaf [(⟨some 59,some 47,some 23,some 32,some 42⟩,.early 3 4 9 2 5 23),
    (⟨some 59,some 47,some 23,some 32,some 44⟩,.early 3 4 10 2 5 24),
    (⟨some 59,some 47,some 23,some 32,some 47⟩,.early 3 3 45 2 3 14),
    (⟨some 59,some 47,some 23,some 32,some 48⟩,.early 3 4 9 2 5 21),
    (⟨some 59,some 47,some 23,some 32,some 50⟩,.early 3 4 9 2 5 25),
    (⟨some 59,some 47,some 23,some 32,some 51⟩,.early 3 3 47 2 3 14)]))
  (.fork .m 58
  (.leaf [(⟨some 59,some 47,some 23,some 43,some 56⟩,.early 3 4 12 2 5 18)])
  (.leaf [(⟨some 59,some 47,some 23,some 58,some 47⟩,.stop 3 2 27 (-9)),
    (⟨some 59,some 47,some 23,some 58,some 51⟩,.stop 3 2 29 (-9)),
    (⟨some 59,some 47,some 23,some 58,some 56⟩,.early 5 4 39 2 7 39)]))))
  (.fork .l 47
  (.fork .k 47
  (.fork .l 44
  (.leaf [(⟨some 59,some 46,some 32,some 23,some 22⟩,.early 2 3 42 2 11 0),
    (⟨some 59,some 46,some 32,some 23,some 25⟩,.drift 3 2 0 false 37 4),
    (⟨some 59,some 46,some 32,some 23,some 30⟩,.early 2 3 39 2 8 0),
    (⟨some 59,some 46,some 32,some 23,some 41⟩,.early 3 7 9 2 7 38),
    (⟨some 59,some 46,some 32,some 23,some 45⟩,.stop 3 2 69 7),
    (⟨some 59,some 46,some 32,some 23,some 49⟩,.early 2 3 43 2 10 0)])
  (.leaf [(⟨some 59,some 46,some 44,some 23,some 25⟩,.drift 3 2 0 false 29 4)]))
  (.fork .l 30
  (.leaf [(⟨some 59,some 47,some 27,some 23,some 4⟩,.stop 3 2 38 (-10)),
    (⟨some 59,some 47,some 27,some 23,some 7⟩,.drift 3 2 3 true 27 0),
    (⟨some 59,some 47,some 27,some 23,some 8⟩,.drift 3 2 2 true 31 0),
    (⟨some 59,some 47,some 27,some 23,some 25⟩,.stop 3 2 25 (-7)),
    (⟨some 59,some 47,some 27,some 23,some 29⟩,.stop 3 2 26 (-8)),
    (⟨some 59,some 47,some 27,some 23,some 54⟩,.stop 3 2 40 (-10)),
    (⟨some 59,some 47,some 27,some 23,some 56⟩,.stop 3 2 38 (-10))])
  (.leaf [(⟨some 59,some 47,some 30,some 23,some 25⟩,.early 1 4 0 3 2 26)])))
  (.fork .l 51
  (.fork .l 50
  (.leaf [(⟨some 59,some 46,some 47,some 23,some 25⟩,.early 2 4 0 3 3 26)])
  (.leaf [(⟨some 59,some 46,some 50,some 23,some 25⟩,.drift 3 2 0 false 27 4)]))
  (.fork .k 47
  (.leaf [(⟨some 59,some 46,some 60,some 23,some 25⟩,.drift 3 2 0 false 37 4)])
  (.leaf [(⟨some 59,some 47,some 51,some 23,some 4⟩,.early 3 4 13 2 5 5),
    (⟨some 59,some 47,some 51,some 23,some 22⟩,.drift 2 3 43 false 12 0),
    (⟨some 59,some 47,some 51,some 23,some 25⟩,.stop 3 2 29 (-7)),
    (⟨some 59,some 47,some 51,some 23,some 54⟩,.early 3 4 14 2 5 4),
    (⟨some 59,some 47,some 51,some 23,some 56⟩,.early 3 4 16 2 5 16),
    (⟨some 59,some 47,some 51,some 23,some 58⟩,.stop 3 2 29 (-9))])))))

theorem fastSet11p3OK : test .fast fastSet11p3=true := by decide +kernel

def fastSet11p4 : Tree :=
  (.fork .l 24
  (.fork .m 41
  (.fork .k 52
  (.fork .l 22
  (.leaf [(⟨some 59,some 50,some 5,some 23,some 8⟩,.early 2 5 26 2 5 2)])
  (.fork .l 23
  (.leaf [(⟨some 59,some 50,some 22,some 23,some 8⟩,.early 5 2 164 12 3 0)])
  (.leaf [(⟨some 59,some 50,some 23,some 8,some 5⟩,.early 2 5 26 2 5 2),
    (⟨some 59,some 50,some 23,some 8,some 30⟩,.stop 5 2 55 9),
    (⟨some 59,some 50,some 23,some 8,some 41⟩,.early 3 5 9 2 5 30),
    (⟨some 59,some 50,some 23,some 8,some 45⟩,.stop 5 2 63 11),
    (⟨some 59,some 50,some 23,some 8,some 53⟩,.early 2 5 28 2 5 4),
    (⟨some 59,some 50,some 23,some 8,some 22⟩,.early 5 2 156 12 3 0)])))
  (.fork .l 22
  (.leaf [(⟨some 59,some 52,some 8,some 23,some 4⟩,.stop 3 2 60 (-11)),
    (⟨some 59,some 52,some 8,some 23,some 41⟩,.stop 3 2 43 (-5)),
    (⟨some 59,some 52,some 8,some 23,some 43⟩,.early 2 5 26 3 3 51),
    (⟨some 59,some 52,some 8,some 23,some 46⟩,.early 3 4 9 2 5 45),
    (⟨some 59,some 52,some 8,some 23,some 51⟩,.early 3 4 11 2 5 51),
    (⟨some 59,some 52,some 8,some 23,some 52⟩,.early 3 4 9 2 5 47)])
  (.fork .l 23
  (.leaf [(⟨some 59,some 52,some 22,some 23,some 43⟩,.stop 2 5 56 7)])
  (.leaf [(⟨some 59,some 52,some 23,some 33,some 5⟩,.early 2 3 20 2 3 2),
    (⟨some 59,some 52,some 23,some 33,some 7⟩,.stop 3 2 38 (-4)),
    (⟨some 59,some 52,some 23,some 33,some 25⟩,.early 2 4 0 3 3 28),
    (⟨some 59,some 52,some 23,some 33,some 53⟩,.early 2 3 22 2 3 4)]))))
  (.fork .k 52
  (.fork .m 48
  (.fork .m 46
  (.leaf [(⟨some 59,some 49,some 23,some 43,some 8⟩,.stop 3 2 40 (-5)),
    (⟨some 59,some 49,some 23,some 43,some 58⟩,.stop 3 2 30 (-5))])
  (.leaf [(⟨some 59,some 49,some 23,some 46,some 8⟩,.stop 3 2 54 8)]))
  (.fork .l 23
  (.leaf [(⟨some 59,some 49,some 22,some 48,some 3⟩,.early 2 5 61 4 6 0),
    (⟨some 59,some 49,some 22,some 48,some 8⟩,.early 2 5 45 5 5 0),
    (⟨some 59,some 49,some 22,some 48,some 11⟩,.early 2 5 49 4 6 0),
    (⟨some 59,some 49,some 22,some 48,some 15⟩,.early 2 5 45 4 6 0),
    (⟨some 59,some 49,some 22,some 48,some 24⟩,.early 2 5 33 5 5 0),
    (⟨some 59,some 49,some 22,some 48,some 25⟩,.early 2 5 47 4 6 0),
    (⟨some 59,some 49,some 22,some 48,some 26⟩,.early 5 2 21 8 2 0),
    (⟨some 59,some 49,some 22,some 48,some 27⟩,.early 2 5 45 5 5 0),
    (⟨some 59,some 49,some 22,some 48,some 31⟩,.early 5 5 10 2 5 39),
    (⟨some 59,some 49,some 22,some 48,some 36⟩,.early 2 5 47 7 5 0),
    (⟨some 59,some 49,some 22,some 48,some 38⟩,.early 2 5 33 7 5 0),
    (⟨some 59,some 49,some 22,some 48,some 40⟩,.early 2 5 35 7 5 0),
    (⟨some 59,some 49,some 22,some 48,some 53⟩,.early 2 5 47 4 6 0),
    (⟨some 59,some 49,some 22,some 48,some 59⟩,.early 2 5 31 5 5 0),
    (⟨some 59,some 49,some 22,some 48,some 61⟩,.early 2 5 47 4 6 0),
    (⟨some 59,some 49,some 22,some 48,some 63⟩,.early 2 5 49 4 6 0),
    (⟨some 59,some 49,some 22,some 48,some 68⟩,.early 2 5 47 6 6 0)])
  (.leaf [(⟨some 59,some 49,some 23,some 48,some 5⟩,.stop 5 2 47 (-3)),
    (⟨some 59,some 49,some 23,some 48,some 58⟩,.early 2 5 31 5 5 0)])))
  (.fork .m 46
  (.leaf [(⟨some 59,some 52,some 23,some 41,some 5⟩,.early 2 3 18 2 3 2),
    (⟨some 59,some 52,some 23,some 41,some 8⟩,.stop 3 2 39 (-5)),
    (⟨some 59,some 52,some 23,some 41,some 25⟩,.early 2 4 0 3 3 26),
    (⟨some 59,some 52,some 23,some 41,some 32⟩,.early 3 7 9 2 7 38),
    (⟨some 59,some 52,some 23,some 41,some 53⟩,.early 2 3 20 2 3 4)])
  (.leaf [(⟨some 59,some 52,some 23,some 46,some 8⟩,.early 3 5 12 2 7 39),
    (⟨some 59,some 52,some 23,some 46,some 25⟩,.early 2 5 27 3 3 12),
    (⟨some 59,some 52,some 23,some 46,some 60⟩,.early 3 4 7 2 5 33)]))))
  (.fork .l 41
  (.fork .k 50
  (.fork .l 32
  (.leaf [(⟨some 59,some 49,some 24,some 23,some 45⟩,.early 2 3 22 2 2 0)])
  (.leaf [(⟨some 59,some 49,some 32,some 23,some 45⟩,.early 2 3 30 4 2 0)]))
  (.fork .l 30
  (.leaf [(⟨some 59,some 50,some 24,some 23,some 45⟩,.early 2 3 22 2 3 0)])
  (.fork .l 32
  (.leaf [(⟨some 59,some 50,some 30,some 23,some 8⟩,.stop 5 2 57 9)])
  (.leaf [(⟨some 59,some 50,some 32,some 23,some 45⟩,.drift 5 2 7 false 78 0)]))))
  (.fork .k 50
  (.fork .l 59
  (.leaf [(⟨some 59,some 49,some 58,some 23,some 43⟩,.stop 3 2 30 (-5))])
  (.leaf [(⟨some 59,some 49,some 59,some 23,some 45⟩,.early 2 3 20 2 2 0)]))
  (.fork .l 53
  (.leaf [(⟨some 59,some 50,some 41,some 23,some 8⟩,.early 3 5 9 2 5 30)])
  (.fork .l 59
  (.leaf [(⟨some 59,some 50,some 53,some 23,some 8⟩,.early 2 5 28 2 5 4)])
  (.leaf [(⟨some 59,some 50,some 59,some 23,some 45⟩,.early 2 3 20 2 3 0)]))))))

theorem fastSet11p4OK : test .fast fastSet11p4=true := by decide +kernel

def fastSet11p5 : Tree :=
  (.fork .l 32
  (.fork .l 22
  (.fork .l 8
  (.fork .m 43
  (.leaf [(⟨some 59,some 71,some 7,some 8,some 18⟩,.early 2 7 60 1 9 0),
    (⟨some 59,some 71,some 7,some 8,some 22⟩,.stop 2 7 66 10)])
  (.fork .m 58
  (.leaf [(⟨some 59,some 71,some 7,some 43,some 18⟩,.early 2 6 8 2 5 22),
    (⟨some 59,some 71,some 7,some 43,some 22⟩,.stop 2 5 54 8)])
  (.leaf [(⟨some 59,some 71,some 7,some 58,some 18⟩,.early 2 7 62 1 9 0),
    (⟨some 59,some 71,some 7,some 58,some 22⟩,.stop 2 7 68 10)])))
  (.fork .m 43
  (.fork .m 22
  (.leaf [(⟨some 59,some 71,some 8,some 8,some 18⟩,.early 2 5 20 7 2 57)])
  (.leaf [(⟨some 59,some 71,some 8,some 22,some 52⟩,.drift 2 3 4 true 38 1)]))
  (.fork .m 58
  (.leaf [(⟨some 59,some 71,some 8,some 43,some 18⟩,.early 2 5 22 7 2 59),
    (⟨some 59,some 71,some 8,some 43,some 50⟩,.early 2 3 50 6 2 0)])
  (.leaf [(⟨some 59,some 71,some 8,some 58,some 18⟩,.early 2 5 22 7 2 59)]))))
  (.fork .m 43
  (.fork .k 71
  (.fork .l 30
  (.leaf [(⟨some 59,some 52,some 25,some 23,some 4⟩,.early 1 8 0 2 7 52),
    (⟨some 59,some 52,some 25,some 23,some 33⟩,.early 2 4 0 3 3 28),
    (⟨some 59,some 52,some 25,some 23,some 41⟩,.early 2 4 0 3 3 26),
    (⟨some 59,some 52,some 25,some 23,some 45⟩,.drift 3 2 12 false 16 0),
    (⟨some 59,some 52,some 25,some 23,some 46⟩,.early 2 5 29 3 3 16),
    (⟨some 59,some 52,some 25,some 23,some 49⟩,.drift 3 2 0 false 31 5),
    (⟨some 59,some 52,some 25,some 23,some 51⟩,.early 2 5 35 3 3 22),
    (⟨some 59,some 52,some 25,some 23,some 52⟩,.early 2 5 31 3 3 18)])
  (.leaf [(⟨some 59,some 52,some 30,some 23,some 43⟩,.early 2 5 33 3 3 28)]))
  (.fork .l 23
  (.leaf [(⟨some 59,some 71,some 22,some 8,some 22⟩,.stop 2 7 70 10)])
  (.leaf [(⟨some 59,some 71,some 23,some 8,some 22⟩,.stop 2 7 72 10)])))
  (.fork .l 23
  (.fork .m 58
  (.leaf [(⟨some 59,some 71,some 22,some 43,some 22⟩,.stop 2 5 58 8),
    (⟨some 59,some 71,some 22,some 43,some 47⟩,.stop 2 5 54 6)])
  (.leaf [(⟨some 59,some 71,some 22,some 58,some 22⟩,.stop 2 7 72 10)]))
  (.fork .l 25
  (.fork .m 58
  (.leaf [(⟨some 59,some 71,some 23,some 43,some 22⟩,.stop 2 5 60 8)])
  (.leaf [(⟨some 59,some 71,some 23,some 58,some 22⟩,.stop 2 7 74 10)]))
  (.leaf [(⟨some 59,some 71,some 25,some 43,some 47⟩,.stop 3 2 27 (-7)),
    (⟨some 59,some 71,some 25,some 43,some 50⟩,.early 5 2 47 3 3 0)])))))
  (.fork .l 47
  (.fork .l 41
  (.fork .m 23
  (.fork .m 22
  (.leaf [(⟨some 59,some 71,some 32,some 8,some 32⟩,.early 3 3 31 2 3 23)])
  (.leaf [(⟨some 59,some 71,some 32,some 22,some 32⟩,.early 2 5 50 1 7 0)]))
  (.fork .k 71
  (.leaf [(⟨some 59,some 52,some 32,some 23,some 41⟩,.early 3 7 11 2 7 38),
    (⟨some 59,some 52,some 32,some 23,some 45⟩,.drift 5 2 7 false 86 0)])
  (.leaf [(⟨some 59,some 71,some 32,some 23,some 45⟩,.stop 3 2 73 7)])))
  (.fork .m 23
  (.fork .m 8
  (.leaf [(⟨some 59,some 71,some 44,some 7,some 46⟩,.stop 2 5 31 (-11))])
  (.leaf [(⟨some 59,some 71,some 44,some 8,some 46⟩,.early 3 5 7 2 5 27)]))
  (.fork .k 71
  (.leaf [(⟨some 59,some 52,some 41,some 23,some 4⟩,.early 7 3 18 2 7 47)])
  (.leaf [(⟨some 59,some 71,some 44,some 25,some 46⟩,.early 3 4 7 2 5 23)]))))
  (.fork .l 50
  (.fork .m 25
  (.fork .m 22
  (.leaf [(⟨some 59,some 71,some 47,some 8,some 18⟩,.early 2 5 20 7 2 59),
    (⟨some 59,some 71,some 47,some 8,some 32⟩,.early 2 3 52 6 2 0),
    (⟨some 59,some 71,some 47,some 8,some 46⟩,.early 2 3 50 6 2 0)])
  (.leaf [(⟨some 59,some 71,some 47,some 22,some 32⟩,.stop 2 3 52 6)]))
  (.fork .m 58
  (.leaf [(⟨some 59,some 71,some 47,some 25,some 46⟩,.early 5 2 45 3 3 0)])
  (.leaf [(⟨some 59,some 71,some 47,some 58,some 18⟩,.early 3 4 30 2 5 39),
    (⟨some 59,some 71,some 47,some 58,some 32⟩,.early 2 3 54 6 2 0),
    (⟨some 59,some 71,some 47,some 58,some 46⟩,.early 2 3 52 6 2 0)])))
  (.fork .m 23
  (.fork .m 8
  (.leaf [(⟨some 59,some 71,some 50,some 7,some 46⟩,.stop 2 5 29 (-11))])
  (.leaf [(⟨some 59,some 71,some 50,some 8,some 46⟩,.early 3 5 7 2 5 25)]))
  (.fork .k 71
  (.leaf [(⟨some 59,some 52,some 60,some 23,some 46⟩,.early 3 4 9 2 5 35),
    (⟨some 59,some 52,some 60,some 23,some 51⟩,.early 3 4 11 2 5 41),
    (⟨some 59,some 52,some 60,some 23,some 52⟩,.early 3 4 9 2 5 37)])
  (.leaf [(⟨some 59,some 71,some 50,some 25,some 45⟩,.early 2 4 0 3 3 24),
    (⟨some 59,some 71,some 50,some 25,some 46⟩,.early 3 4 7 2 5 21)]))))))

theorem fastSet11p5OK : test .fast fastSet11p5=true := by decide +kernel

def fastSet11p6 : Tree :=
  (.fork .m 46
  (.fork .l 60
  (.fork .m 43
  (.leaf [(⟨some 59,some 71,some 58,some 8,some 18⟩,.early 3 4 28 2 5 37)])
  (.leaf [(⟨some 59,some 71,some 58,some 43,some 18⟩,.early 3 4 28 2 5 41),
    (⟨some 59,some 71,some 58,some 43,some 47⟩,.stop 3 2 27 (-9)),
    (⟨some 59,some 71,some 58,some 43,some 50⟩,.early 2 3 52 6 2 0)]))
  (.fork .m 22
  (.leaf [(⟨some 59,some 71,some 60,some 8,some 18⟩,.early 2 5 20 7 2 51)])
  (.leaf [(⟨some 59,some 71,some 60,some 22,some 52⟩,.drift 2 3 4 true 28 1)])))
  (.fork .m 58
  (.fork .m 52
  (.leaf [(⟨some 59,some 71,some 60,some 46,some 50⟩,.early 3 7 7 2 7 33)])
  (.leaf [(⟨some 59,some 71,some 60,some 52,some 50⟩,.early 3 7 7 2 7 35)]))
  (.fork .l 60
  (.leaf [(⟨some 59,some 71,some 58,some 58,some 18⟩,.early 3 4 28 2 5 39)])
  (.leaf [(⟨some 59,some 71,some 60,some 58,some 18⟩,.early 2 5 22 7 2 51)]))))

theorem fastSet11p6OK : test .fast fastSet11p6=true := by decide +kernel

def fastSet11 : Tree := (.both (.both fastSet11p0 (.both fastSet11p1 fastSet11p2)) (.both (.both fastSet11p3 fastSet11p4) (.both fastSet11p5 fastSet11p6)))

theorem fastSet11OK : test .fast fastSet11=true :=
  (combine (combine fastSet11p0OK (combine fastSet11p1OK fastSet11p2OK)) (combine (combine fastSet11p3OK fastSet11p4OK) (combine fastSet11p5OK fastSet11p6OK)))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.fastSet11p0OK
#print axioms Goldbach18.Tree65.fastSet11p1OK
#print axioms Goldbach18.Tree65.fastSet11p2OK
#print axioms Goldbach18.Tree65.fastSet11p3OK
#print axioms Goldbach18.Tree65.fastSet11p4OK
#print axioms Goldbach18.Tree65.fastSet11p5OK
#print axioms Goldbach18.Tree65.fastSet11p6OK
#print axioms Goldbach18.Tree65.fastSet11OK
