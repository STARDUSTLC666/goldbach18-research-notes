import Tree65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 RMask64

def fastSet08p0 : Tree :=
  (.fork .m 43
  (.fork .l 23
  (.leaf [(⟨some 32,some 64,some 22,some 23,some 8⟩,.early 3 5 7 5 2 29),
    (⟨some 32,some 64,some 22,some 23,some 14⟩,.stop 3 2 55 7),
    (⟨some 32,some 64,some 22,some 23,some 16⟩,.stop 3 2 53 7),
    (⟨some 32,some 64,some 22,some 23,some 22⟩,.stop 3 2 63 7),
    (⟨some 32,some 64,some 22,some 23,some 43⟩,.stop 3 2 65 7),
    (⟨some 32,some 64,some 22,some 23,some 46⟩,.early 3 2 37 2 2 17),
    (⟨some 32,some 64,some 22,some 23,some 52⟩,.early 3 2 39 2 2 17),
    (⟨some 32,some 64,some 22,some 23,some 54⟩,.early 3 5 7 5 2 29),
    (⟨some 32,some 64,some 22,some 23,some 56⟩,.early 3 5 7 5 2 27),
    (⟨some 32,some 64,some 22,some 23,some 58⟩,.early 3 5 7 5 2 31),
    (⟨some 32,some 64,some 22,some 23,some 67⟩,.stop 3 2 53 7)])
  (.leaf [(⟨some 32,some 64,some 23,some 23,some 22⟩,.stop 3 2 65 7),
    (⟨some 32,some 64,some 23,some 23,some 58⟩,.stop 2 3 77 (-10)),
    (⟨some 32,some 64,some 23,some 23,some 8⟩,.stop 2 2 99 (-11)),
    (⟨some 32,some 64,some 23,some 23,some 14⟩,.early 2 3 177 11 2 0),
    (⟨some 32,some 64,some 23,some 23,some 45⟩,.early 3 2 110 2 2 100)]))
  (.fork .m 46
  (.leaf [(⟨some 32,some 64,some 23,some 43,some 17⟩,.stop 2 3 27 (-3)),
    (⟨some 32,some 64,some 23,some 43,some 22⟩,.stop 3 2 67 7),
    (⟨some 32,some 64,some 23,some 43,some 41⟩,.early 2 6 70 2 8 0),
    (⟨some 32,some 64,some 23,some 43,some 58⟩,.stop 2 3 81 (-10)),
    (⟨some 32,some 64,some 23,some 43,some 65⟩,.stop 2 3 33 (-4)),
    (⟨some 32,some 64,some 23,some 43,some 8⟩,.stop 2 2 103 (-11)),
    (⟨some 32,some 64,some 23,some 43,some 14⟩,.early 2 3 179 11 2 0),
    (⟨some 32,some 64,some 23,some 43,some 45⟩,.early 3 2 112 2 2 104)])
  (.fork .m 52
  (.leaf [(⟨some 32,some 64,some 23,some 46,some 14⟩,.early 5 2 79 11 3 0),
    (⟨some 32,some 64,some 23,some 46,some 45⟩,.early 2 6 55 2 5 64),
    (⟨some 32,some 64,some 23,some 46,some 60⟩,.early 2 4 41 2 3 38)])
  (.leaf [(⟨some 32,some 64,some 23,some 52,some 14⟩,.early 5 2 81 11 3 0),
    (⟨some 32,some 64,some 23,some 52,some 45⟩,.early 2 6 57 2 5 64),
    (⟨some 32,some 64,some 23,some 52,some 60⟩,.early 2 4 41 2 3 40)]))))

theorem fastSet08p0OK : test .fast fastSet08p0=true := by decide +kernel

def fastSet08p1 : Tree :=
  (.fork .l 58
  (.fork .g 34
  (.leaf [(⟨some 32,some 64,some 47,some 23,some 22⟩,.stop 3 2 67 7),
    (⟨some 32,some 64,some 47,some 23,some 58⟩,.stop 2 3 79 (-10)),
    (⟨some 32,some 64,some 47,some 23,some 8⟩,.stop 2 2 103 (-11)),
    (⟨some 32,some 64,some 47,some 23,some 14⟩,.early 2 3 179 11 2 0),
    (⟨some 32,some 64,some 47,some 23,some 16⟩,.early 2 4 161 5 3 0)])
  (.leaf [(⟨some 34,some 64,some 8,some 23,some 8⟩,.stop 3 2 76 (-10)),
    (⟨some 34,some 64,some 8,some 23,some 22⟩,.early 7 2 64 1 9 0),
    (⟨some 34,some 64,some 8,some 23,some 43⟩,.stop 3 2 78 (-10)),
    (⟨some 34,some 64,some 8,some 23,some 54⟩,.stop 3 2 76 (-10)),
    (⟨some 34,some 64,some 8,some 23,some 56⟩,.stop 3 2 74 (-10)),
    (⟨some 34,some 64,some 8,some 23,some 58⟩,.stop 3 2 78 (-10)),
    (⟨some 34,some 64,some 8,some 23,some 14⟩,.early 2 4 147 5 3 0),
    (⟨some 34,some 64,some 8,some 23,some 16⟩,.early 2 4 145 5 3 0)]))
  (.fork .l 69
  (.leaf [(⟨some 32,some 64,some 58,some 23,some 14⟩,.early 2 6 74 3 5 70),
    (⟨some 32,some 64,some 58,some 23,some 16⟩,.early 2 6 72 3 5 68),
    (⟨some 32,some 64,some 58,some 23,some 22⟩,.early 3 3 7 3 2 31),
    (⟨some 32,some 64,some 58,some 23,some 43⟩,.stop 2 3 79 (-10)),
    (⟨some 32,some 64,some 58,some 23,some 58⟩,.stop 2 3 75 (-10)),
    (⟨some 32,some 64,some 58,some 23,some 67⟩,.early 2 6 72 3 5 68),
    (⟨some 32,some 64,some 58,some 23,some 8⟩,.stop 2 2 99 (-11))])
  (.leaf [(⟨some 32,some 64,some 69,some 23,some 8⟩,.early 2 2 85 3 3 26),
    (⟨some 32,some 64,some 69,some 23,some 56⟩,.early 2 2 83 3 3 26),
    (⟨some 32,some 64,some 69,some 23,some 67⟩,.stop 3 2 84 7),
    (⟨some 32,some 64,some 69,some 23,some 58⟩,.stop 7 2 125 4)])))

theorem fastSet08p1OK : test .fast fastSet08p1=true := by decide +kernel

def fastSet08p2 : Tree :=
  (.fork .l 23
  (.leaf [(⟨some 34,some 64,some 22,some 23,some 8⟩,.stop 3 2 80 (-10)),
    (⟨some 34,some 64,some 22,some 23,some 22⟩,.early 5 2 43 2 2 19),
    (⟨some 34,some 64,some 22,some 23,some 41⟩,.early 7 3 79 2 7 54),
    (⟨some 34,some 64,some 22,some 23,some 43⟩,.early 5 2 45 2 2 19),
    (⟨some 34,some 64,some 22,some 23,some 46⟩,.early 2 6 76 3 7 50),
    (⟨some 34,some 64,some 22,some 23,some 52⟩,.early 2 6 78 3 7 56),
    (⟨some 34,some 64,some 22,some 23,some 54⟩,.stop 3 2 80 (-10)),
    (⟨some 34,some 64,some 22,some 23,some 56⟩,.stop 3 2 78 (-10)),
    (⟨some 34,some 64,some 22,some 23,some 58⟩,.stop 3 2 82 (-10))])
  (.fork .m 43
  (.leaf [(⟨some 34,some 64,some 23,some 23,some 8⟩,.stop 3 2 78 (-10)),
    (⟨some 34,some 64,some 23,some 23,some 22⟩,.early 5 2 43 2 2 21),
    (⟨some 34,some 64,some 23,some 23,some 58⟩,.stop 3 2 82 (-10)),
    (⟨some 34,some 64,some 23,some 23,some 14⟩,.early 2 2 75 7 3 159),
    (⟨some 34,some 64,some 23,some 23,some 45⟩,.early 2 6 233 2 8 187)])
  (.leaf [(⟨some 34,some 64,some 23,some 43,some 8⟩,.stop 3 2 80 (-10)),
    (⟨some 34,some 64,some 23,some 43,some 22⟩,.early 5 2 45 2 2 21),
    (⟨some 34,some 64,some 23,some 43,some 58⟩,.stop 3 2 84 (-10)),
    (⟨some 34,some 64,some 23,some 43,some 67⟩,.early 2 6 43 3 5 61),
    (⟨some 34,some 64,some 23,some 43,some 14⟩,.early 2 2 75 7 3 161),
    (⟨some 34,some 64,some 23,some 43,some 45⟩,.early 2 6 237 2 8 191)])))

theorem fastSet08p2OK : test .fast fastSet08p2=true := by decide +kernel

def fastSet08p3 : Tree :=
  (.fork .l 30
  (.fork .m 46
  (.leaf [(⟨some 34,some 64,some 23,some 45,some 41⟩,.early 2 6 83 3 10 0),
    (⟨some 34,some 64,some 23,some 45,some 14⟩,.drift 5 2 6 false 161 0),
    (⟨some 34,some 64,some 23,some 45,some 45⟩,.early 2 6 229 2 8 183),
    (⟨some 34,some 64,some 23,some 45,some 47⟩,.early 2 6 233 2 8 187)])
  (.fork .m 52
  (.leaf [(⟨some 34,some 64,some 23,some 46,some 30⟩,.early 2 6 5 3 5 23),
    (⟨some 34,some 64,some 23,some 46,some 14⟩,.early 5 2 149 19 3 0)])
  (.leaf [(⟨some 34,some 64,some 23,some 52,some 30⟩,.early 2 6 5 3 5 25),
    (⟨some 34,some 64,some 23,some 52,some 14⟩,.early 5 2 155 19 3 0)])))
  (.fork .l 44
  (.leaf [(⟨some 34,some 64,some 30,some 23,some 41⟩,.stop 2 2 64 (-4)),
    (⟨some 34,some 64,some 30,some 23,some 46⟩,.early 2 6 5 3 5 23),
    (⟨some 34,some 64,some 30,some 23,some 52⟩,.early 2 6 5 3 5 25),
    (⟨some 34,some 64,some 30,some 23,some 14⟩,.early 7 2 102 15 2 0),
    (⟨some 34,some 64,some 30,some 23,some 22⟩,.early 7 2 170 14 3 0)])
  (.leaf [(⟨some 34,some 64,some 44,some 23,some 56⟩,.stop 3 2 78 (-11)),
    (⟨some 34,some 64,some 44,some 23,some 14⟩,.early 7 2 102 14 3 0),
    (⟨some 34,some 64,some 44,some 23,some 22⟩,.early 7 2 160 14 3 0)])))

theorem fastSet08p3OK : test .fast fastSet08p3=true := by decide +kernel

def fastSet08p4 : Tree :=
  (.fork .l 49
  (.leaf [(⟨some 34,some 64,some 47,some 23,some 8⟩,.stop 3 2 80 (-10)),
    (⟨some 34,some 64,some 47,some 23,some 22⟩,.early 5 2 43 2 2 23),
    (⟨some 34,some 64,some 47,some 23,some 54⟩,.stop 3 2 72 (-10)),
    (⟨some 34,some 64,some 47,some 23,some 56⟩,.stop 3 2 70 (-10)),
    (⟨some 34,some 64,some 47,some 23,some 58⟩,.stop 3 2 84 (-10)),
    (⟨some 34,some 64,some 47,some 23,some 14⟩,.early 2 2 77 7 3 163),
    (⟨some 34,some 64,some 47,some 23,some 18⟩,.drift 7 2 8 false 114 0),
    (⟨some 34,some 64,some 47,some 23,some 41⟩,.drift 7 2 8 false 128 0)])
  (.fork .l 50
  (.leaf [(⟨some 34,some 64,some 49,some 23,some 54⟩,.stop 3 2 82 (-11)),
    (⟨some 34,some 64,some 49,some 23,some 56⟩,.stop 3 2 78 (-11)),
    (⟨some 34,some 64,some 49,some 23,some 8⟩,.early 2 2 173 3 10 0),
    (⟨some 34,some 64,some 49,some 23,some 14⟩,.drift 7 2 8 false 115 0),
    (⟨some 34,some 64,some 49,some 23,some 18⟩,.early 2 2 101 2 9 0),
    (⟨some 34,some 64,some 49,some 23,some 41⟩,.early 2 2 105 3 8 0),
    (⟨some 34,some 64,some 49,some 23,some 58⟩,.early 2 2 151 4 9 0)])
  (.leaf [(⟨some 34,some 64,some 50,some 23,some 56⟩,.stop 3 2 76 (-11)),
    (⟨some 34,some 64,some 50,some 23,some 14⟩,.early 7 2 98 14 3 0),
    (⟨some 34,some 64,some 50,some 23,some 22⟩,.early 7 2 158 14 3 0)])))

theorem fastSet08p4OK : test .fast fastSet08p4=true := by decide +kernel

def fastSet08p5 : Tree :=
  (.fork .g 36
  (.leaf [(⟨some 34,some 64,some 58,some 23,some 8⟩,.stop 3 2 78 (-10)),
    (⟨some 34,some 64,some 58,some 23,some 22⟩,.early 7 2 66 1 9 0),
    (⟨some 34,some 64,some 58,some 23,some 43⟩,.stop 3 2 82 (-10)),
    (⟨some 34,some 64,some 58,some 23,some 54⟩,.stop 3 2 78 (-10)),
    (⟨some 34,some 64,some 58,some 23,some 56⟩,.stop 3 2 76 (-10)),
    (⟨some 34,some 64,some 58,some 23,some 58⟩,.stop 3 2 80 (-10)),
    (⟨some 34,some 64,some 58,some 23,some 14⟩,.early 2 4 149 5 3 0),
    (⟨some 34,some 64,some 58,some 23,some 16⟩,.early 2 4 147 5 3 0),
    (⟨some 34,some 64,some 58,some 23,some 41⟩,.drift 2 2 3 false 102 4)])
  (.fork .l 22
  (.leaf [(⟨some 36,some 64,some 8,some 23,some 8⟩,.stop 3 2 74 (-10)),
    (⟨some 36,some 64,some 8,some 23,some 22⟩,.early 7 2 62 1 9 0),
    (⟨some 36,some 64,some 8,some 23,some 43⟩,.stop 3 2 76 (-10)),
    (⟨some 36,some 64,some 8,some 23,some 54⟩,.stop 3 2 74 (-10)),
    (⟨some 36,some 64,some 8,some 23,some 56⟩,.stop 3 2 72 (-10)),
    (⟨some 36,some 64,some 8,some 23,some 58⟩,.stop 3 2 76 (-10)),
    (⟨some 36,some 64,some 8,some 23,some 14⟩,.early 2 4 145 5 3 0),
    (⟨some 36,some 64,some 8,some 23,some 16⟩,.early 2 4 143 5 3 0)])
  (.leaf [(⟨some 36,some 64,some 22,some 23,some 8⟩,.stop 3 2 78 (-10)),
    (⟨some 36,some 64,some 22,some 23,some 22⟩,.early 5 2 41 2 2 17),
    (⟨some 36,some 64,some 22,some 23,some 41⟩,.early 7 3 77 2 7 52),
    (⟨some 36,some 64,some 22,some 23,some 43⟩,.early 5 2 43 2 2 17),
    (⟨some 36,some 64,some 22,some 23,some 46⟩,.early 2 6 74 3 7 50),
    (⟨some 36,some 64,some 22,some 23,some 52⟩,.early 2 6 76 3 7 56),
    (⟨some 36,some 64,some 22,some 23,some 54⟩,.stop 3 2 78 (-10)),
    (⟨some 36,some 64,some 22,some 23,some 56⟩,.stop 3 2 76 (-10)),
    (⟨some 36,some 64,some 22,some 23,some 58⟩,.stop 3 2 80 (-10))])))

theorem fastSet08p5OK : test .fast fastSet08p5=true := by decide +kernel

def fastSet08p6 : Tree :=
  (.fork .m 43
  (.leaf [(⟨some 36,some 64,some 23,some 23,some 8⟩,.stop 3 2 76 (-10)),
    (⟨some 36,some 64,some 23,some 23,some 22⟩,.early 5 2 41 2 2 19),
    (⟨some 36,some 64,some 23,some 23,some 58⟩,.stop 3 2 80 (-10)),
    (⟨some 36,some 64,some 23,some 23,some 14⟩,.early 2 2 71 7 3 157),
    (⟨some 36,some 64,some 23,some 23,some 45⟩,.early 2 6 229 2 8 183)])
  (.leaf [(⟨some 36,some 64,some 23,some 43,some 8⟩,.stop 3 2 78 (-10)),
    (⟨some 36,some 64,some 23,some 43,some 22⟩,.early 5 2 43 2 2 19),
    (⟨some 36,some 64,some 23,some 43,some 58⟩,.stop 3 2 82 (-10)),
    (⟨some 36,some 64,some 23,some 43,some 67⟩,.early 2 6 41 3 5 59),
    (⟨some 36,some 64,some 23,some 43,some 14⟩,.early 2 2 71 7 3 159),
    (⟨some 36,some 64,some 23,some 43,some 45⟩,.early 2 6 233 2 8 187)]))

theorem fastSet08p6OK : test .fast fastSet08p6=true := by decide +kernel

def fastSet08p7 : Tree :=
  (.fork .l 30
  (.fork .m 46
  (.leaf [(⟨some 36,some 64,some 23,some 45,some 41⟩,.early 2 6 81 3 10 0),
    (⟨some 36,some 64,some 23,some 45,some 14⟩,.drift 5 2 6 false 159 0),
    (⟨some 36,some 64,some 23,some 45,some 45⟩,.early 2 6 225 2 8 179),
    (⟨some 36,some 64,some 23,some 45,some 47⟩,.early 2 6 229 2 8 183)])
  (.fork .m 52
  (.leaf [(⟨some 36,some 64,some 23,some 46,some 30⟩,.early 2 6 4 3 5 24),
    (⟨some 36,some 64,some 23,some 46,some 14⟩,.early 5 2 145 19 3 0)])
  (.leaf [(⟨some 36,some 64,some 23,some 52,some 30⟩,.early 2 6 4 3 5 26),
    (⟨some 36,some 64,some 23,some 52,some 14⟩,.early 5 2 151 19 3 0)])))
  (.fork .l 44
  (.leaf [(⟨some 36,some 64,some 30,some 23,some 41⟩,.stop 2 2 62 (-4)),
    (⟨some 36,some 64,some 30,some 23,some 46⟩,.early 2 6 4 3 5 24),
    (⟨some 36,some 64,some 30,some 23,some 52⟩,.early 2 6 4 3 5 26),
    (⟨some 36,some 64,some 30,some 23,some 14⟩,.early 7 2 100 15 2 0),
    (⟨some 36,some 64,some 30,some 23,some 22⟩,.early 7 2 168 14 3 0)])
  (.leaf [(⟨some 36,some 64,some 44,some 23,some 56⟩,.stop 3 2 76 (-11)),
    (⟨some 36,some 64,some 44,some 23,some 14⟩,.early 7 2 100 14 3 0),
    (⟨some 36,some 64,some 44,some 23,some 22⟩,.early 7 2 158 14 3 0)])))

theorem fastSet08p7OK : test .fast fastSet08p7=true := by decide +kernel

def fastSet08 : Tree := (.both (.both (.both fastSet08p0 fastSet08p1) (.both fastSet08p2 fastSet08p3)) (.both (.both fastSet08p4 fastSet08p5) (.both fastSet08p6 fastSet08p7)))

theorem fastSet08OK : test .fast fastSet08=true :=
  (combine (combine (combine fastSet08p0OK fastSet08p1OK) (combine fastSet08p2OK fastSet08p3OK)) (combine (combine fastSet08p4OK fastSet08p5OK) (combine fastSet08p6OK fastSet08p7OK)))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.fastSet08p0OK
#print axioms Goldbach18.Tree65.fastSet08p1OK
#print axioms Goldbach18.Tree65.fastSet08p2OK
#print axioms Goldbach18.Tree65.fastSet08p3OK
#print axioms Goldbach18.Tree65.fastSet08p4OK
#print axioms Goldbach18.Tree65.fastSet08p5OK
#print axioms Goldbach18.Tree65.fastSet08p6OK
#print axioms Goldbach18.Tree65.fastSet08p7OK
#print axioms Goldbach18.Tree65.fastSet08OK
