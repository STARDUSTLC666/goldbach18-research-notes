import BraidMore
/-! The third certified row of the same blank computation. -/
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 12000
namespace TM17.Braid.Further
local notation "M" => table launchWord

def c111335 : Tape 17 := TwigColor.trial code labels 28 0 (zero 1 []) (one 7 (zero 1 (one 1 (zero 14 []))))
theorem e111335 : Go M 76 c111259 c111335 := by
  unfold Go
  decide +kernel

def c116761 : Tape 17 := gate (28+0+2) 14 (zero 1 []) (one 7 (zero 1 (one 1 (zero 14 []))))
theorem e116761 : Go M 5426 c111335 c116761 :=
  skip 28 0 14 5426 (zero 1 []) (one 7 (zero 1 (one 1 (zero 14 [])))) (by decide +kernel)

def c116844 : Tape 17 := TwigColor.trial code labels 27 0 (zero 1 []) (one 8 (zero 1 (one 1 (zero 14 []))))
theorem e116844 : Go M 83 c116761 c116844 := by
  unfold Go
  decide +kernel

def c132380 : Tape 17 := gate (27+0+2) 0 (zero 1 []) (one 8 (zero 1 (one 1 (zero 14 []))))
theorem e132380 : Go M 15536 c116844 c132380 :=
  skip 27 0 0 15536 (zero 1 []) (one 8 (zero 1 (one 1 (zero 14 [])))) (by decide +kernel)

def c132925 : Tape 17 := TwigColor.trial code labels 26 0 (zero 1 []) (one 12 (zero 1 (one 1 (zero 11 []))))
theorem e132925 : Go M 545 c132380 c132925 := by
  unfold Go
  decide +kernel

def c137392 : Tape 17 := gate (26+0+2) 13 (zero 1 []) (one 12 (zero 1 (one 1 (zero 11 []))))
theorem e137392 : Go M 4467 c132925 c137392 :=
  skip 26 0 13 4467 (zero 1 []) (one 12 (zero 1 (one 1 (zero 11 [])))) (by decide +kernel)

def c137470 : Tape 17 := TwigColor.trial code labels 25 0 (zero 1 []) (one 13 (zero 1 (one 1 (zero 11 []))))
theorem e137470 : Go M 78 c137392 c137470 := by
  unfold Go
  decide +kernel

def c144024 : Tape 17 := gate (25+0+2) 8 (zero 1 []) (one 13 (zero 1 (one 1 (zero 11 []))))
theorem e144024 : Go M 6554 c137470 c144024 :=
  skip 25 0 8 6554 (zero 1 []) (one 13 (zero 1 (one 1 (zero 11 [])))) (by decide +kernel)

def c144095 : Tape 17 := TwigColor.trial code labels 24 0 (zero 1 []) (one 14 (zero 1 (one 1 (zero 11 []))))
theorem e144095 : Go M 71 c144024 c144095 := by
  unfold Go
  decide +kernel

def c147723 : Tape 17 := gate (24+0+2) 12 (zero 1 []) (one 14 (zero 1 (one 1 (zero 11 []))))
theorem e147723 : Go M 3628 c144095 c147723 :=
  skip 24 0 12 3628 (zero 1 []) (one 14 (zero 1 (one 1 (zero 11 [])))) (by decide +kernel)

def c147796 : Tape 17 := TwigColor.trial code labels 23 0 (zero 1 []) (one 15 (zero 1 (one 1 (zero 11 []))))
theorem e147796 : Go M 73 c147723 c147796 := by
  unfold Go
  decide +kernel

def c155078 : Tape 17 := gate (23+0+2) 4 (zero 1 []) (one 15 (zero 1 (one 1 (zero 11 []))))
theorem e155078 : Go M 7282 c147796 c155078 :=
  skip 23 0 4 7282 (zero 1 []) (one 15 (zero 1 (one 1 (zero 11 [])))) (by decide +kernel)

def c155141 : Tape 17 := TwigColor.trial code labels 22 0 (zero 1 []) (one 16 (zero 1 (one 1 (zero 11 []))))
theorem e155141 : Go M 63 c155078 c155141 := by
  unfold Go
  decide +kernel

theorem g155141 : Go M 43882 c111259 c155141 :=
  ((((((((((((e111335.plus e116761).plus e116844).plus e132380).plus e132925).plus e137392).plus e137470).plus e144024).plus e144095).plus e147723).plus e147796).plus e155078).plus e155141).time (by decide +kernel)
theorem p155141 : run M (blank 0) 155141=some (view c155141) :=
  extendPath p111259 g155141 (by decide)

def c158042 : Tape 17 := gate (22+0+2) 11 (zero 1 []) (one 16 (zero 1 (one 1 (zero 11 []))))
theorem e158042 : Go M 2901 c155141 c158042 :=
  skip 22 0 11 2901 (zero 1 []) (one 16 (zero 1 (one 1 (zero 11 [])))) (by decide +kernel)

def c158110 : Tape 17 := TwigColor.trial code labels 21 0 (zero 1 []) (one 17 (zero 1 (one 1 (zero 11 []))))
theorem e158110 : Go M 68 c158042 c158110 := by
  unfold Go
  decide +kernel

def c166142 : Tape 17 := gate (21+0+2) 0 (zero 1 []) (one 17 (zero 1 (one 1 (zero 11 []))))
theorem e166142 : Go M 8032 c158110 c166142 :=
  skip 21 0 0 8032 (zero 1 []) (one 17 (zero 1 (one 1 (zero 11 [])))) (by decide +kernel)

def c166160 : Tape 17 := TwigColor.trial code labels 14 0 (one 24 (zero 2 [])) (one 1 (zero 11 []))
theorem e166160 : Go M 18 c166142 c166160 := by
  unfold Go
  decide +kernel

def c167113 : Tape 17 := gate (14+0+2) 7 (one 24 (zero 2 [])) (one 1 (zero 11 []))
theorem e167113 : Go M 953 c166160 c167113 :=
  skip 14 0 7 953 (one 24 (zero 2 [])) (one 1 (zero 11 [])) (by decide +kernel)

def c167195 : Tape 17 := TwigColor.trial code labels 20 0 (zero 1 []) (one 17 (zero 1 (one 2 (zero 11 []))))
theorem e167195 : Go M 82 c167113 c167195 := by
  unfold Go
  decide +kernel

def c169473 : Tape 17 := gate (20+0+2) 10 (zero 1 []) (one 17 (zero 1 (one 2 (zero 11 []))))
theorem e169473 : Go M 2278 c167195 c169473 :=
  skip 20 0 10 2278 (zero 1 []) (one 17 (zero 1 (one 2 (zero 11 [])))) (by decide +kernel)

def c169536 : Tape 17 := TwigColor.trial code labels 19 0 (zero 1 []) (one 18 (zero 1 (one 2 (zero 11 []))))
theorem e169536 : Go M 63 c169473 c169536 := by
  unfold Go
  decide +kernel

def c172800 : Tape 17 := gate (19+0+2) 6 (zero 1 []) (one 18 (zero 1 (one 2 (zero 11 []))))
theorem e172800 : Go M 3264 c169536 c172800 :=
  skip 19 0 6 3264 (zero 1 []) (one 18 (zero 1 (one 2 (zero 11 [])))) (by decide +kernel)

def c172857 : Tape 17 := TwigColor.trial code labels 18 0 (zero 1 []) (one 19 (zero 1 (one 2 (zero 11 []))))
theorem e172857 : Go M 57 c172800 c172857 := by
  unfold Go
  decide +kernel

def c174608 : Tape 17 := gate (18+0+2) 9 (zero 1 []) (one 19 (zero 1 (one 2 (zero 11 []))))
theorem e174608 : Go M 1751 c172857 c174608 :=
  skip 18 0 9 1751 (zero 1 []) (one 19 (zero 1 (one 2 (zero 11 [])))) (by decide +kernel)

def c174666 : Tape 17 := TwigColor.trial code labels 17 0 (zero 1 []) (one 20 (zero 1 (one 2 (zero 11 []))))
theorem e174666 : Go M 58 c174608 c174666 := by
  unfold Go
  decide +kernel

def c179354 : Tape 17 := gate (17+0+2) 0 (zero 1 []) (one 20 (zero 1 (one 2 (zero 11 []))))
theorem e179354 : Go M 4688 c174666 c179354 :=
  skip 17 0 0 4688 (zero 1 []) (one 20 (zero 1 (one 2 (zero 11 [])))) (by decide +kernel)

theorem g179354 : Go M 24213 c155141 c179354 :=
  ((((((((((((e158042.plus e158110).plus e166142).plus e166160).plus e167113).plus e167195).plus e169473).plus e169536).plus e172800).plus e172857).plus e174608).plus e174666).plus e179354).time (by decide +kernel)
theorem p179354 : run M (blank 0) 179354=some (view c179354) :=
  extendPath p155141 g179354 (by decide)

def c179375 : Tape 17 := TwigColor.trial code labels 17 0 (one 20 (zero 2 [])) (one 2 (zero 11 []))
theorem e179375 : Go M 21 c179354 c179375 := by
  unfold Go
  decide +kernel

def c184063 : Tape 17 := gate (17+0+2) 0 (one 20 (zero 2 [])) (one 2 (zero 11 []))
theorem e184063 : Go M 4688 c179375 c184063 :=
  skip 17 0 0 4688 (one 20 (zero 2 [])) (one 2 (zero 11 [])) (by decide +kernel)

def c184149 : Tape 17 := TwigColor.trial code labels 16 0 (zero 1 []) (one 20 (zero 1 (one 3 (zero 1 (one 3 (zero 1 (one 1 (zero 5 []))))))))
theorem e184149 : Go M 86 c184063 c184149 := by
  unfold Go
  decide +kernel

def c185461 : Tape 17 := gate (16+0+2) 8 (zero 1 []) (one 20 (zero 1 (one 3 (zero 1 (one 3 (zero 1 (one 1 (zero 5 []))))))))
theorem e185461 : Go M 1312 c184149 c185461 :=
  skip 16 0 8 1312 (zero 1 []) (one 20 (zero 1 (one 3 (zero 1 (one 3 (zero 1 (one 1 (zero 5 [])))))))) (by decide +kernel)

def c185514 : Tape 17 := TwigColor.trial code labels 15 0 (zero 1 []) (one 21 (zero 1 (one 3 (zero 1 (one 3 (zero 1 (one 1 (zero 5 []))))))))
theorem e185514 : Go M 53 c185461 c185514 := by
  unfold Go
  decide +kernel

def c188950 : Tape 17 := gate (15+0+2) 0 (zero 1 []) (one 21 (zero 1 (one 3 (zero 1 (one 3 (zero 1 (one 1 (zero 5 []))))))))
theorem e188950 : Go M 3436 c185514 c188950 :=
  skip 15 0 0 3436 (zero 1 []) (one 21 (zero 1 (one 3 (zero 1 (one 3 (zero 1 (one 1 (zero 5 [])))))))) (by decide +kernel)

def c188972 : Tape 17 := TwigColor.trial code labels 18 0 (one 18 (zero 2 [])) (one 3 (zero 1 (one 3 (zero 1 (one 1 (zero 5 []))))))
theorem e188972 : Go M 22 c188950 c188972 := by
  unfold Go
  decide +kernel

def c190723 : Tape 17 := gate (18+0+2) 9 (one 18 (zero 2 [])) (one 3 (zero 1 (one 3 (zero 1 (one 1 (zero 5 []))))))
theorem e190723 : Go M 1751 c188972 c190723 :=
  skip 18 0 9 1751 (one 18 (zero 2 [])) (one 3 (zero 1 (one 3 (zero 1 (one 1 (zero 5 [])))))) (by decide +kernel)

def c190799 : Tape 17 := TwigColor.trial code labels 14 0 (zero 1 []) (one 21 (zero 1 (one 4 (zero 1 (one 3 (zero 1 (one 1 (zero 5 []))))))))
theorem e190799 : Go M 76 c190723 c190799 := by
  unfold Go
  decide +kernel

def c191752 : Tape 17 := gate (14+0+2) 7 (zero 1 []) (one 21 (zero 1 (one 4 (zero 1 (one 3 (zero 1 (one 1 (zero 5 []))))))))
theorem e191752 : Go M 953 c190799 c191752 :=
  skip 14 0 7 953 (zero 1 []) (one 21 (zero 1 (one 4 (zero 1 (one 3 (zero 1 (one 1 (zero 5 [])))))))) (by decide +kernel)

def c191800 : Tape 17 := TwigColor.trial code labels 13 0 (zero 1 []) (one 22 (zero 1 (one 4 (zero 1 (one 3 (zero 1 (one 1 (zero 5 []))))))))
theorem e191800 : Go M 48 c191752 c191800 := by
  unfold Go
  decide +kernel

def c193112 : Tape 17 := gate (13+0+2) 4 (zero 1 []) (one 22 (zero 1 (one 4 (zero 1 (one 3 (zero 1 (one 1 (zero 5 []))))))))
theorem e193112 : Go M 1312 c191800 c193112 :=
  skip 13 0 4 1312 (zero 1 []) (one 22 (zero 1 (one 4 (zero 1 (one 3 (zero 1 (one 1 (zero 5 [])))))))) (by decide +kernel)

def c193155 : Tape 17 := TwigColor.trial code labels 12 0 (zero 1 []) (one 23 (zero 1 (one 4 (zero 1 (one 3 (zero 1 (one 1 (zero 5 []))))))))
theorem e193155 : Go M 43 c193112 c193155 := by
  unfold Go
  decide +kernel

theorem g193155 : Go M 13801 c179354 c193155 :=
  ((((((((((((e179375.plus e184063).plus e184149).plus e185461).plus e185514).plus e188950).plus e188972).plus e190723).plus e190799).plus e191752).plus e191800).plus e193112).plus e193155).time (by decide +kernel)
theorem p193155 : run M (blank 0) 193155=some (view c193155) :=
  extendPath p179354 g193155 (by decide)

def c193821 : Tape 17 := gate (12+0+2) 6 (zero 1 []) (one 23 (zero 1 (one 4 (zero 1 (one 3 (zero 1 (one 1 (zero 5 []))))))))
theorem e193821 : Go M 666 c193155 c193821 :=
  skip 12 0 6 666 (zero 1 []) (one 23 (zero 1 (one 4 (zero 1 (one 3 (zero 1 (one 1 (zero 5 [])))))))) (by decide +kernel)

def c193864 : Tape 17 := TwigColor.trial code labels 11 0 (zero 1 []) (one 24 (zero 1 (one 4 (zero 1 (one 3 (zero 1 (one 1 (zero 5 []))))))))
theorem e193864 : Go M 43 c193821 c193864 := by
  unfold Go
  decide +kernel

def c195500 : Tape 17 := gate (11+0+2) 0 (zero 1 []) (one 24 (zero 1 (one 4 (zero 1 (one 3 (zero 1 (one 1 (zero 5 []))))))))
theorem e195500 : Go M 1636 c193864 c195500 :=
  skip 11 0 0 1636 (zero 1 []) (one 24 (zero 1 (one 4 (zero 1 (one 3 (zero 1 (one 1 (zero 5 [])))))))) (by decide +kernel)

def c195525 : Tape 17 := TwigColor.trial code labels 21 0 (one 14 (zero 2 [])) (one 4 (zero 1 (one 3 (zero 1 (one 1 (zero 5 []))))))
theorem e195525 : Go M 25 c195500 c195525 := by
  unfold Go
  decide +kernel

def c203557 : Tape 17 := gate (21+0+2) 0 (one 14 (zero 2 [])) (one 4 (zero 1 (one 3 (zero 1 (one 1 (zero 5 []))))))
theorem e203557 : Go M 8032 c195525 c203557 :=
  skip 21 0 0 8032 (one 14 (zero 2 [])) (one 4 (zero 1 (one 3 (zero 1 (one 1 (zero 5 [])))))) (by decide +kernel)

def c204202 : Tape 17 := TwigColor.trial code labels 9 0 (zero 1 []) (one 25 (zero 1 (one 4 (zero 1 (one 7 (zero 1 (one 1 (zero 2 []))))))))
theorem e204202 : Go M 645 c203557 c204202 := by
  unfold Go
  decide +kernel

def c205236 : Tape 17 := gate (9+0+2) 0 (zero 1 []) (one 25 (zero 1 (one 4 (zero 1 (one 7 (zero 1 (one 1 (zero 2 []))))))))
theorem e205236 : Go M 1034 c204202 c205236 :=
  skip 9 0 0 1034 (zero 1 []) (one 25 (zero 1 (one 4 (zero 1 (one 7 (zero 1 (one 1 (zero 2 [])))))))) (by decide +kernel)

def c205262 : Tape 17 := TwigColor.trial code labels 22 0 (one 12 (zero 2 [])) (one 4 (zero 1 (one 7 (zero 1 (one 1 (zero 2 []))))))
theorem e205262 : Go M 26 c205236 c205262 := by
  unfold Go
  decide +kernel

def c208163 : Tape 17 := gate (22+0+2) 11 (one 12 (zero 2 [])) (one 4 (zero 1 (one 7 (zero 1 (one 1 (zero 2 []))))))
theorem e208163 : Go M 2901 c205262 c208163 :=
  skip 22 0 11 2901 (one 12 (zero 2 [])) (one 4 (zero 1 (one 7 (zero 1 (one 1 (zero 2 [])))))) (by decide +kernel)

def c209441 : Tape 17 := TwigColor.trial code labels 25 0 (one 8 (zero 2 [])) (one 5 (zero 1 (one 7 (zero 1 (one 1 (zero 2 []))))))
theorem e209441 : Go M 1278 c208163 c209441 := by
  unfold Go
  decide +kernel

def c215995 : Tape 17 := gate (25+0+2) 8 (one 8 (zero 2 [])) (one 5 (zero 1 (one 7 (zero 1 (one 1 (zero 2 []))))))
theorem e215995 : Go M 6554 c209441 c215995 :=
  skip 25 0 8 6554 (one 8 (zero 2 [])) (one 5 (zero 1 (one 7 (zero 1 (one 1 (zero 2 [])))))) (by decide +kernel)

def c216312 : Tape 17 := TwigColor.trial code labels 26 0 (one 6 (zero 2 [])) (one 6 (zero 1 (one 7 (zero 1 (one 1 (zero 2 []))))))
theorem e216312 : Go M 317 c215995 c216312 := by
  unfold Go
  decide +kernel

def c220779 : Tape 17 := gate (26+0+2) 13 (one 6 (zero 2 [])) (one 6 (zero 1 (one 7 (zero 1 (one 1 (zero 2 []))))))
theorem e220779 : Go M 4467 c216312 c220779 :=
  skip 26 0 13 4467 (one 6 (zero 2 [])) (one 6 (zero 1 (one 7 (zero 1 (one 1 (zero 2 [])))))) (by decide +kernel)

theorem g220779 : Go M 27624 c193155 c220779 :=
  ((((((((((((e193821.plus e193864).plus e195500).plus e195525).plus e203557).plus e204202).plus e205236).plus e205262).plus e208163).plus e209441).plus e215995).plus e216312).plus e220779).time (by decide +kernel)
theorem p220779 : run M (blank 0) 220779=some (view c220779) :=
  extendPath p193155 g220779 (by decide)

def c220953 : Tape 17 := TwigColor.trial code labels 27 0 (one 4 (zero 2 [])) (one 7 (zero 1 (one 7 (zero 1 (one 1 (zero 2 []))))))
theorem e220953 : Go M 174 c220779 c220953 := by
  unfold Go
  decide +kernel

def c236489 : Tape 17 := gate (27+0+2) 0 (one 4 (zero 2 [])) (one 7 (zero 1 (one 7 (zero 1 (one 1 (zero 2 []))))))
theorem e236489 : Go M 15536 c220953 c236489 :=
  skip 27 0 0 15536 (one 4 (zero 2 [])) (one 7 (zero 1 (one 7 (zero 1 (one 1 (zero 2 [])))))) (by decide +kernel)

def c236674 : Tape 17 := TwigColor.trial code labels 27 0 (one 3 (zero 2 [])) (one 7 (zero 1 (one 8 (zero 1 (one 1 (zero 2 []))))))
theorem e236674 : Go M 185 c236489 c236674 := by
  unfold Go
  decide +kernel

def c252210 : Tape 17 := gate (27+0+2) 0 (one 3 (zero 2 [])) (one 7 (zero 1 (one 8 (zero 1 (one 1 (zero 2 []))))))
theorem e252210 : Go M 15536 c236674 c252210 :=
  skip 27 0 0 15536 (one 3 (zero 2 [])) (one 7 (zero 1 (one 8 (zero 1 (one 1 (zero 2 [])))))) (by decide +kernel)

def c252715 : Tape 17 := TwigColor.trial code labels 15 33 (zero 1 []) (one 1 (zero 2 []))
theorem e252715 : Go M 505 c252210 c252715 := by
  unfold Go
  decide +kernel

def c267442 : Tape 17 := gate (15+33+2) 9 (zero 1 []) (one 1 (zero 2 []))
theorem e267442 : Go M 14727 c252715 c267442 :=
  skip 15 33 9 14727 (zero 1 []) (one 1 (zero 2 [])) (by decide +kernel)

def c267560 : Tape 17 := TwigColor.trial code labels 47 0 (zero 1 []) (one 2 (zero 2 []))
theorem e267560 : Go M 118 c267442 c267560 := by
  unfold Go
  decide +kernel

def c322960 : Tape 17 := gate (47+0+2) 6 (zero 1 []) (one 2 (zero 2 []))
theorem e322960 : Go M 55400 c267560 c322960 :=
  skip 47 0 6 55400 (zero 1 []) (one 2 (zero 2 [])) (by decide +kernel)

def c322973 : Tape 17 := pair 48 2 [] []
theorem e322973 : Go M 13 c322960 c322973 := by
  unfold Go
  decide +kernel

theorem g322973 : Go M 102194 c220779 c322973 :=
  ((((((((e220953.plus e236489).plus e236674).plus e252210).plus e252715).plus e267442).plus e267560).plus e322960).plus e322973).time (by decide +kernel)
theorem p322973 : run M (blank 0) 322973=some (view c322973) :=
  extendPath p220779 g322973 (by decide)

def c323073 : Tape 17 := TwigColor.trial code labels 46 0 (zero 1 []) (one 3 (zero 2 []))
theorem e323073 : Go M 100 c322973 c323073 := by
  unfold Go
  decide +kernel

def c343850 : Tape 17 := gate (46+0+2) 23 (zero 1 []) (one 3 (zero 2 []))
theorem e343850 : Go M 20777 c323073 c343850 :=
  skip 46 0 23 20777 (zero 1 []) (one 3 (zero 2 [])) (by decide +kernel)

def c343880 : Tape 17 := pair 47 3 [] []
theorem e343880 : Go M 30 c343850 c343880 := by
  unfold Go
  decide +kernel

theorem g343880 : Go M 20907 c322973 c343880 :=
  ((e323073.plus e343850).plus e343880).time (by decide +kernel)
theorem p343880 : run M (blank 0) 343880=some (view c343880) :=
  extendPath p322973 g343880 (by decide)

def c343978 : Tape 17 := TwigColor.trial code labels 45 0 (zero 1 []) (one 4 (zero 2 []))
theorem e343978 : Go M 98 c343880 c343978 := by
  unfold Go
  decide +kernel

def c406574 : Tape 17 := gate (45+0+2) 0 (zero 1 []) (one 4 (zero 2 []))
theorem e406574 : Go M 62596 c343978 c406574 :=
  skip 45 0 0 62596 (zero 1 []) (one 4 (zero 2 [])) (by decide +kernel)

def c406611 : Tape 17 := tag 47 3 [] []
theorem e406611 : Go M 37 c406574 c406611 := by
  unfold Go
  decide +kernel

theorem g406611 : Go M 62731 c343880 c406611 :=
  ((e343978.plus e406574).plus e406611).time (by decide +kernel)
theorem p406611 : run M (blank 0) 406611=some (view c406611) :=
  extendPath p343880 g406611 (by decide)

end TM17.Braid.Further
#print axioms TM17.Braid.Further.p406611
