import Sets66
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Sets66
open Masks61 RMask64

def sparse04p0 : Batch :=
  [(some 50,none,[
    (⟨some 50,none,some 5,some 22,none⟩,.early 7 2 23 10 2 0),
    (⟨some 50,none,some 58,some 45,none⟩,.early 5 6 38 7 6 0),
    (⟨some 50,none,some 24,some 45,none⟩,.early 5 2 47 7 3 0),
    (⟨some 50,none,some 17,some 43,none⟩,.early 5 2 67 5 3 0),
    (⟨some 50,none,some 59,some 45,none⟩,.early 2 2 90 3 2 0),
    (⟨some 50,none,some 10,some 45,none⟩,.early 5 6 42 7 6 0),
    (⟨some 50,none,some 12,some 45,none⟩,.early 5 6 46 7 6 0),
    (⟨some 50,none,some 65,some 22,none⟩,.early 7 4 32 11 4 0),
    (⟨some 50,none,some 65,some 37,none⟩,.stop 7 2 32 10),
    (⟨some 50,none,some 29,some 8,none⟩,.early 2 25 74 2 27 0),
    (⟨some 50,none,some 65,some 8,none⟩,.early 7 4 74 8 5 0),
    (⟨some 50,none,some 19,some 8,none⟩,.early 2 13 59 1 15 0),
    (⟨some 50,none,some 65,some 7,none⟩,.early 7 2 71 7 3 0),
    (⟨some 50,none,some 37,some 8,none⟩,.early 2 25 72 2 27 0),
    (⟨some 50,none,some 20,some 8,none⟩,.early 2 25 74 3 26 0),
    (⟨some 50,none,some 22,some 7,none⟩,.stop 2 13 99 1),
    (⟨some 50,none,some 18,some 8,none⟩,.early 7 4 72 8 5 0),
    (⟨some 50,none,some 10,some 7,none⟩,.early 2 4 122 5 2 0),
    (⟨some 50,none,some 51,some 45,none⟩,.early 2 2 9 2 2 7),
    (⟨some 50,none,some 65,some 58,none⟩,.early 7 4 52 8 5 0),
    (⟨some 50,none,some 49,some 8,none⟩,.early 7 4 92 8 5 0)]),
   (some 50,some 5,[
    (⟨some 50,some 5,none,some 51,none⟩,.drift 2 2 5 false 7 0),
    (⟨some 50,some 5,none,some 41,none⟩,.drift 2 2 5 false 13 0),
    (⟨some 50,some 5,none,some 22,none⟩,.early 3 2 15 6 2 0),
    (⟨some 50,some 5,none,some 29,none⟩,.drift 2 2 5 false 14 0),
    (⟨some 50,some 5,none,some 30,none⟩,.drift 2 2 5 false 14 0),
    (⟨some 50,some 5,none,some 58,none⟩,.early 3 2 25 3 3 0),
    (⟨some 50,some 5,none,some 37,none⟩,.stop 3 2 15 5),
    (⟨some 50,some 5,none,some 7,none⟩,.early 2 4 5 2 3 30)]),
   (some 50,some 17,[
    (⟨some 50,some 17,none,some 29,none⟩,.early 2 2 29 2 7 0),
    (⟨some 50,some 17,none,some 37,none⟩,.stop 3 2 22 6),
    (⟨some 50,some 17,none,some 22,none⟩,.early 2 2 45 6 5 0),
    (⟨some 50,some 17,none,some 8,none⟩,.drift 3 2 0 false 37 4),
    (⟨some 50,some 17,none,some 58,none⟩,.drift 3 2 0 false 32 4),
    (⟨some 50,some 17,none,some 51,none⟩,.early 3 2 57 3 3 0),
    (⟨some 50,some 17,none,some 7,none⟩,.stop 2 3 28 1)]),
   (some 50,some 18,[
    (⟨some 50,some 18,none,some 29,none⟩,.stop 2 2 12 1),
    (⟨some 50,some 18,none,some 51,none⟩,.early 5 6 28 7 6 0),
    (⟨some 50,some 18,none,some 41,none⟩,.stop 3 2 22 6),
    (⟨some 50,some 18,none,some 37,none⟩,.stop 3 2 22 6),
    (⟨some 50,some 18,none,some 7,none⟩,.early 4 3 11 3 3 30),
    (⟨some 50,some 18,none,some 22,none⟩,.early 5 2 49 8 2 0),
    (⟨some 50,some 18,none,some 58,none⟩,.drift 5 2 16 false 60 0),
    (⟨some 50,some 18,none,some 8,none⟩,.drift 5 2 14 false 74 0),
    (⟨some 50,some 18,none,some 46,none⟩,.early 3 2 19 5 2 13),
    (⟨some 50,some 18,none,some 52,none⟩,.early 3 2 19 5 2 13)]),
   (some 50,some 24,[
    (⟨some 50,some 24,none,some 41,none⟩,.early 2 2 13 3 3 7)]),
   (some 50,some 25,[
    (⟨some 50,some 25,none,some 41,none⟩,.drift 2 2 7 false 3 0),
    (⟨some 50,some 25,none,some 42,none⟩,.drift 2 2 7 false 3 0),
    (⟨some 50,some 25,none,some 29,none⟩,.drift 2 2 7 false 4 0),
    (⟨some 50,some 25,none,some 51,none⟩,.drift 2 2 7 false 4 1),
    (⟨some 50,some 25,none,some 30,none⟩,.drift 2 2 7 false 4 0),
    (⟨some 50,some 25,none,some 48,none⟩,.drift 2 2 7 false 5 1),
    (⟨some 50,some 25,none,some 37,none⟩,.stop 3 2 20 6),
    (⟨some 50,some 25,none,some 8,none⟩,.early 2 5 44 3 5 3),
    (⟨some 50,some 25,none,some 22,none⟩,.drift 3 2 0 false 20 4),
    (⟨some 50,some 25,none,some 7,none⟩,.drift 3 2 14 false 6 0),
    (⟨some 50,some 25,none,some 58,none⟩,.stop 3 2 25 5)]),
   (some 50,some 27,[
    (⟨some 50,some 27,none,some 41,none⟩,.drift 2 2 7 false 3 0),
    (⟨some 50,some 27,none,some 29,none⟩,.drift 2 2 7 false 4 0),
    (⟨some 50,some 27,none,some 37,none⟩,.drift 3 2 0 false 13 4),
    (⟨some 50,some 27,none,some 7,none⟩,.early 1 5 0 3 3 34),
    (⟨some 50,some 27,none,some 22,none⟩,.early 3 6 7 2 4 32),
    (⟨some 50,some 27,none,some 58,none⟩,.early 3 3 27 2 3 8),
    (⟨some 50,some 27,none,some 8,none⟩,.early 2 2 104 3 3 19),
    (⟨some 50,some 27,none,some 46,none⟩,.early 3 2 11 2 2 8),
    (⟨some 50,some 27,none,some 52,none⟩,.early 3 2 11 2 2 8)]),
   (some 50,some 28,[
    (⟨some 50,some 28,none,some 41,none⟩,.early 2 2 10 3 3 10),
    (⟨some 50,some 28,none,some 29,none⟩,.early 2 4 30 1 9 0),
    (⟨some 50,some 28,none,some 37,none⟩,.early 3 3 43 2 3 10),
    (⟨some 50,some 28,none,some 58,none⟩,.early 3 4 36 2 5 8),
    (⟨some 50,some 28,none,some 8,none⟩,.early 2 4 27 3 3 63),
    (⟨some 50,some 28,none,some 52,none⟩,.early 2 5 4 3 3 31),
    (⟨some 50,some 28,none,some 46,none⟩,.early 2 5 6 3 3 31),
    (⟨some 50,some 28,some 5,none,none⟩,.early 3 6 10 3 5 37),
    (⟨some 50,some 28,some 30,none,none⟩,.early 3 6 7 3 5 56)]),
   (some 50,some 30,[
    (⟨some 50,some 30,none,some 29,none⟩,.drift 2 2 8 false 2 0)]),
   (some 50,some 32,[
    (⟨some 50,some 32,none,some 42,none⟩,.early 2 3 8 2 2 27),
    (⟨some 50,some 32,none,some 48,none⟩,.early 2 3 8 2 2 27),
    (⟨some 50,some 32,none,some 51,none⟩,.early 2 4 8 2 3 27)]),
   (some 50,some 45,[
    (⟨some 50,some 45,none,some 8,none⟩,.drift 2 5 43 false 17 0)]),
   (some 50,some 49,[
    (⟨some 50,some 49,none,some 58,none⟩,.drift 3 2 4 false 70 0),
    (⟨some 50,some 49,none,some 8,none⟩,.drift 3 2 4 false 94 0)]),
   (some 50,some 52,[
    (⟨some 50,some 52,none,some 51,none⟩,.early 3 4 12 2 5 4),
    (⟨some 50,some 52,none,some 48,none⟩,.early 2 2 11 3 3 11),
    (⟨some 50,some 52,none,some 42,none⟩,.early 2 2 9 3 3 9),
    (⟨some 50,some 52,none,some 30,none⟩,.early 2 2 30 3 3 24)])]

theorem sparse04p0Ok : safe .one sparse04p0=true := by decide +kernel

def sparse04p1 : Batch :=
  [(some 50,some 65,[
    (⟨some 50,some 65,none,some 29,none⟩,.stop 2 2 13 2),
    (⟨some 50,some 65,none,some 51,none⟩,.stop 3 2 26 6),
    (⟨some 50,some 65,none,some 37,none⟩,.stop 3 2 24 6),
    (⟨some 50,some 65,none,some 7,none⟩,.early 4 3 11 3 3 32),
    (⟨some 50,some 65,none,some 22,none⟩,.early 5 2 51 8 2 0),
    (⟨some 50,some 65,none,some 8,none⟩,.drift 5 2 14 false 76 1),
    (⟨some 50,some 65,none,some 58,none⟩,.drift 5 2 16 false 62 1),
    (⟨some 50,some 65,none,some 46,none⟩,.early 3 2 21 5 2 13),
    (⟨some 50,some 65,none,some 52,none⟩,.early 3 2 21 5 2 13)]),
   (some 51,none,[
    (⟨some 51,none,some 25,some 45,none⟩,.drift 5 2 13 false 3 0),
    (⟨some 51,none,some 25,some 46,none⟩,.drift 5 2 13 false 3 0),
    (⟨some 51,none,some 25,some 52,none⟩,.drift 5 2 13 false 5 0),
    (⟨some 51,none,some 49,some 25,none⟩,.early 7 2 19 7 2 17),
    (⟨some 51,none,some 50,some 25,none⟩,.early 7 2 19 7 2 17),
    (⟨some 51,none,some 44,some 25,none⟩,.early 7 2 21 7 2 19),
    (⟨some 51,none,some 17,some 32,none⟩,.early 7 4 52 9 4 0),
    (⟨some 51,none,some 32,some 25,none⟩,.early 7 2 29 7 2 27),
    (⟨some 51,none,some 30,some 25,none⟩,.early 7 2 31 7 2 29)]),
   (some 51,some 17,[
    (⟨some 51,some 17,none,some 19,none⟩,.stop 2 2 20 (-5)),
    (⟨some 51,some 17,none,some 5,none⟩,.drift 2 2 2 false 19 2),
    (⟨some 51,some 17,none,some 65,none⟩,.drift 2 2 0 false 22 4),
    (⟨some 51,some 17,none,some 51,none⟩,.stop 5 2 33 (-6)),
    (⟨some 51,some 17,none,some 8,none⟩,.stop 3 2 26 (-3)),
    (⟨some 51,some 17,none,some 37,none⟩,.early 2 2 33 2 3 0),
    (⟨some 51,some 17,none,some 29,none⟩,.stop 2 2 41 2),
    (⟨some 51,some 17,none,some 20,none⟩,.early 4 3 6 2 4 17),
    (⟨some 51,some 17,none,some 7,none⟩,.stop 2 3 41 (-6)),
    (⟨some 51,some 17,none,some 58,none⟩,.stop 3 2 41 (-10)),
    (⟨some 51,some 17,none,some 43,none⟩,.stop 3 2 37 (-8)),
    (⟨some 51,some 17,none,some 22,none⟩,.drift 5 2 3 false 68 3),
    (⟨some 51,some 17,none,some 18,none⟩,.stop 3 2 18 (-5)),
    (⟨some 51,some 17,none,some 4,none⟩,.stop 3 2 16 (-5))]),
   (some 51,some 24,[
    (⟨some 51,some 24,none,some 43,none⟩,.stop 2 2 34 (-10)),
    (⟨some 51,some 24,none,some 5,none⟩,.stop 5 2 28 (-6)),
    (⟨some 51,some 24,none,some 41,none⟩,.early 2 3 15 2 2 15),
    (⟨some 51,some 24,none,some 33,none⟩,.stop 5 2 40 (-6)),
    (⟨some 51,some 24,some 18,none,none⟩,.early 4 11 0 2 13 60)]),
   (some 51,some 25,[
    (⟨some 51,some 25,none,some 29,none⟩,.drift 2 2 13 false 4 0),
    (⟨some 51,some 25,none,some 41,none⟩,.drift 5 2 13 false 3 0),
    (⟨some 51,some 25,none,some 30,none⟩,.drift 2 2 13 false 4 0),
    (⟨some 51,some 25,none,some 42,none⟩,.drift 5 2 13 false 3 0),
    (⟨some 51,some 25,none,some 48,none⟩,.drift 5 2 13 false 5 0),
    (⟨some 51,some 25,none,some 4,none⟩,.stop 2 2 17 2),
    (⟨some 51,some 25,none,some 18,none⟩,.stop 2 2 19 2),
    (⟨some 51,some 25,none,some 37,none⟩,.stop 2 2 20 3),
    (⟨some 51,some 25,none,some 65,none⟩,.stop 2 2 20 3),
    (⟨some 51,some 25,none,some 58,none⟩,.stop 2 2 22 1),
    (⟨some 51,some 25,none,some 33,none⟩,.stop 2 2 21 4),
    (⟨some 51,some 25,none,some 19,none⟩,.early 2 2 23 1 2 0),
    (⟨some 51,some 25,none,some 20,none⟩,.stop 2 2 26 3),
    (⟨some 51,some 25,none,some 25,none⟩,.early 2 2 17 2 2 15),
    (⟨some 51,some 25,none,some 7,none⟩,.early 2 2 31 1 2 0),
    (⟨some 51,some 25,none,some 5,none⟩,.early 2 2 19 2 2 11),
    (⟨some 51,some 25,none,some 51,none⟩,.early 3 2 17 2 2 16),
    (⟨some 51,some 25,none,some 22,none⟩,.early 2 2 37 4 3 0),
    (⟨some 51,some 25,none,some 43,none⟩,.early 3 2 17 2 2 14),
    (⟨some 51,some 25,none,some 8,none⟩,.drift 3 2 53 true 8 2),
    (⟨some 51,some 25,none,some 52,none⟩,.early 2 5 23 3 3 28)]),
   (some 51,some 43,[
    (⟨some 51,some 43,some 5,none,none⟩,.early 2 2 8 2 2 2),
    (⟨some 51,some 43,some 65,none,none⟩,.early 2 2 15 2 3 0),
    (⟨some 51,some 43,some 22,none,none⟩,.early 2 4 47 2 3 6)]),
   (some 51,some 45,[
    (⟨some 51,some 45,some 59,none,none⟩,.early 2 2 10 2 2 0),
    (⟨some 51,some 45,some 26,none,none⟩,.drift 2 2 9 false 4 0),
    (⟨some 51,some 45,some 24,none,none⟩,.early 2 2 14 2 2 0),
    (⟨some 51,some 45,some 22,none,none⟩,.early 2 2 13 5 2 0),
    (⟨some 51,some 45,some 10,none,none⟩,.early 2 2 23 2 3 0),
    (⟨some 51,some 45,some 12,none,none⟩,.early 2 2 25 2 3 0),
    (⟨some 51,some 45,some 64,none,none⟩,.early 2 2 25 2 3 0),
    (⟨some 51,some 45,some 8,none,none⟩,.early 2 2 31 2 3 0),
    (⟨some 51,some 45,some 58,none,none⟩,.early 2 2 21 2 3 0),
    (⟨some 51,some 45,none,some 7,none⟩,.drift 5 3 30 true 8 2)]),
   (some 51,some 46,[
    (⟨some 51,some 46,some 26,none,none⟩,.drift 2 2 9 false 4 0)]),
   (some 51,some 47,[
    (⟨some 51,some 47,some 5,none,none⟩,.early 3 4 10 2 5 6),
    (⟨some 51,some 47,none,some 5,none⟩,.early 2 2 8 2 2 2),
    (⟨some 51,some 47,none,some 18,none⟩,.early 2 2 13 2 3 0),
    (⟨some 51,some 47,none,some 65,none⟩,.early 2 2 15 2 3 0),
    (⟨some 51,some 47,none,some 20,none⟩,.early 2 3 15 4 2 0),
    (⟨some 51,some 47,none,some 19,none⟩,.early 2 2 26 2 2 0),
    (⟨some 51,some 47,none,some 37,none⟩,.early 2 2 13 3 2 0),
    (⟨some 51,some 47,none,some 29,none⟩,.early 2 2 15 3 2 0),
    (⟨some 51,some 47,none,some 7,none⟩,.early 1 3 0 2 2 30),
    (⟨some 51,some 47,none,some 4,none⟩,.stop 2 4 21 (-11)),
    (⟨some 51,some 47,some 42,none,none⟩,.early 3 4 7 2 5 5),
    (⟨some 51,some 47,none,some 30,none⟩,.early 2 4 43 2 5 4),
    (⟨some 51,some 47,some 48,none,none⟩,.early 3 4 8 2 5 4),
    (⟨some 51,some 47,none,some 32,none⟩,.early 2 4 41 2 5 4)]),
   (some 51,some 49,[
    (⟨some 51,some 49,none,some 25,none⟩,.early 2 2 11 2 2 9),
    (⟨some 51,some 49,none,some 58,none⟩,.early 2 2 21 2 3 0),
    (⟨some 51,some 49,none,some 8,none⟩,.early 2 2 31 2 3 0)]),
   (some 51,some 50,[
    (⟨some 51,some 50,none,some 25,none⟩,.early 2 2 11 2 2 9)]),
   (some 51,some 52,[
    (⟨some 51,some 52,some 26,none,none⟩,.drift 2 2 9 false 6 0),
    (⟨some 51,some 52,none,some 5,none⟩,.drift 3 2 15 false 5 0),
    (⟨some 51,some 52,none,some 48,none⟩,.early 3 4 8 2 5 6),
    (⟨some 51,some 52,none,some 51,none⟩,.early 2 5 9 3 3 18),
    (⟨some 51,some 52,none,some 42,none⟩,.early 3 4 7 2 5 7)]),
   (some 52,none,[
    (⟨some 52,none,some 5,some 43,none⟩,.drift 2 2 8 false 7 0),
    (⟨some 52,none,some 5,some 5,none⟩,.drift 2 2 10 false 5 2),
    (⟨some 52,none,some 47,some 5,none⟩,.drift 2 2 10 false 5 0),
    (⟨some 52,none,some 25,some 45,none⟩,.drift 2 2 9 false 5 0),
    (⟨some 52,none,some 25,some 46,none⟩,.drift 2 2 9 false 5 0),
    (⟨some 52,none,some 25,some 52,none⟩,.drift 2 2 7 false 9 0),
    (⟨some 52,none,some 47,some 20,none⟩,.early 2 4 16 1 7 0),
    (⟨some 52,none,some 5,some 20,none⟩,.early 2 2 19 1 6 0),
    (⟨some 52,none,some 22,some 5,none⟩,.early 5 2 21 8 2 0),
    (⟨some 52,none,some 25,some 17,none⟩,.stop 2 2 16 1),
    (⟨some 52,none,some 25,some 29,none⟩,.early 2 2 17 1 6 0),
    (⟨some 52,none,some 25,some 37,none⟩,.early 2 2 15 1 6 0),
    (⟨some 52,none,some 25,some 20,none⟩,.early 2 2 17 2 5 0),
    (⟨some 52,none,some 25,some 5,none⟩,.drift 2 2 15 false 5 0),
    (⟨some 52,none,some 5,some 37,none⟩,.stop 7 2 30 10),
    (⟨some 52,none,some 25,some 48,none⟩,.drift 2 2 6 false 6 0),
    (⟨some 52,none,some 25,some 33,none⟩,.drift 2 2 8 false 6 0),
    (⟨some 52,none,some 25,some 42,none⟩,.drift 2 2 8 false 4 0),
    (⟨some 52,none,some 7,some 20,none⟩,.early 2 5 35 2 6 0),
    (⟨some 52,none,some 25,some 18,none⟩,.stop 5 2 31 9),
    (⟨some 52,none,some 8,some 5,none⟩,.drift 5 2 44 false 5 0),
    (⟨some 52,none,some 22,some 20,none⟩,.early 2 4 42 4 6 0),
    (⟨some 52,none,some 25,some 41,none⟩,.drift 2 2 8 false 4 0),
    (⟨some 52,none,some 49,some 18,none⟩,.stop 5 2 28 8),
    (⟨some 52,none,some 5,some 18,none⟩,.early 7 4 28 9 4 0),
    (⟨some 52,none,some 47,some 65,none⟩,.stop 5 2 32 8)])]

theorem sparse04p1Ok : safe .one sparse04p1=true := by decide +kernel

def sparse04p2 : Batch :=
  [(some 52,none,[
    (⟨some 52,none,some 47,some 18,none⟩,.early 5 6 28 7 6 0),
    (⟨some 52,none,some 49,some 22,none⟩,.drift 2 2 0 false 14 4),
    (⟨some 52,none,some 5,some 17,none⟩,.early 7 2 49 7 3 0),
    (⟨some 52,none,some 25,some 65,none⟩,.stop 5 2 35 9),
    (⟨some 52,none,some 5,some 22,none⟩,.early 7 4 30 11 4 0),
    (⟨some 52,none,some 22,some 19,none⟩,.early 5 2 41 8 2 0),
    (⟨some 52,none,some 5,some 33,none⟩,.stop 2 2 19 1),
    (⟨some 52,none,some 25,some 19,none⟩,.stop 5 2 53 7),
    (⟨some 52,none,some 8,some 19,none⟩,.early 2 5 45 1 7 0),
    (⟨some 52,none,some 22,some 17,none⟩,.drift 7 2 3 false 59 5),
    (⟨some 52,none,some 47,some 33,none⟩,.stop 2 2 16 1),
    (⟨some 52,none,some 22,some 18,none⟩,.early 5 6 28 9 6 0),
    (⟨some 52,none,some 22,some 65,none⟩,.early 5 6 30 9 6 0),
    (⟨some 52,none,some 49,some 58,none⟩,.early 7 4 44 9 4 0),
    (⟨some 52,none,some 7,some 33,none⟩,.stop 2 5 44 1),
    (⟨some 52,none,some 60,some 19,none⟩,.early 2 13 65 3 13 0),
    (⟨some 52,none,some 7,some 17,none⟩,.stop 2 5 34 1),
    (⟨some 52,none,some 17,some 18,none⟩,.early 5 2 43 5 3 0),
    (⟨some 52,none,some 17,some 65,none⟩,.early 5 2 45 5 3 0),
    (⟨some 52,none,some 37,some 18,none⟩,.stop 5 2 28 8),
    (⟨some 52,none,some 37,some 65,none⟩,.stop 5 2 30 8),
    (⟨some 52,none,some 25,some 32,none⟩,.early 2 4 57 2 5 14),
    (⟨some 52,none,some 25,some 30,none⟩,.early 2 4 59 2 5 14),
    (⟨some 52,none,some 17,some 19,none⟩,.early 4 8 0 5 7 54),
    (⟨some 52,none,some 8,some 45,none⟩,.early 5 6 82 6 7 0),
    (⟨some 52,none,some 37,some 19,none⟩,.stop 5 2 41 7),
    (⟨some 52,none,some 5,some 7,none⟩,.early 7 2 69 7 3 0),
    (⟨some 52,none,some 7,some 18,none⟩,.early 5 2 59 5 3 0),
    (⟨some 52,none,some 7,some 65,none⟩,.early 5 2 61 5 3 0),
    (⟨some 52,none,some 59,some 45,none⟩,.early 5 2 24 5 2 0),
    (⟨some 52,none,some 17,some 41,none⟩,.early 7 2 73 7 3 0),
    (⟨some 52,none,some 24,some 45,none⟩,.early 5 2 32 5 2 0),
    (⟨some 52,none,some 44,some 32,none⟩,.early 2 4 33 2 5 10),
    (⟨some 52,none,some 50,some 32,none⟩,.early 2 4 33 2 5 10),
    (⟨some 52,none,some 17,some 42,none⟩,.early 7 2 51 7 3 0),
    (⟨some 52,none,some 17,some 48,none⟩,.early 7 2 53 7 3 0),
    (⟨some 52,none,some 17,some 33,none⟩,.early 7 2 75 7 3 0),
    (⟨some 52,none,some 47,some 19,none⟩,.stop 5 2 44 6),
    (⟨some 52,none,some 5,some 19,none⟩,.stop 7 2 31 9),
    (⟨some 52,none,some 8,some 17,none⟩,.drift 2 5 27 false 11 0),
    (⟨some 52,none,some 22,some 29,none⟩,.early 2 4 42 3 7 0),
    (⟨some 52,none,some 5,some 65,none⟩,.stop 7 2 30 10),
    (⟨some 52,none,some 50,some 17,none⟩,.early 2 4 115 6 2 0),
    (⟨some 52,none,some 58,some 45,none⟩,.early 5 6 54 6 7 0),
    (⟨some 52,none,some 22,some 37,none⟩,.early 2 4 40 3 7 0),
    (⟨some 52,none,some 44,some 17,none⟩,.early 2 4 119 6 2 0),
    (⟨some 52,none,some 7,some 5,none⟩,.drift 2 5 33 false 5 0),
    (⟨some 52,none,some 58,some 19,none⟩,.early 5 2 55 5 3 0),
    (⟨some 52,none,some 8,some 18,none⟩,.early 5 6 62 6 7 0),
    (⟨some 52,none,some 8,some 65,none⟩,.early 5 6 64 6 7 0),
    (⟨some 52,none,some 5,some 58,none⟩,.early 7 4 50 8 5 0),
    (⟨some 52,none,some 5,some 8,none⟩,.early 7 4 72 8 5 0),
    (⟨some 52,none,some 60,some 29,none⟩,.early 2 25 76 4 25 0),
    (⟨some 52,none,some 58,some 18,none⟩,.early 5 6 44 6 7 0),
    (⟨some 52,none,some 7,some 29,none⟩,.early 2 5 35 1 7 0),
    (⟨some 52,none,some 58,some 65,none⟩,.early 5 6 46 6 7 0),
    (⟨some 52,none,some 5,some 32,none⟩,.early 2 4 35 2 5 12),
    (⟨some 52,none,some 60,some 37,none⟩,.early 2 25 74 4 25 0),
    (⟨some 52,none,some 60,some 20,none⟩,.early 2 25 76 5 24 0),
    (⟨some 52,none,some 17,some 5,none⟩,.drift 7 2 30 false 5 0),
    (⟨some 52,none,some 60,some 18,none⟩,.early 5 6 62 6 7 0),
    (⟨some 52,none,some 60,some 65,none⟩,.early 5 6 64 6 7 0),
    (⟨some 52,none,some 60,some 5,none⟩,.drift 5 2 34 false 5 0)]),
   (some 52,some 2,[
    (⟨some 52,some 2,some 29,none,none⟩,.stop 2 2 12 (-1)),
    (⟨some 52,some 2,some 51,none,none⟩,.stop 2 2 12 (-1)),
    (⟨some 52,some 2,none,some 25,none⟩,.stop 3 2 21 (-1)),
    (⟨some 52,some 2,none,some 29,none⟩,.stop 3 2 18 (-1)),
    (⟨some 52,some 2,some 60,none,none⟩,.stop 7 2 34 (-1)),
    (⟨some 52,some 2,some 30,none,none⟩,.stop 2 2 12 (-1)),
    (⟨some 52,some 2,some 5,none,none⟩,.early 3 2 13 2 2 12),
    (⟨some 52,some 2,none,some 43,none⟩,.early 3 4 16 2 5 8),
    (⟨some 52,some 2,none,some 37,none⟩,.stop 5 2 34 8),
    (⟨some 52,some 2,none,some 5,none⟩,.drift 3 2 13 false 5 0),
    (⟨some 52,some 2,some 44,none,none⟩,.early 3 2 13 2 2 10),
    (⟨some 52,some 2,some 50,none,none⟩,.early 3 2 15 2 2 10),
    (⟨some 52,some 2,none,some 20,none⟩,.stop 5 2 73 7),
    (⟨some 52,some 2,some 47,none,none⟩,.early 3 4 14 2 5 10)])]

theorem sparse04p2Ok : safe .one sparse04p2=true := by decide +kernel

def sparse04p3 : Batch :=
  [(some 52,some 5,[
    (⟨some 52,some 5,none,some 18,none⟩,.early 3 2 15 3 3 0),
    (⟨some 52,some 5,none,some 65,none⟩,.early 3 2 17 3 3 0),
    (⟨some 52,some 5,none,some 25,none⟩,.early 3 2 9 3 2 3),
    (⟨some 52,some 5,none,some 51,none⟩,.drift 3 2 17 false 7 0),
    (⟨some 52,some 5,none,some 41,none⟩,.drift 5 2 16 false 10 0),
    (⟨some 52,some 5,none,some 5,none⟩,.drift 3 2 15 false 5 0),
    (⟨some 52,some 5,none,some 17,none⟩,.drift 3 2 0 false 15 4),
    (⟨some 52,some 5,none,some 30,none⟩,.drift 5 2 24 false 11 0),
    (⟨some 52,some 5,none,some 19,none⟩,.early 4 3 9 3 4 13),
    (⟨some 52,some 5,none,some 7,none⟩,.drift 3 3 20 true 6 1),
    (⟨some 52,some 5,none,some 22,none⟩,.drift 3 3 32 true 12 1),
    (⟨some 52,some 5,none,some 29,none⟩,.early 3 2 17 4 2 0),
    (⟨some 52,some 5,none,some 37,none⟩,.early 3 2 15 4 2 0),
    (⟨some 52,some 5,none,some 8,none⟩,.drift 3 3 20 true 6 1),
    (⟨some 52,some 5,none,some 58,none⟩,.drift 3 3 24 true 8 1),
    (⟨some 52,some 5,none,some 20,none⟩,.early 3 3 17 5 2 0),
    (⟨some 52,some 5,none,some 46,none⟩,.early 2 5 9 3 3 14),
    (⟨some 52,some 5,none,some 52,none⟩,.early 2 5 7 3 3 16),
    (⟨some 52,some 5,some 22,none,none⟩,.early 2 5 2 2 2 31),
    (⟨some 52,some 5,some 58,none,none⟩,.drift 2 5 3 false 51 7)]),
   (some 52,some 17,[
    (⟨some 52,some 17,none,some 18,none⟩,.drift 3 2 0 false 22 4),
    (⟨some 52,some 17,none,some 17,none⟩,.drift 3 2 0 false 22 4),
    (⟨some 52,some 17,none,some 65,none⟩,.drift 3 2 0 false 24 4),
    (⟨some 52,some 17,none,some 22,none⟩,.stop 3 2 30 (-5)),
    (⟨some 52,some 17,some 30,none,none⟩,.early 2 4 18 1 9 0),
    (⟨some 52,some 17,none,some 51,none⟩,.stop 3 2 39 (-8)),
    (⟨some 52,some 17,none,some 43,none⟩,.stop 3 2 37 (-8)),
    (⟨some 52,some 17,none,some 7,none⟩,.drift 3 2 4 false 56 1),
    (⟨some 52,some 17,none,some 8,none⟩,.stop 3 2 24 (-5)),
    (⟨some 52,some 17,none,some 29,none⟩,.drift 5 2 21 false 50 0),
    (⟨some 52,some 17,none,some 19,none⟩,.stop 3 4 61 (-12)),
    (⟨some 52,some 17,none,some 37,none⟩,.drift 5 2 19 false 48 0),
    (⟨some 52,some 17,none,some 58,none⟩,.stop 3 2 26 (-5)),
    (⟨some 52,some 17,none,some 20,none⟩,.early 4 4 9 3 4 32),
    (⟨some 52,some 17,none,some 5,none⟩,.drift 3 4 89 false 5 0),
    (⟨some 52,some 17,none,some 46,none⟩,.early 3 2 21 5 2 13),
    (⟨some 52,some 17,some 42,none,none⟩,.early 2 4 115 6 2 0),
    (⟨some 52,some 17,some 48,none,none⟩,.early 2 4 119 6 2 0)]),
   (some 52,some 18,[
    (⟨some 52,some 18,some 29,none,none⟩,.stop 2 2 14 1),
    (⟨some 52,some 18,some 51,none,none⟩,.early 7 4 34 9 4 0),
    (⟨some 52,some 18,some 41,none,none⟩,.stop 3 2 24 6),
    (⟨some 52,some 18,some 17,none,none⟩,.early 3 2 35 3 3 0),
    (⟨some 52,some 18,some 37,none,none⟩,.stop 3 2 24 6),
    (⟨some 52,some 18,some 30,none,none⟩,.stop 3 2 25 7),
    (⟨some 52,some 18,some 7,none,none⟩,.early 4 3 11 3 3 32),
    (⟨some 52,some 18,some 58,none,none⟩,.drift 3 2 4 false 62 0),
    (⟨some 52,some 18,some 8,none,none⟩,.drift 3 2 4 false 76 0),
    (⟨some 52,some 18,some 60,none,none⟩,.drift 3 2 4 false 76 0),
    (⟨some 52,some 18,some 59,none,none⟩,.early 3 2 21 4 2 0),
    (⟨some 52,some 18,some 53,none,none⟩,.drift 3 2 0 false 35 4),
    (⟨some 52,some 18,some 24,none,none⟩,.early 3 2 25 4 2 0)]),
   (some 52,some 24,[
    (⟨some 52,some 24,some 17,none,none⟩,.early 2 5 16 3 3 7),
    (⟨some 52,some 24,none,some 17,none⟩,.early 5 6 94 8 7 0),
    (⟨some 52,some 24,some 58,none,none⟩,.early 3 4 7 2 5 15),
    (⟨some 52,some 24,some 41,none,none⟩,.early 2 2 15 3 3 7),
    (⟨some 52,some 24,some 30,none,none⟩,.early 3 5 7 2 3 16),
    (⟨some 52,some 24,some 8,none,none⟩,.early 2 4 37 3 3 7),
    (⟨some 52,some 24,some 7,none,none⟩,.early 2 4 36 3 2 7)]),
   (some 52,some 25,[
    (⟨some 52,some 25,none,some 25,none⟩,.drift 3 2 12 false 5 1),
    (⟨some 52,some 25,none,some 18,none⟩,.stop 3 2 21 5),
    (⟨some 52,some 25,some 60,none,none⟩,.early 2 5 28 3 5 3),
    (⟨some 52,some 25,none,some 65,none⟩,.stop 3 2 23 5),
    (⟨some 52,some 25,none,some 7,none⟩,.drift 5 2 35 true 8 2),
    (⟨some 52,some 25,none,some 29,none⟩,.drift 3 2 0 false 39 4),
    (⟨some 52,some 25,none,some 17,none⟩,.stop 3 2 21 5),
    (⟨some 52,some 25,none,some 30,none⟩,.drift 3 2 13 false 10 0),
    (⟨some 52,some 25,none,some 37,none⟩,.drift 3 2 0 false 35 4),
    (⟨some 52,some 25,none,some 19,none⟩,.early 3 2 42 3 2 0),
    (⟨some 52,some 25,none,some 32,none⟩,.early 5 2 82 11 2 0),
    (⟨some 52,some 25,none,some 8,none⟩,.drift 3 2 62 true 8 2),
    (⟨some 52,some 25,none,some 22,none⟩,.drift 3 2 0 false 33 4),
    (⟨some 52,some 25,none,some 58,none⟩,.drift 3 2 70 true 10 2),
    (⟨some 52,some 25,none,some 5,none⟩,.drift 3 2 44 false 5 0),
    (⟨some 52,some 25,none,some 20,none⟩,.stop 3 2 36 4)]),
   (some 52,some 27,[
    (⟨some 52,some 27,some 41,none,none⟩,.drift 2 2 7 false 5 0),
    (⟨some 52,some 27,some 5,none,none⟩,.early 3 4 10 2 5 2),
    (⟨some 52,some 27,some 29,none,none⟩,.drift 3 2 0 false 17 5),
    (⟨some 52,some 27,some 30,none,none⟩,.drift 2 2 7 false 6 0),
    (⟨some 52,some 27,some 37,none,none⟩,.drift 3 2 0 false 15 5),
    (⟨some 52,some 27,some 58,none,none⟩,.early 3 3 29 2 3 10),
    (⟨some 52,some 27,some 59,none,none⟩,.early 1 5 0 3 3 36),
    (⟨some 52,some 27,some 24,none,none⟩,.early 1 5 0 3 3 40),
    (⟨some 52,some 27,some 53,none,none⟩,.early 1 5 0 3 3 38),
    (⟨some 52,some 27,some 7,none,none⟩,.early 1 5 0 3 3 36),
    (⟨some 52,some 27,some 51,none,none⟩,.early 3 4 10 2 5 50),
    (⟨some 52,some 27,some 22,none,none⟩,.early 3 3 48 3 2 7),
    (⟨some 52,some 27,some 44,none,none⟩,.early 3 2 13 2 2 10),
    (⟨some 52,some 27,some 50,none,none⟩,.early 3 2 13 2 2 10),
    (⟨some 52,some 27,some 25,none,none⟩,.early 3 2 28 2 2 7)]),
   (some 52,some 28,[
    (⟨some 52,some 28,none,some 41,none⟩,.drift 3 2 10 false 6 0),
    (⟨some 52,some 28,none,some 25,none⟩,.drift 3 2 10 false 10 0),
    (⟨some 52,some 28,some 41,none,none⟩,.early 2 2 12 3 3 10),
    (⟨some 52,some 28,none,some 43,none⟩,.early 3 4 14 2 5 8),
    (⟨some 52,some 28,none,some 33,none⟩,.stop 3 2 18 1),
    (⟨some 52,some 28,none,some 5,none⟩,.drift 3 2 11 false 5 0),
    (⟨some 52,some 28,some 47,none,none⟩,.early 3 4 12 2 5 10),
    (⟨some 52,some 28,some 5,none,none⟩,.early 3 2 11 2 2 12),
    (⟨some 52,some 28,none,some 37,none⟩,.stop 5 2 32 8),
    (⟨some 52,some 28,some 30,none,none⟩,.early 3 5 10 2 3 13)])]

theorem sparse04p3Ok : safe .one sparse04p3=true := by decide +kernel

def sparse04p4 : Batch :=
  [(some 52,some 28,[
    (⟨some 52,some 28,some 44,none,none⟩,.early 3 2 11 2 2 10),
    (⟨some 52,some 28,some 50,none,none⟩,.early 3 2 13 2 2 10),
    (⟨some 52,some 28,none,some 20,none⟩,.stop 5 2 71 7),
    (⟨some 52,some 28,none,some 52,none⟩,.early 2 5 7 3 3 14),
    (⟨some 52,some 28,none,some 46,none⟩,.early 2 5 9 3 3 14)]),
   (some 52,some 30,[
    (⟨some 52,some 30,some 60,none,none⟩,.drift 2 3 42 false 2 0),
    (⟨some 52,some 30,some 8,none,none⟩,.drift 2 3 44 false 2 0)]),
   (some 52,some 32,[
    (⟨some 52,some 32,some 51,none,none⟩,.early 2 4 10 2 3 29)]),
   (some 52,some 44,[
    (⟨some 52,some 44,none,some 25,none⟩,.drift 3 2 10 false 13 0),
    (⟨some 52,some 44,none,some 43,none⟩,.early 2 5 8 3 3 17),
    (⟨some 52,some 44,some 41,none,none⟩,.early 2 2 12 3 3 10),
    (⟨some 52,some 44,some 51,none,none⟩,.early 3 4 12 2 5 10),
    (⟨some 52,some 44,some 30,none,none⟩,.early 3 5 10 2 3 13),
    (⟨some 52,some 44,some 44,none,none⟩,.early 3 4 14 2 5 10),
    (⟨some 52,some 44,some 47,none,none⟩,.early 2 5 10 3 3 15),
    (⟨some 52,some 44,some 50,none,none⟩,.early 3 4 16 2 5 10),
    (⟨some 52,some 44,some 8,none,none⟩,.early 2 4 5 2 3 26)]),
   (some 52,some 45,[
    (⟨some 52,some 45,some 59,none,none⟩,.early 2 5 32 2 5 0),
    (⟨some 52,some 45,some 24,none,none⟩,.early 2 5 40 2 5 0),
    (⟨some 52,some 45,some 58,none,none⟩,.drift 3 2 4 false 72 0),
    (⟨some 52,some 45,some 8,none,none⟩,.drift 3 2 4 false 96 0),
    (⟨some 52,some 45,none,some 7,none⟩,.drift 5 3 30 true 8 2)]),
   (some 52,some 47,[
    (⟨some 52,some 47,some 29,none,none⟩,.drift 2 2 9 false 3 0),
    (⟨some 52,some 47,some 30,none,none⟩,.drift 2 2 9 false 3 0)]),
   (some 52,some 49,[
    (⟨some 52,some 49,none,some 25,none⟩,.drift 3 2 9 false 6 0)]),
   (some 52,some 50,[
    (⟨some 52,some 50,none,some 25,none⟩,.drift 3 2 9 false 6 0),
    (⟨some 52,some 50,some 60,none,none⟩,.early 2 4 4 2 3 33)]),
   (some 52,some 52,[
    (⟨some 52,some 52,none,some 5,none⟩,.drift 3 2 13 false 5 0),
    (⟨some 52,some 52,none,some 51,none⟩,.early 2 5 7 3 3 18),
    (⟨some 52,some 52,none,some 48,none⟩,.early 3 4 8 2 5 4)]),
   (some 52,some 65,[
    (⟨some 52,some 65,some 29,none,none⟩,.stop 2 2 15 2),
    (⟨some 52,some 65,some 51,none,none⟩,.stop 3 2 28 6),
    (⟨some 52,some 65,some 30,none,none⟩,.stop 2 2 15 1),
    (⟨some 52,some 65,some 17,none,none⟩,.early 3 2 37 3 3 0),
    (⟨some 52,some 65,some 37,none,none⟩,.stop 3 2 26 6),
    (⟨some 52,some 65,some 7,none,none⟩,.early 4 3 11 3 3 34),
    (⟨some 52,some 65,some 58,none,none⟩,.drift 3 2 4 false 64 0),
    (⟨some 52,some 65,some 8,none,none⟩,.drift 3 2 4 false 78 0),
    (⟨some 52,some 65,some 60,none,none⟩,.drift 3 2 4 false 78 0),
    (⟨some 52,some 65,some 59,none,none⟩,.early 3 2 23 4 2 0),
    (⟨some 52,some 65,some 53,none,none⟩,.drift 3 2 0 false 37 4),
    (⟨some 52,some 65,some 24,none,none⟩,.early 3 2 27 4 2 0)]),
   (some 53,none,[
    (⟨some 53,none,none,some 29,none⟩,.early 5 8 0 2 11 56),
    (⟨some 53,none,none,some 37,none⟩,.early 5 8 0 2 11 54),
    (⟨some 53,none,none,some 20,none⟩,.early 6 7 0 2 11 58),
    (⟨some 53,none,some 5,some 43,none⟩,.stop 5 2 26 (-6)),
    (⟨some 53,none,some 32,some 45,none⟩,.early 2 11 45 7 7 0),
    (⟨some 53,none,some 27,some 45,none⟩,.stop 5 2 32 4),
    (⟨some 53,none,some 25,some 45,none⟩,.stop 5 2 31 4),
    (⟨some 53,none,some 25,some 46,none⟩,.stop 5 2 31 7),
    (⟨some 53,none,some 25,some 52,none⟩,.stop 5 2 33 7),
    (⟨some 53,none,some 7,some 41,none⟩,.stop 7 2 38 (-8)),
    (⟨some 53,none,some 49,some 25,none⟩,.stop 7 2 35 4),
    (⟨some 53,none,some 50,some 25,none⟩,.stop 7 2 35 9),
    (⟨some 53,none,some 44,some 25,none⟩,.stop 7 2 37 9),
    (⟨some 53,none,some 7,some 33,none⟩,.stop 7 2 40 (-8)),
    (⟨some 53,none,some 30,some 45,none⟩,.early 2 11 47 7 7 0),
    (⟨some 53,none,some 49,some 22,none⟩,.early 2 13 59 5 9 0),
    (⟨some 53,none,some 8,some 45,none⟩,.early 5 8 0 2 11 62),
    (⟨some 53,none,some 32,some 25,none⟩,.stop 7 2 45 9),
    (⟨some 53,none,some 30,some 25,none⟩,.stop 7 2 47 9),
    (⟨some 53,none,some 49,some 8,none⟩,.early 5 10 0 2 13 66),
    (⟨some 53,none,some 60,some 45,none⟩,.stop 5 2 30 (-7)),
    (⟨some 53,none,some 58,some 45,none⟩,.early 5 8 0 2 11 64)]),
   (some 53,some 2,[
    (⟨some 53,some 2,none,some 25,none⟩,.stop 5 2 28 (-6)),
    (⟨some 53,some 2,none,some 8,none⟩,.early 1 12 0 2 11 80),
    (⟨some 53,some 2,none,some 58,none⟩,.early 1 12 0 2 11 82),
    (⟨some 53,some 2,some 60,none,none⟩,.early 1 14 0 2 13 88),
    (⟨some 53,some 2,some 5,none,none⟩,.stop 7 4 70 6),
    (⟨some 53,some 2,some 25,none,none⟩,.stop 7 4 74 6),
    (⟨some 53,some 2,some 51,none,none⟩,.early 1 14 0 2 13 76)]),
   (some 53,some 24,[
    (⟨some 53,some 24,none,some 41,none⟩,.stop 5 2 34 (-6)),
    (⟨some 53,some 24,none,some 33,none⟩,.stop 5 2 36 (-6)),
    (⟨some 53,some 24,some 41,none,none⟩,.early 3 5 41 7 2 42),
    (⟨some 53,some 24,some 33,none,none⟩,.early 3 5 41 7 2 44)]),
   (some 53,some 28,[
    (⟨some 53,some 28,none,some 25,none⟩,.stop 5 2 26 (-6)),
    (⟨some 53,some 28,none,some 8,none⟩,.early 1 12 0 2 11 78),
    (⟨some 53,some 28,none,some 33,none⟩,.stop 3 5 44 1),
    (⟨some 53,some 28,none,some 58,none⟩,.early 1 12 0 2 11 80),
    (⟨some 53,some 28,some 5,none,none⟩,.stop 7 4 68 6)])]

theorem sparse04p4Ok : safe .one sparse04p4=true := by decide +kernel

def sparse04p5 : Batch :=
  [(some 53,some 28,[
    (⟨some 53,some 28,some 51,none,none⟩,.early 1 14 0 2 13 74),
    (⟨some 53,some 28,some 25,none,none⟩,.stop 7 4 70 6),
    (⟨some 53,some 28,some 60,none,none⟩,.early 1 14 0 2 13 86)]),
   (some 53,some 30,[
    (⟨some 53,some 30,some 5,none,none⟩,.early 2 3 20 2 3 2)]),
   (some 53,some 32,[
    (⟨some 53,some 32,some 5,none,none⟩,.early 2 3 18 2 3 2),
    (⟨some 53,some 32,some 25,none,none⟩,.stop 3 2 29 5),
    (⟨some 53,some 32,none,some 25,none⟩,.early 2 11 49 7 7 0),
    (⟨some 53,some 32,none,some 41,none⟩,.early 2 11 45 7 7 0)]),
   (some 53,some 45,[
    (⟨some 53,some 45,some 25,none,none⟩,.stop 3 2 27 5),
    (⟨some 53,some 45,none,some 7,none⟩,.stop 5 3 38 (-12)),
    (⟨some 53,some 45,some 59,none,none⟩,.early 2 3 16 2 2 6),
    (⟨some 53,some 45,some 8,none,none⟩,.stop 3 2 38 (-5)),
    (⟨some 53,some 45,some 60,none,none⟩,.stop 3 3 34 (-11)),
    (⟨some 53,some 45,some 58,none,none⟩,.stop 3 2 28 (-5)),
    (⟨some 53,some 45,some 24,none,none⟩,.early 2 3 20 2 2 6),
    (⟨some 53,some 45,some 5,none,none⟩,.early 2 3 16 2 2 2)]),
   (some 53,some 46,[
    (⟨some 53,some 46,some 25,none,none⟩,.stop 3 2 27 5),
    (⟨some 53,some 46,some 5,none,none⟩,.early 2 3 16 2 3 2)]),
   (some 53,some 47,[
    (⟨some 53,some 47,some 25,none,none⟩,.early 2 3 13 2 2 9),
    (⟨some 53,some 47,some 27,none,none⟩,.drift 2 3 11 true 13 0),
    (⟨some 53,some 47,some 48,none,none⟩,.drift 2 3 12 true 1 0),
    (⟨some 53,some 47,some 47,none,none⟩,.drift 2 3 12 true 1 0),
    (⟨some 53,some 47,some 5,none,none⟩,.drift 2 3 11 true 4 0)]),
   (some 53,some 49,[
    (⟨some 53,some 49,none,some 25,none⟩,.stop 3 2 27 5),
    (⟨some 53,some 49,none,some 8,none⟩,.stop 3 2 38 (-5)),
    (⟨some 53,some 49,none,some 58,none⟩,.stop 3 2 28 (-5)),
    (⟨some 53,some 49,some 25,none,none⟩,.stop 7 2 37 4)]),
   (some 53,some 50,[
    (⟨some 53,some 50,none,some 25,none⟩,.stop 3 2 27 5),
    (⟨some 53,some 50,some 25,none,none⟩,.stop 7 2 37 4)]),
   (some 53,some 52,[
    (⟨some 53,some 52,none,some 51,none⟩,.drift 2 3 12 true 1 0),
    (⟨some 53,some 52,none,some 42,none⟩,.early 3 4 7 2 5 21),
    (⟨some 53,some 52,none,some 48,none⟩,.early 3 4 8 2 5 22)]),
   (some 58,none,[
    (⟨some 58,none,some 8,some 41,none⟩,.early 2 5 71 6 2 0),
    (⟨some 58,none,some 41,some 8,none⟩,.early 2 5 53 4 4 0),
    (⟨some 58,none,some 42,some 5,none⟩,.drift 2 5 21 false 5 0),
    (⟨some 58,none,some 41,some 5,none⟩,.drift 2 5 21 false 5 0),
    (⟨some 58,none,some 48,some 5,none⟩,.drift 2 5 23 false 5 0),
    (⟨some 58,none,none,some 19,none⟩,.early 4 7 0 2 9 50),
    (⟨some 58,none,some 50,some 25,none⟩,.early 7 2 23 8 2 0),
    (⟨some 58,none,some 44,some 25,none⟩,.early 7 2 25 8 2 0),
    (⟨some 58,none,some 49,some 25,none⟩,.stop 2 5 31 6),
    (⟨some 58,none,some 32,some 45,none⟩,.early 2 5 67 2 10 0),
    (⟨some 58,none,some 32,some 25,none⟩,.early 7 2 33 8 2 0),
    (⟨some 58,none,some 30,some 25,none⟩,.early 7 2 35 8 2 0),
    (⟨some 58,none,some 8,some 45,none⟩,.early 5 2 71 5 3 0),
    (⟨some 58,none,some 49,some 8,none⟩,.early 7 2 83 7 3 0),
    (⟨some 58,none,some 25,some 46,none⟩,.early 5 2 19 6 2 0),
    (⟨some 58,none,some 25,some 52,none⟩,.early 5 2 21 6 2 0),
    (⟨some 58,none,some 27,some 45,none⟩,.stop 5 2 42 4)]),
   (some 58,some 32,[
    (⟨some 58,some 32,some 25,none,none⟩,.early 3 2 17 4 2 0),
    (⟨some 58,some 32,none,some 5,none⟩,.drift 2 3 29 false 5 0)]),
   (some 58,some 43,[
    (⟨some 58,some 43,some 25,none,none⟩,.stop 3 2 20 (-4)),
    (⟨some 58,some 43,none,some 5,none⟩,.drift 2 3 21 true 1 0)]),
   (some 58,some 44,[
    (⟨some 58,some 44,none,some 25,none⟩,.early 5 2 25 6 2 0),
    (⟨some 58,some 44,none,some 43,none⟩,.early 3 11 17 2 13 40)]),
   (some 58,some 45,[
    (⟨some 58,some 45,some 25,none,none⟩,.drift 3 2 0 false 15 4),
    (⟨some 58,some 45,some 59,none,none⟩,.stop 3 2 24 (-4)),
    (⟨some 58,some 45,some 27,none,none⟩,.early 2 13 57 4 12 0),
    (⟨some 58,some 45,some 60,none,none⟩,.stop 3 2 24 (-5)),
    (⟨some 58,some 45,some 24,none,none⟩,.stop 3 2 28 (-4)),
    (⟨some 58,some 45,some 8,none,none⟩,.early 2 5 18 3 3 41),
    (⟨some 58,some 45,some 58,none,none⟩,.early 2 13 45 5 11 0),
    (⟨some 58,some 45,some 22,none,none⟩,.early 2 25 112 7 24 0),
    (⟨some 58,some 45,none,some 7,none⟩,.drift 2 3 17 true 9 2)]),
   (some 58,some 46,[
    (⟨some 58,some 46,some 25,none,none⟩,.early 3 2 15 4 2 0),
    (⟨some 58,some 46,none,some 5,none⟩,.drift 2 3 27 false 5 0)]),
   (some 58,some 47,[
    (⟨some 58,some 47,some 25,none,none⟩,.stop 3 2 18 (-4)),
    (⟨some 58,some 47,some 27,none,none⟩,.stop 3 3 30 (-12)),
    (⟨some 58,some 47,some 22,none,none⟩,.early 2 4 27 3 2 8)]),
   (some 58,some 49,[
    (⟨some 58,some 49,none,some 25,none⟩,.drift 3 2 0 false 15 4),
    (⟨some 58,some 49,none,some 8,none⟩,.early 2 4 17 3 2 50),
    (⟨some 58,some 49,some 25,none,none⟩,.stop 7 2 39 (-4)),
    (⟨some 58,some 49,none,some 58,none⟩,.early 2 4 17 3 2 40)]),
   (some 58,some 50,[
    (⟨some 58,some 50,none,some 25,none⟩,.early 3 2 15 4 2 0)]),
   (some 58,some 52,[
    (⟨some 58,some 52,none,some 5,none⟩,.drift 2 3 21 true 8 0)]),
   (some 60,none,[
    (⟨some 60,none,some 5,some 43,none⟩,.stop 5 2 24 (-6)),
    (⟨some 60,none,some 25,some 45,none⟩,.stop 5 2 34 (-4)),
    (⟨some 60,none,some 27,some 45,none⟩,.stop 5 2 33 (-3)),
    (⟨some 60,none,some 8,some 41,none⟩,.early 2 5 59 6 2 0),
    (⟨some 60,none,some 7,some 41,none⟩,.stop 7 2 36 (-8)),
    (⟨some 60,none,some 7,some 33,none⟩,.stop 7 2 38 (-8)),
    (⟨some 60,none,some 24,some 41,none⟩,.early 6 7 0 2 11 38),
    (⟨some 60,none,some 24,some 33,none⟩,.early 6 7 0 2 11 40),
    (⟨some 60,none,some 25,some 46,none⟩,.early 5 2 49 5 3 0),
    (⟨some 60,none,some 25,some 52,none⟩,.early 5 2 51 5 3 0),
    (⟨some 60,none,some 24,some 45,none⟩,.stop 5 2 32 (-6)),
    (⟨some 60,none,some 22,some 41,none⟩,.early 2 11 37 9 7 0),
    (⟨some 60,none,some 50,some 25,none⟩,.early 7 2 61 7 3 0),
    (⟨some 60,none,some 49,some 8,none⟩,.early 7 2 81 7 3 0),
    (⟨some 60,none,some 58,some 45,none⟩,.early 2 11 39 7 7 0),
    (⟨some 60,none,some 49,some 25,none⟩,.stop 7 2 38 (-4)),
    (⟨some 60,none,some 8,some 45,none⟩,.early 2 13 105 8 8 0),
    (⟨some 60,none,some 60,some 45,none⟩,.stop 5 2 28 (-7))])]

theorem sparse04p5Ok : safe .one sparse04p5=true := by decide +kernel

def sparse04p6 : Batch :=
  [(some 60,some 30,[
    (⟨some 60,some 30,some 32,none,none⟩,.drift 2 13 59 false 2 0),
    (⟨some 60,some 30,some 5,none,none⟩,.drift 2 13 77 false 2 0)]),
   (some 60,some 32,[
    (⟨some 60,some 32,none,some 25,none⟩,.early 2 4 42 2 3 63),
    (⟨some 60,some 32,none,some 33,none⟩,.stop 2 3 24 1),
    (⟨some 60,some 32,some 49,none,none⟩,.early 2 25 80 8 21 0),
    (⟨some 60,some 32,none,some 58,none⟩,.early 2 4 21 2 3 20)]),
   (some 60,some 45,[
    (⟨some 60,some 45,none,some 25,none⟩,.stop 2 3 71 (-9)),
    (⟨some 60,some 45,some 25,none,none⟩,.stop 3 2 30 (-4)),
    (⟨some 60,some 45,none,some 7,none⟩,.stop 5 3 34 (-12)),
    (⟨some 60,some 45,some 60,none,none⟩,.stop 3 3 30 (-11)),
    (⟨some 60,some 45,some 8,none,none⟩,.stop 3 2 36 (-5)),
    (⟨some 60,some 45,some 59,none,none⟩,.stop 3 3 30 (-10)),
    (⟨some 60,some 45,some 58,none,none⟩,.stop 3 2 26 (-5)),
    (⟨some 60,some 45,none,some 32,none⟩,.early 2 4 17 2 3 53),
    (⟨some 60,some 45,some 24,none,none⟩,.stop 3 3 34 (-10))]),
   (some 60,some 46,[
    (⟨some 60,some 46,some 25,none,none⟩,.early 7 4 60 9 4 0),
    (⟨some 60,some 46,none,some 25,none⟩,.early 2 4 42 2 3 61)]),
   (some 60,some 47,[
    (⟨some 60,some 47,some 25,none,none⟩,.early 2 3 11 2 2 7),
    (⟨some 60,some 47,some 27,none,none⟩,.stop 2 3 32 (-10)),
    (⟨some 60,some 47,some 48,none,none⟩,.drift 2 3 10 true 1 0),
    (⟨some 60,some 47,some 47,none,none⟩,.drift 2 3 10 true 1 0),
    (⟨some 60,some 47,some 44,none,none⟩,.drift 2 3 9 true 2 0),
    (⟨some 60,some 47,some 5,none,none⟩,.drift 2 3 9 true 4 0),
    (⟨some 60,some 47,some 30,none,none⟩,.drift 2 3 19 false 3 0)]),
   (some 60,some 49,[
    (⟨some 60,some 49,none,some 25,none⟩,.stop 3 2 30 (-4)),
    (⟨some 60,some 49,none,some 8,none⟩,.stop 3 2 36 (-5)),
    (⟨some 60,some 49,none,some 58,none⟩,.stop 3 2 26 (-5)),
    (⟨some 60,some 49,none,some 43,none⟩,.early 2 3 19 2 3 17)]),
   (some 60,some 50,[
    (⟨some 60,some 50,none,some 25,none⟩,.drift 3 3 39 false 73 8),
    (⟨some 60,some 50,none,some 8,none⟩,.early 2 3 50 2 2 11),
    (⟨some 60,some 50,some 25,none,none⟩,.stop 7 2 40 (-4))]),
   (some 60,some 52,[
    (⟨some 60,some 52,none,some 51,none⟩,.drift 2 3 10 true 1 0),
    (⟨some 60,some 52,none,some 48,none⟩,.early 3 4 7 2 5 17),
    (⟨some 60,some 52,none,some 33,none⟩,.stop 2 3 26 1),
    (⟨some 60,some 52,none,some 42,none⟩,.early 3 4 7 2 5 17)]),
   (some 62,none,[
    (⟨some 62,none,some 7,some 41,none⟩,.stop 7 2 52 6),
    (⟨some 62,none,some 7,some 33,none⟩,.stop 7 2 54 6),
    (⟨some 62,none,some 27,some 45,none⟩,.early 2 2 100 3 2 0),
    (⟨some 62,none,some 49,some 25,none⟩,.stop 7 2 21 4),
    (⟨some 62,none,some 50,some 25,none⟩,.stop 7 2 21 9),
    (⟨some 62,none,some 44,some 25,none⟩,.stop 7 2 23 9),
    (⟨some 62,none,some 32,some 45,none⟩,.early 7 4 74 10 5 0),
    (⟨some 62,none,some 32,some 25,none⟩,.stop 7 2 31 9),
    (⟨some 62,none,some 30,some 25,none⟩,.stop 7 2 33 9),
    (⟨some 62,none,some 8,some 45,none⟩,.early 5 2 61 5 3 0),
    (⟨some 62,none,some 49,some 8,none⟩,.early 7 2 69 7 3 0),
    (⟨some 62,none,some 25,some 45,none⟩,.stop 5 2 17 4),
    (⟨some 62,none,some 25,some 46,none⟩,.stop 5 2 17 7),
    (⟨some 62,none,some 25,some 52,none⟩,.stop 5 2 19 7),
    (⟨some 62,none,some 60,some 45,none⟩,.early 5 2 41 5 3 0)]),
   (some 62,some 32,[
    (⟨some 62,some 32,some 25,none,none⟩,.stop 3 2 15 5)]),
   (some 62,some 43,[
    (⟨some 62,some 43,some 25,none,none⟩,.early 2 4 0 3 3 26)]),
   (some 62,some 44,[
    (⟨some 62,some 44,none,some 25,none⟩,.stop 5 2 23 7)]),
   (some 62,some 45,[
    (⟨some 62,some 45,some 25,none,none⟩,.stop 3 2 13 5),
    (⟨some 62,some 45,some 59,none,none⟩,.early 2 4 0 3 3 30),
    (⟨some 62,some 45,some 8,none,none⟩,.early 4 3 8 3 3 35),
    (⟨some 62,some 45,some 58,none,none⟩,.early 4 3 8 3 3 25),
    (⟨some 62,some 45,some 60,none,none⟩,.early 4 3 9 3 3 16),
    (⟨some 62,some 45,some 24,none,none⟩,.early 2 4 0 3 3 34),
    (⟨some 62,some 45,none,some 7,none⟩,.stop 5 2 44 4)]),
   (some 62,some 46,[
    (⟨some 62,some 46,some 25,none,none⟩,.stop 3 2 13 5)]),
   (some 62,some 47,[
    (⟨some 62,some 47,some 25,none,none⟩,.early 2 4 0 3 3 24),
    (⟨some 62,some 47,some 22,none,none⟩,.early 2 5 13 3 3 8),
    (⟨some 62,some 47,some 27,none,none⟩,.stop 3 3 27 (-11))]),
   (some 62,some 49,[
    (⟨some 62,some 49,none,some 25,none⟩,.stop 3 2 13 5),
    (⟨some 62,some 49,some 25,none,none⟩,.stop 7 2 23 4),
    (⟨some 62,some 49,none,some 8,none⟩,.early 4 3 8 3 3 35),
    (⟨some 62,some 49,none,some 58,none⟩,.early 4 3 8 3 3 25)]),
   (some 62,some 50,[
    (⟨some 62,some 50,none,some 25,none⟩,.stop 3 2 13 5),
    (⟨some 62,some 50,some 25,none,none⟩,.stop 7 2 23 4)]),
   (some 64,none,[
    (⟨some 64,none,some 27,some 45,none⟩,.stop 5 2 46 4),
    (⟨some 64,none,some 7,some 41,none⟩,.stop 7 2 54 6),
    (⟨some 64,none,some 7,some 33,none⟩,.stop 7 2 56 6),
    (⟨some 64,none,some 49,some 25,none⟩,.early 7 2 37 8 2 0),
    (⟨some 64,none,some 32,some 45,none⟩,.early 7 4 76 10 5 0),
    (⟨some 64,none,some 25,some 45,none⟩,.early 5 2 33 6 2 0),
    (⟨some 64,none,some 17,some 43,none⟩,.stop 5 2 32 (-7)),
    (⟨some 64,none,some 8,some 45,none⟩,.early 5 2 63 5 3 0),
    (⟨some 64,none,some 49,some 8,none⟩,.early 7 2 71 7 3 0),
    (⟨some 64,none,some 60,some 45,none⟩,.early 5 2 43 5 3 0)]),
   (some 64,some 32,[
    (⟨some 64,some 32,some 25,none,none⟩,.stop 3 2 35 (-3))]),
   (some 64,some 43,[
    (⟨some 64,some 43,some 25,none,none⟩,.drift 3 3 16 true 1 0)]),
   (some 64,some 44,[
    (⟨some 64,some 44,none,some 25,none⟩,.early 3 6 10 3 3 47)]),
   (some 64,some 45,[
    (⟨some 64,some 45,some 25,none,none⟩,.stop 7 2 31 (-4)),
    (⟨some 64,some 45,some 59,none,none⟩,.early 3 3 25 3 2 15),
    (⟨some 64,some 45,some 8,none,none⟩,.early 4 3 9 3 3 38),
    (⟨some 64,some 45,some 58,none,none⟩,.early 4 3 9 3 3 28),
    (⟨some 64,some 45,some 24,none,none⟩,.early 3 3 33 3 2 19),
    (⟨some 64,some 45,some 60,none,none⟩,.early 4 4 9 3 4 30)])]

theorem sparse04p6Ok : safe .one sparse04p6=true := by decide +kernel

def sparse04p7 : Batch :=
  [(some 64,some 45,[
    (⟨some 64,some 45,none,some 7,none⟩,.stop 2 2 48 (-8))]),
   (some 64,some 46,[
    (⟨some 64,some 46,some 25,none,none⟩,.stop 3 2 29 (-3))]),
   (some 64,some 47,[
    (⟨some 64,some 47,some 25,none,none⟩,.early 3 3 16 3 2 12),
    (⟨some 64,some 47,some 22,none,none⟩,.early 2 5 15 3 3 8),
    (⟨some 64,some 47,some 27,none,none⟩,.stop 3 3 34 (-10))]),
   (some 64,some 49,[
    (⟨some 64,some 49,none,some 25,none⟩,.early 3 4 41 4 4 0),
    (⟨some 64,some 49,none,some 8,none⟩,.early 4 3 9 3 3 38),
    (⟨some 64,some 49,none,some 58,none⟩,.early 4 3 9 3 3 28)]),
   (some 64,some 50,[
    (⟨some 64,some 50,none,some 25,none⟩,.stop 3 2 29 (-3)),
    (⟨some 64,some 50,some 25,none,none⟩,.early 7 2 39 8 2 0)]),
   (some 66,none,[
    (⟨some 66,none,some 49,some 25,none⟩,.stop 7 2 31 4),
    (⟨some 66,none,some 50,some 25,none⟩,.stop 7 2 31 9),
    (⟨some 66,none,some 44,some 25,none⟩,.stop 7 2 33 9),
    (⟨some 66,none,some 32,some 45,none⟩,.early 7 2 67 11 3 0),
    (⟨some 66,none,some 7,some 41,none⟩,.early 7 4 32 6 5 8),
    (⟨some 66,none,some 7,some 33,none⟩,.early 7 4 34 6 5 8),
    (⟨some 66,none,some 32,some 25,none⟩,.stop 7 2 41 9),
    (⟨some 66,none,some 30,some 25,none⟩,.stop 7 2 43 9),
    (⟨some 66,none,some 8,some 45,none⟩,.early 5 6 54 6 7 0),
    (⟨some 66,none,some 49,some 8,none⟩,.early 7 4 62 8 5 0),
    (⟨some 66,none,some 50,some 17,none⟩,.early 2 4 103 6 2 0),
    (⟨some 66,none,some 44,some 17,none⟩,.early 2 4 105 6 2 0),
    (⟨some 66,none,some 60,some 45,none⟩,.early 5 6 32 6 7 0),
    (⟨some 66,none,some 25,some 45,none⟩,.stop 5 2 27 4),
    (⟨some 66,none,some 25,some 46,none⟩,.stop 5 2 27 7),
    (⟨some 66,none,some 25,some 52,none⟩,.stop 5 2 29 7)]),
   (some 66,some 25,[
    (⟨some 66,some 25,none,none,none⟩,.drift 3 2 4 false 76 0)]),
   (some 66,some 32,[
    (⟨some 66,some 32,some 25,none,none⟩,.stop 3 2 25 5)]),
   (some 66,some 43,[
    (⟨some 66,some 43,some 25,none,none⟩,.drift 3 2 0 false 19 5),
    (⟨some 66,some 43,some 22,none,none⟩,.early 3 4 10 2 5 4),
    (⟨some 66,some 43,some 32,none,none⟩,.early 3 2 27 2 2 4)]),
   (some 66,some 44,[
    (⟨some 66,some 44,none,some 25,none⟩,.stop 5 2 33 7),
    (⟨some 66,some 44,none,some 17,none⟩,.early 3 4 22 2 5 4)]),
   (some 66,some 45,[
    (⟨some 66,some 45,some 25,none,none⟩,.stop 3 2 23 5),
    (⟨some 66,some 45,some 59,none,none⟩,.early 3 2 23 3 3 0),
    (⟨some 66,some 45,some 24,none,none⟩,.early 3 2 27 3 3 0),
    (⟨some 66,some 45,some 8,none,none⟩,.drift 3 2 4 false 72 0),
    (⟨some 66,some 45,some 58,none,none⟩,.drift 3 2 4 false 62 0),
    (⟨some 66,some 45,some 60,none,none⟩,.drift 3 2 4 false 50 0)]),
   (some 66,some 46,[
    (⟨some 66,some 46,some 25,none,none⟩,.stop 3 2 23 5)]),
   (some 66,some 47,[
    (⟨some 66,some 47,some 25,none,none⟩,.drift 3 2 0 false 17 4),
    (⟨some 66,some 47,some 22,none,none⟩,.early 3 4 8 2 5 4),
    (⟨some 66,some 47,some 32,none,none⟩,.early 3 2 25 2 2 4),
    (⟨some 66,some 47,some 27,none,none⟩,.drift 3 3 22 true 9 0)]),
   (some 66,some 49,[
    (⟨some 66,some 49,none,some 25,none⟩,.stop 3 2 23 5),
    (⟨some 66,some 49,none,some 8,none⟩,.drift 3 2 4 false 72 0),
    (⟨some 66,some 49,some 25,none,none⟩,.stop 7 2 33 4),
    (⟨some 66,some 49,none,some 58,none⟩,.drift 3 2 4 false 62 0)]),
   (some 66,some 50,[
    (⟨some 66,some 50,none,some 25,none⟩,.stop 3 2 23 5),
    (⟨some 66,some 50,some 25,none,none⟩,.stop 7 2 33 4)]),
   (some 66,some 52,[
    (⟨some 66,some 52,some 25,none,none⟩,.stop 2 5 62 11)]),
   (some 68,none,[
    (⟨some 68,none,some 27,some 45,none⟩,.early 5 6 48 6 7 0),
    (⟨some 68,none,some 7,some 41,none⟩,.early 7 4 30 6 5 8),
    (⟨some 68,none,some 7,some 33,none⟩,.early 7 4 32 6 5 8),
    (⟨some 68,none,some 49,some 25,none⟩,.stop 7 2 24 5),
    (⟨some 68,none,some 50,some 25,none⟩,.stop 7 2 24 10),
    (⟨some 68,none,some 44,some 25,none⟩,.stop 7 2 26 10),
    (⟨some 68,none,some 32,some 45,none⟩,.early 7 2 65 11 3 0),
    (⟨some 68,none,some 32,some 25,none⟩,.stop 7 2 34 10),
    (⟨some 68,none,some 30,some 25,none⟩,.stop 7 2 36 10),
    (⟨some 68,none,some 8,some 45,none⟩,.early 5 6 52 6 7 0),
    (⟨some 68,none,some 49,some 8,none⟩,.early 7 4 60 8 5 0),
    (⟨some 68,none,some 50,some 17,none⟩,.early 2 4 101 6 2 0),
    (⟨some 68,none,some 44,some 17,none⟩,.early 2 4 103 6 2 0),
    (⟨some 68,none,some 60,some 45,none⟩,.early 5 6 30 6 7 0),
    (⟨some 68,none,some 25,some 45,none⟩,.stop 5 2 20 5),
    (⟨some 68,none,some 25,some 46,none⟩,.stop 5 2 20 8),
    (⟨some 68,none,some 25,some 52,none⟩,.stop 5 2 22 8)]),
   (some 68,some 32,[
    (⟨some 68,some 32,some 25,none,none⟩,.stop 3 2 18 6)]),
   (some 68,some 43,[
    (⟨some 68,some 43,some 25,none,none⟩,.drift 3 2 0 false 17 5),
    (⟨some 68,some 43,some 22,none,none⟩,.early 3 4 12 2 5 4),
    (⟨some 68,some 43,some 32,none,none⟩,.early 3 2 29 2 2 4)]),
   (some 68,some 44,[
    (⟨some 68,some 44,none,some 25,none⟩,.stop 5 2 26 8),
    (⟨some 68,some 44,none,some 17,none⟩,.early 3 4 24 2 5 4)]),
   (some 68,some 45,[
    (⟨some 68,some 45,some 59,none,none⟩,.early 3 2 21 3 3 0),
    (⟨some 68,some 45,some 25,none,none⟩,.stop 3 2 16 6),
    (⟨some 68,some 45,some 24,none,none⟩,.early 3 2 25 3 3 0),
    (⟨some 68,some 45,some 8,none,none⟩,.drift 3 2 4 false 70 0),
    (⟨some 68,some 45,some 58,none,none⟩,.drift 3 2 4 false 60 0),
    (⟨some 68,some 45,some 60,none,none⟩,.drift 3 2 4 false 48 0)]),
   (some 68,some 46,[
    (⟨some 68,some 46,some 25,none,none⟩,.stop 3 2 16 6)]),
   (some 68,some 47,[
    (⟨some 68,some 47,some 25,none,none⟩,.drift 3 2 0 false 15 4),
    (⟨some 68,some 47,some 22,none,none⟩,.early 3 4 10 2 5 4),
    (⟨some 68,some 47,some 32,none,none⟩,.early 3 2 27 2 2 4),
    (⟨some 68,some 47,some 27,none,none⟩,.stop 3 3 30 (-10))]),
   (some 68,some 49,[
    (⟨some 68,some 49,none,some 25,none⟩,.stop 3 2 16 6),
    (⟨some 68,some 49,some 25,none,none⟩,.stop 7 2 26 5),
    (⟨some 68,some 49,none,some 8,none⟩,.drift 3 2 4 false 70 0),
    (⟨some 68,some 49,none,some 58,none⟩,.drift 3 2 4 false 60 0)]),
   (some 68,some 50,[
    (⟨some 68,some 50,none,some 25,none⟩,.stop 3 2 16 6)])]

theorem sparse04p7Ok : safe .one sparse04p7=true := by decide +kernel

def sparse04p8 : Batch :=
  [(some 68,some 50,[
    (⟨some 68,some 50,some 25,none,none⟩,.stop 7 2 26 5)]),
   (some 68,some 52,[
    (⟨some 68,some 52,some 25,none,none⟩,.stop 2 5 53 12)])]

theorem sparse04p8Ok : safe .one sparse04p8=true := by decide +kernel

def sparse04 : Batch := (((sparse04p0 ++ sparse04p1) ++ (sparse04p2 ++ sparse04p3)) ++ ((sparse04p4 ++ sparse04p5) ++ (sparse04p6 ++ (sparse04p7 ++ sparse04p8))))

theorem sparse04Ok : safe .one sparse04=true :=
  (plus (plus (plus sparse04p0Ok sparse04p1Ok) (plus sparse04p2Ok sparse04p3Ok)) (plus (plus sparse04p4Ok sparse04p5Ok) (plus sparse04p6Ok (plus sparse04p7Ok sparse04p8Ok))))

end Goldbach18.Sets66
#print axioms Goldbach18.Sets66.sparse04p0Ok
#print axioms Goldbach18.Sets66.sparse04p1Ok
#print axioms Goldbach18.Sets66.sparse04p2Ok
#print axioms Goldbach18.Sets66.sparse04p3Ok
#print axioms Goldbach18.Sets66.sparse04p4Ok
#print axioms Goldbach18.Sets66.sparse04p5Ok
#print axioms Goldbach18.Sets66.sparse04p6Ok
#print axioms Goldbach18.Sets66.sparse04p7Ok
#print axioms Goldbach18.Sets66.sparse04p8Ok
#print axioms Goldbach18.Sets66.sparse04Ok
