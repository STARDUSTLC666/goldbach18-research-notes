import Sets66
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Sets66
open Masks61 RMask64

def point07p0 : Batch :=
  [(some 64,some 32,[
    (⟨some 64,some 32,some 8,some 29,none⟩,.drift 5 2 21 false 78 0),
    (⟨some 64,some 32,some 8,some 37,none⟩,.drift 5 2 19 false 76 0),
    (⟨some 64,some 32,some 8,some 41,none⟩,.early 3 2 31 5 2 33),
    (⟨some 64,some 32,some 32,some 25,none⟩,.early 3 6 44 6 5 34),
    (⟨some 64,some 32,some 32,some 29,none⟩,.early 3 4 102 8 5 0),
    (⟨some 64,some 32,some 32,some 41,none⟩,.early 3 2 65 7 3 0),
    (⟨some 64,some 32,some 44,some 25,none⟩,.stop 7 2 63 (-4)),
    (⟨some 64,some 32,some 47,some 25,none⟩,.stop 3 2 41 (-3)),
    (⟨some 64,some 32,some 49,some 42,none⟩,.early 5 2 73 9 3 0),
    (⟨some 64,some 32,some 49,some 48,none⟩,.early 5 2 77 9 3 0),
    (⟨some 64,some 32,some 50,some 25,none⟩,.stop 7 2 57 (-4)),
    (⟨some 64,some 32,some 51,some 25,none⟩,.early 3 6 46 6 5 34),
    (⟨some 64,some 32,some 51,some 29,none⟩,.early 3 4 106 8 5 0),
    (⟨some 64,some 32,some 51,some 41,none⟩,.early 3 2 69 7 3 0),
    (⟨some 64,some 32,some 60,some 25,none⟩,.stop 7 2 69 (-2))]),
   (some 64,some 43,[
    (⟨some 64,some 43,some 44,some 25,none⟩,.early 5 2 58 5 2 0),
    (⟨some 64,some 43,some 47,some 25,none⟩,.drift 3 3 18 true 1 0),
    (⟨some 64,some 43,some 50,some 25,none⟩,.early 5 2 52 5 2 0)]),
   (some 64,some 44,[
    (⟨some 64,some 44,some 25,some 43,none⟩,.early 3 6 10 3 3 51),
    (⟨some 64,some 44,some 25,some 46,none⟩,.early 7 4 54 9 4 0),
    (⟨some 64,some 44,some 25,some 52,none⟩,.early 7 4 56 9 4 0)]),
   (some 64,some 45,[
    (⟨some 64,some 45,some 22,some 8,none⟩,.drift 2 2 19 false 157 0),
    (⟨some 64,some 45,some 22,some 25,none⟩,.stop 7 2 39 (-3)),
    (⟨some 64,some 45,some 22,some 30,none⟩,.early 5 6 60 8 7 0),
    (⟨some 64,some 45,some 22,some 41,none⟩,.stop 7 2 45 (-6)),
    (⟨some 64,some 45,some 22,some 42,none⟩,.early 5 6 52 8 7 0),
    (⟨some 64,some 45,some 22,some 48,none⟩,.early 5 6 54 8 7 0),
    (⟨some 64,some 45,some 27,some 8,none⟩,.stop 3 2 49 3),
    (⟨some 64,some 45,some 27,some 25,none⟩,.stop 3 2 38 (-3)),
    (⟨some 64,some 45,some 27,some 29,none⟩,.stop 3 2 30 (-4)),
    (⟨some 64,some 45,some 27,some 30,none⟩,.early 5 2 45 5 3 0),
    (⟨some 64,some 45,some 27,some 32,none⟩,.early 5 2 43 5 3 0),
    (⟨some 64,some 45,some 27,some 41,none⟩,.stop 3 2 49 (-4)),
    (⟨some 64,some 45,some 27,some 42,none⟩,.drift 5 2 0 false 37 6),
    (⟨some 64,some 45,some 27,some 48,none⟩,.drift 5 2 0 false 39 6),
    (⟨some 64,some 45,some 27,some 51,none⟩,.stop 3 2 44 2),
    (⟨some 64,some 45,some 44,some 25,none⟩,.stop 5 2 23 (-3)),
    (⟨some 64,some 45,some 44,some 32,none⟩,.early 5 6 64 8 7 0),
    (⟨some 64,some 45,some 47,some 8,none⟩,.early 4 3 9 3 3 40),
    (⟨some 64,some 45,some 47,some 25,none⟩,.early 3 4 43 4 4 0),
    (⟨some 64,some 45,some 47,some 58,none⟩,.early 4 3 9 3 3 30),
    (⟨some 64,some 45,some 49,some 22,none⟩,.stop 5 2 37 (-6)),
    (⟨some 64,some 45,some 50,some 25,none⟩,.stop 5 2 21 (-3)),
    (⟨some 64,some 45,some 50,some 32,none⟩,.early 5 6 62 8 7 0),
    (⟨some 64,some 45,some 51,some 8,none⟩,.early 4 3 9 3 3 42),
    (⟨some 64,some 45,some 51,some 25,none⟩,.early 7 2 43 8 2 0),
    (⟨some 64,some 45,some 51,some 58,none⟩,.early 4 3 9 3 3 32)]),
   (some 64,some 46,[
    (⟨some 64,some 46,some 7,some 20,none⟩,.early 4 3 9 3 3 30),
    (⟨some 64,some 46,some 7,some 25,none⟩,.early 2 4 0 3 3 40),
    (⟨some 64,some 46,some 8,some 25,none⟩,.stop 3 2 35 (-4)),
    (⟨some 64,some 46,some 8,some 29,none⟩,.drift 5 2 21 false 76 0),
    (⟨some 64,some 46,some 8,some 37,none⟩,.drift 5 2 19 false 74 0),
    (⟨some 64,some 46,some 8,some 41,none⟩,.drift 2 2 44 false 44 3),
    (⟨some 64,some 46,some 32,some 25,none⟩,.early 3 6 42 6 5 34),
    (⟨some 64,some 46,some 32,some 29,none⟩,.early 3 4 98 8 5 0),
    (⟨some 64,some 46,some 32,some 41,none⟩,.early 3 2 61 7 3 0),
    (⟨some 64,some 46,some 44,some 25,none⟩,.stop 7 2 61 (-4)),
    (⟨some 64,some 46,some 47,some 25,none⟩,.stop 3 2 35 (-3))])]

theorem point07p0Ok : safe .one point07p0=true := by decide +kernel

def point07p1 : Batch :=
  [(some 64,some 46,[
    (⟨some 64,some 46,some 49,some 22,none⟩,.drift 2 2 19 false 161 0),
    (⟨some 64,some 46,some 50,some 25,none⟩,.drift 5 2 0 false 39 6),
    (⟨some 64,some 46,some 60,some 25,none⟩,.stop 7 2 63 (-2))]),
   (some 64,some 47,[
    (⟨some 64,some 47,some 29,some 8,none⟩,.early 4 3 9 3 3 42),
    (⟨some 64,some 47,some 29,some 25,none⟩,.early 3 4 45 4 4 0),
    (⟨some 64,some 47,some 29,some 58,none⟩,.early 4 3 9 3 3 32),
    (⟨some 64,some 47,some 30,some 25,none⟩,.stop 5 2 30 (-4)),
    (⟨some 64,some 47,some 42,some 25,none⟩,.early 5 2 52 5 2 0),
    (⟨some 64,some 47,some 44,some 25,none⟩,.early 5 2 52 5 2 0),
    (⟨some 64,some 47,some 47,some 25,none⟩,.drift 3 3 17 true 1 0),
    (⟨some 64,some 47,some 48,some 25,none⟩,.early 5 2 58 5 2 0),
    (⟨some 64,some 47,some 50,some 25,none⟩,.early 5 2 46 5 2 0),
    (⟨some 64,some 47,some 51,some 25,none⟩,.stop 5 2 30 (-6))]),
   (some 64,some 49,[
    (⟨some 64,some 49,some 20,some 48,none⟩,.early 5 2 55 7 3 0),
    (⟨some 64,some 49,some 25,some 43,none⟩,.early 3 4 43 4 4 0),
    (⟨some 64,some 49,some 25,some 46,none⟩,.stop 5 2 38 (-3)),
    (⟨some 64,some 49,some 25,some 52,none⟩,.early 5 2 51 11 2 25)]),
   (some 64,some 50,[
    (⟨some 64,some 50,some 29,some 8,none⟩,.drift 2 2 19 false 163 0),
    (⟨some 64,some 50,some 30,some 8,none⟩,.early 5 6 54 8 7 0),
    (⟨some 64,some 50,some 41,some 8,none⟩,.early 5 2 51 7 3 0)]),
   (some 64,some 52,[
    (⟨some 64,some 52,some 8,some 41,none⟩,.drift 2 2 42 false 48 3),
    (⟨some 64,some 52,some 17,some 51,none⟩,.early 2 5 11 3 3 22),
    (⟨some 64,some 52,some 25,some 33,none⟩,.stop 3 2 41 (-3)),
    (⟨some 64,some 52,some 25,some 41,none⟩,.stop 3 2 35 (-3)),
    (⟨some 64,some 52,some 25,some 42,none⟩,.early 5 6 42 7 6 0),
    (⟨some 64,some 52,some 25,some 46,none⟩,.early 3 6 10 3 3 43),
    (⟨some 64,some 52,some 25,some 48,none⟩,.early 5 6 44 7 6 0),
    (⟨some 64,some 52,some 25,some 51,none⟩,.early 3 6 12 3 3 53),
    (⟨some 64,some 52,some 25,some 52,none⟩,.early 3 6 10 3 3 47),
    (⟨some 64,some 52,some 29,some 48,none⟩,.early 5 2 65 9 3 0),
    (⟨some 64,some 52,some 32,some 41,none⟩,.early 3 2 65 7 3 0)]),
   (some 66,some 30,[
    (⟨some 66,some 30,some 7,some 20,none⟩,.drift 5 2 10 false 68 0),
    (⟨some 66,some 30,some 8,some 29,none⟩,.early 3 2 45 5 3 0),
    (⟨some 66,some 30,some 8,some 37,none⟩,.early 3 2 43 5 3 0)]),
   (some 66,some 32,[
    (⟨some 66,some 32,some 7,some 20,none⟩,.drift 5 2 10 false 66 0),
    (⟨some 66,some 32,some 7,some 25,none⟩,.drift 3 2 0 false 39 4),
    (⟨some 66,some 32,some 8,some 25,none⟩,.stop 3 2 40 3),
    (⟨some 66,some 32,some 8,some 29,none⟩,.early 3 2 43 5 3 0),
    (⟨some 66,some 32,some 8,some 37,none⟩,.early 3 2 41 5 3 0),
    (⟨some 66,some 32,some 8,some 41,none⟩,.drift 5 2 18 false 67 1),
    (⟨some 66,some 32,some 32,some 29,none⟩,.drift 2 2 65 false 47 1),
    (⟨some 66,some 32,some 32,some 41,none⟩,.early 3 4 56 8 5 0),
    (⟨some 66,some 32,some 47,some 25,none⟩,.stop 3 2 27 5),
    (⟨some 66,some 32,some 49,some 42,none⟩,.early 3 2 41 7 3 0),
    (⟨some 66,some 32,some 49,some 48,none⟩,.early 3 2 43 7 3 0),
    (⟨some 66,some 32,some 51,some 25,none⟩,.stop 3 2 38 6),
    (⟨some 66,some 32,some 51,some 29,none⟩,.drift 2 2 65 false 51 1),
    (⟨some 66,some 32,some 51,some 41,none⟩,.early 3 4 60 8 5 0),
    (⟨some 66,some 32,some 60,some 25,none⟩,.stop 3 2 38 6)]),
   (some 66,some 43,[
    (⟨some 66,some 43,some 47,some 25,none⟩,.drift 3 2 0 false 21 5)]),
   (some 66,some 44,[
    (⟨some 66,some 44,some 17,some 43,none⟩,.early 3 4 24 2 5 4),
    (⟨some 66,some 44,some 25,some 43,none⟩,.stop 5 2 37 7)]),
   (some 66,some 45,[
    (⟨some 66,some 45,some 22,some 7,none⟩,.early 7 2 53 5 3 0),
    (⟨some 66,some 45,some 22,some 8,none⟩,.drift 7 2 0 false 60 8),
    (⟨some 66,some 45,some 22,some 17,none⟩,.drift 2 2 57 false 41 2),
    (⟨some 66,some 45,some 22,some 25,none⟩,.drift 5 2 0 false 37 6),
    (⟨some 66,some 45,some 22,some 30,none⟩,.early 5 2 51 9 3 0),
    (⟨some 66,some 45,some 22,some 41,none⟩,.drift 2 2 3 false 71 4),
    (⟨some 66,some 45,some 22,some 42,none⟩,.early 5 2 43 9 3 0),
    (⟨some 66,some 45,some 22,some 48,none⟩,.early 5 2 45 9 3 0),
    (⟨some 66,some 45,some 27,some 7,none⟩,.stop 3 2 42 2),
    (⟨some 66,some 45,some 27,some 8,none⟩,.drift 3 2 0 false 28 4),
    (⟨some 66,some 45,some 27,some 25,none⟩,.stop 3 2 30 4)])]

theorem point07p1Ok : safe .one point07p1=true := by decide +kernel

def point07p2 : Batch :=
  [(some 66,some 45,[
    (⟨some 66,some 45,some 27,some 29,none⟩,.drift 2 2 3 false 106 4),
    (⟨some 66,some 45,some 27,some 30,none⟩,.early 5 6 26 7 6 0),
    (⟨some 66,some 45,some 27,some 32,none⟩,.early 5 6 24 7 6 0),
    (⟨some 66,some 45,some 27,some 41,none⟩,.stop 3 2 32 4),
    (⟨some 66,some 45,some 27,some 42,none⟩,.early 5 6 18 7 6 0),
    (⟨some 66,some 45,some 27,some 45,none⟩,.drift 3 2 0 false 21 4),
    (⟨some 66,some 45,some 27,some 48,none⟩,.early 5 6 20 7 6 0),
    (⟨some 66,some 45,some 27,some 51,none⟩,.drift 3 2 0 false 23 4),
    (⟨some 66,some 45,some 44,some 7,none⟩,.stop 3 2 57 3),
    (⟨some 66,some 45,some 44,some 32,none⟩,.early 5 2 55 9 3 0),
    (⟨some 66,some 45,some 47,some 8,none⟩,.drift 5 2 44 false 74 1),
    (⟨some 66,some 45,some 47,some 25,none⟩,.stop 3 2 25 5),
    (⟨some 66,some 45,some 47,some 58,none⟩,.drift 5 2 32 false 64 1),
    (⟨some 66,some 45,some 49,some 22,none⟩,.drift 2 2 8 false 111 1),
    (⟨some 66,some 45,some 50,some 7,none⟩,.stop 3 2 55 3),
    (⟨some 66,some 45,some 50,some 32,none⟩,.early 5 2 53 9 3 0),
    (⟨some 66,some 45,some 51,some 8,none⟩,.early 7 4 68 8 5 0),
    (⟨some 66,some 45,some 51,some 25,none⟩,.stop 3 2 27 5),
    (⟨some 66,some 45,some 51,some 58,none⟩,.early 7 4 58 8 5 0)]),
   (some 66,some 46,[
    (⟨some 66,some 46,some 7,some 20,none⟩,.drift 5 2 10 false 64 0),
    (⟨some 66,some 46,some 7,some 25,none⟩,.drift 3 2 0 false 35 4),
    (⟨some 66,some 46,some 8,some 25,none⟩,.stop 3 2 36 3),
    (⟨some 66,some 46,some 8,some 29,none⟩,.early 3 2 41 5 3 0),
    (⟨some 66,some 46,some 8,some 37,none⟩,.early 3 2 39 5 3 0),
    (⟨some 66,some 46,some 8,some 41,none⟩,.drift 5 2 16 false 63 3),
    (⟨some 66,some 46,some 32,some 29,none⟩,.drift 2 2 65 false 43 1),
    (⟨some 66,some 46,some 32,some 41,none⟩,.early 3 4 52 8 5 0),
    (⟨some 66,some 46,some 47,some 25,none⟩,.stop 3 2 25 5),
    (⟨some 66,some 46,some 49,some 22,none⟩,.early 3 2 35 7 3 0),
    (⟨some 66,some 46,some 60,some 25,none⟩,.stop 3 2 34 6)]),
   (some 66,some 47,[
    (⟨some 66,some 47,some 29,some 8,none⟩,.drift 5 2 42 false 76 1),
    (⟨some 66,some 47,some 29,some 25,none⟩,.stop 3 2 27 5),
    (⟨some 66,some 47,some 29,some 58,none⟩,.drift 5 2 30 false 66 1),
    (⟨some 66,some 47,some 42,some 17,none⟩,.drift 3 2 0 false 28 4),
    (⟨some 66,some 47,some 42,some 25,none⟩,.stop 7 2 33 9),
    (⟨some 66,some 47,some 47,some 25,none⟩,.drift 3 2 0 false 19 5),
    (⟨some 66,some 47,some 48,some 17,none⟩,.drift 3 2 0 false 30 5),
    (⟨some 66,some 47,some 48,some 25,none⟩,.stop 7 2 35 9),
    (⟨some 66,some 47,some 51,some 25,none⟩,.drift 3 2 0 false 21 5)]),
   (some 66,some 49,[
    (⟨some 66,some 49,some 20,some 48,none⟩,.early 5 6 46 8 7 0),
    (⟨some 66,some 49,some 27,some 45,none⟩,.drift 3 2 0 false 40 4)]),
   (some 66,some 50,[
    (⟨some 66,some 50,some 27,some 45,none⟩,.drift 5 2 0 false 39 6),
    (⟨some 66,some 50,some 29,some 8,none⟩,.early 5 2 60 10 3 0),
    (⟨some 66,some 50,some 30,some 8,none⟩,.early 5 2 47 9 3 0),
    (⟨some 66,some 50,some 41,some 8,none⟩,.early 5 6 44 8 7 0)]),
   (some 66,some 52,[
    (⟨some 66,some 52,some 8,some 41,none⟩,.drift 5 2 14 false 67 3),
    (⟨some 66,some 52,some 17,some 51,none⟩,.early 3 4 26 2 5 4),
    (⟨some 66,some 52,some 29,some 48,none⟩,.early 5 2 56 10 3 0),
    (⟨some 66,some 52,some 32,some 41,none⟩,.early 3 4 56 8 5 0)]),
   (some 68,some 30,[
    (⟨some 68,some 30,some 7,some 20,none⟩,.drift 5 2 10 false 66 0),
    (⟨some 68,some 30,some 8,some 29,none⟩,.early 3 2 43 5 3 0),
    (⟨some 68,some 30,some 8,some 37,none⟩,.early 3 2 41 5 3 0)]),
   (some 68,some 32,[
    (⟨some 68,some 32,some 7,some 20,none⟩,.drift 5 2 10 false 64 0),
    (⟨some 68,some 32,some 7,some 25,none⟩,.drift 3 2 0 false 37 4),
    (⟨some 68,some 32,some 8,some 25,none⟩,.stop 3 2 33 4),
    (⟨some 68,some 32,some 8,some 29,none⟩,.early 3 2 41 5 3 0),
    (⟨some 68,some 32,some 8,some 37,none⟩,.early 3 2 39 5 3 0),
    (⟨some 68,some 32,some 8,some 41,none⟩,.drift 5 2 18 false 65 1),
    (⟨some 68,some 32,some 32,some 29,none⟩,.drift 2 2 63 false 45 1),
    (⟨some 68,some 32,some 32,some 41,none⟩,.early 3 4 54 8 5 0),
    (⟨some 68,some 32,some 47,some 25,none⟩,.stop 3 2 20 6),
    (⟨some 68,some 32,some 49,some 42,none⟩,.early 3 2 39 7 3 0),
    (⟨some 68,some 32,some 49,some 48,none⟩,.early 3 2 41 7 3 0),
    (⟨some 68,some 32,some 51,some 25,none⟩,.stop 3 2 31 7),
    (⟨some 68,some 32,some 51,some 29,none⟩,.drift 2 2 63 false 49 1),
    (⟨some 68,some 32,some 51,some 41,none⟩,.early 3 4 58 8 5 0),
    (⟨some 68,some 32,some 60,some 25,none⟩,.stop 3 2 31 7)]),
   (some 68,some 43,[
    (⟨some 68,some 43,some 47,some 25,none⟩,.drift 3 2 0 false 19 5)]),
   (some 68,some 44,[
    (⟨some 68,some 44,some 17,some 43,none⟩,.early 3 4 26 2 5 4)])]

theorem point07p2Ok : safe .one point07p2=true := by decide +kernel

def point07p3 : Batch :=
  [(some 68,some 44,[
    (⟨some 68,some 44,some 25,some 43,none⟩,.stop 5 2 30 8)]),
   (some 68,some 45,[
    (⟨some 68,some 45,some 22,some 7,none⟩,.early 7 2 51 5 3 0),
    (⟨some 68,some 45,some 22,some 8,none⟩,.drift 7 2 0 false 58 8),
    (⟨some 68,some 45,some 22,some 17,none⟩,.drift 5 2 0 false 39 6),
    (⟨some 68,some 45,some 22,some 25,none⟩,.drift 5 2 0 false 35 6),
    (⟨some 68,some 45,some 22,some 30,none⟩,.early 5 2 49 9 3 0),
    (⟨some 68,some 45,some 22,some 41,none⟩,.drift 2 2 3 false 69 4),
    (⟨some 68,some 45,some 22,some 42,none⟩,.early 5 2 41 9 3 0),
    (⟨some 68,some 45,some 22,some 48,none⟩,.early 5 2 43 9 3 0),
    (⟨some 68,some 45,some 27,some 7,none⟩,.stop 3 2 40 2),
    (⟨some 68,some 45,some 27,some 8,none⟩,.drift 5 2 0 false 36 6),
    (⟨some 68,some 45,some 27,some 25,none⟩,.stop 3 2 23 5),
    (⟨some 68,some 45,some 27,some 29,none⟩,.stop 3 2 26 2),
    (⟨some 68,some 45,some 27,some 30,none⟩,.stop 3 2 26 6),
    (⟨some 68,some 45,some 27,some 32,none⟩,.drift 3 2 0 false 36 4),
    (⟨some 68,some 45,some 27,some 41,none⟩,.stop 3 2 25 5),
    (⟨some 68,some 45,some 27,some 42,none⟩,.drift 3 2 0 false 30 4),
    (⟨some 68,some 45,some 27,some 48,none⟩,.drift 3 2 0 false 32 4),
    (⟨some 68,some 45,some 27,some 51,none⟩,.early 5 6 52 6 7 0),
    (⟨some 68,some 45,some 44,some 7,none⟩,.stop 3 2 55 3),
    (⟨some 68,some 45,some 44,some 32,none⟩,.early 5 2 53 9 3 0),
    (⟨some 68,some 45,some 47,some 8,none⟩,.drift 5 2 44 false 72 1),
    (⟨some 68,some 45,some 47,some 25,none⟩,.stop 3 2 18 6),
    (⟨some 68,some 45,some 47,some 58,none⟩,.drift 5 2 32 false 62 1),
    (⟨some 68,some 45,some 49,some 22,none⟩,.drift 2 2 6 false 107 1),
    (⟨some 68,some 45,some 50,some 7,none⟩,.stop 3 2 53 3),
    (⟨some 68,some 45,some 50,some 32,none⟩,.early 5 2 51 9 3 0),
    (⟨some 68,some 45,some 51,some 8,none⟩,.early 7 4 66 8 5 0),
    (⟨some 68,some 45,some 51,some 25,none⟩,.stop 3 2 20 6),
    (⟨some 68,some 45,some 51,some 58,none⟩,.early 7 4 56 8 5 0)]),
   (some 68,some 46,[
    (⟨some 68,some 46,some 7,some 20,none⟩,.drift 5 2 10 false 62 0),
    (⟨some 68,some 46,some 7,some 25,none⟩,.drift 3 2 0 false 33 4),
    (⟨some 68,some 46,some 8,some 25,none⟩,.stop 3 2 29 4),
    (⟨some 68,some 46,some 8,some 29,none⟩,.early 3 2 39 5 3 0),
    (⟨some 68,some 46,some 8,some 37,none⟩,.early 3 2 37 5 3 0),
    (⟨some 68,some 46,some 8,some 41,none⟩,.drift 5 2 16 false 61 3),
    (⟨some 68,some 46,some 32,some 29,none⟩,.drift 2 2 63 false 41 1),
    (⟨some 68,some 46,some 32,some 41,none⟩,.early 3 4 50 8 5 0),
    (⟨some 68,some 46,some 47,some 25,none⟩,.stop 3 2 18 6),
    (⟨some 68,some 46,some 49,some 22,none⟩,.early 3 2 33 7 3 0),
    (⟨some 68,some 46,some 60,some 25,none⟩,.stop 3 2 27 7)]),
   (some 68,some 47,[
    (⟨some 68,some 47,some 29,some 8,none⟩,.drift 5 2 42 false 74 1),
    (⟨some 68,some 47,some 29,some 25,none⟩,.stop 3 2 20 6),
    (⟨some 68,some 47,some 29,some 58,none⟩,.drift 5 2 30 false 64 1),
    (⟨some 68,some 47,some 42,some 17,none⟩,.drift 3 2 0 false 26 4),
    (⟨some 68,some 47,some 42,some 25,none⟩,.stop 7 2 26 10),
    (⟨some 68,some 47,some 47,some 25,none⟩,.drift 3 2 0 false 17 5),
    (⟨some 68,some 47,some 48,some 17,none⟩,.drift 3 2 0 false 28 5),
    (⟨some 68,some 47,some 48,some 25,none⟩,.stop 7 2 28 10),
    (⟨some 68,some 47,some 51,some 25,none⟩,.drift 3 2 0 false 19 5)]),
   (some 68,some 49,[
    (⟨some 68,some 49,some 20,some 48,none⟩,.early 5 6 44 8 7 0)]),
   (some 68,some 50,[
    (⟨some 68,some 50,some 29,some 8,none⟩,.early 5 2 56 10 3 0),
    (⟨some 68,some 50,some 30,some 8,none⟩,.early 5 2 45 9 3 0),
    (⟨some 68,some 50,some 41,some 8,none⟩,.early 5 6 42 8 7 0)]),
   (some 68,some 52,[
    (⟨some 68,some 52,some 8,some 41,none⟩,.drift 5 2 14 false 65 3),
    (⟨some 68,some 52,some 17,some 51,none⟩,.early 3 4 28 2 5 4),
    (⟨some 68,some 52,some 29,some 48,none⟩,.early 5 2 54 10 3 0),
    (⟨some 68,some 52,some 32,some 41,none⟩,.early 3 4 54 8 5 0)])]

theorem point07p3Ok : safe .one point07p3=true := by decide +kernel

def point07 : Batch := ((point07p0 ++ point07p1) ++ (point07p2 ++ point07p3))

theorem point07Ok : safe .one point07=true :=
  (plus (plus point07p0Ok point07p1Ok) (plus point07p2Ok point07p3Ok))

end Goldbach18.Sets66
#print axioms Goldbach18.Sets66.point07p0Ok
#print axioms Goldbach18.Sets66.point07p1Ok
#print axioms Goldbach18.Sets66.point07p2Ok
#print axioms Goldbach18.Sets66.point07p3Ok
#print axioms Goldbach18.Sets66.point07Ok
