import BraidPair
/-! A second use of the single programmable slot, from blank A.
This time the first segment containing right failures on an even row
starts at (30,14). Trial intervals are checked by the divisor theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 12000
namespace TM17.Braid.Switch
open Split (trialCost)
def alt : Wiring := some (true,true,3)
local notation "M" => table alt

theorem extendPath {x y : Tape 17} {a b n : ℕ}
    (h : run M (blank 0) a=some (view x)) (g : Go M b x y) (e : n=a+b) :
    run M (blank 0) n=some (view y) := by
  rw [e,run_add,h]
  exact iterate_sound g

theorem skip (e t a n : ℕ) (l r : Bits)
    (h : a+1 ∣ e+t+2 ∧ a≤e ∧ (∀ k : Fin (e+2), a+1<k.val → ¬ k.val ∣ e+t+2)
      ∧ trialCost e t=n) :
    Go M n (TwigColor.trial code labels e t l r) (gate (e+t+2) a l r) := by
  obtain ⟨b,⟨dvd,le,maximal⟩,g⟩ := TwigColor.bounded (rules alt) e t (e+t+2) rfl l r
  have eq : a=b := by
    rcases Nat.lt_trichotomy a b with less|same|greater
    · exact (h.2.2.1 ⟨b+1,by omega⟩ (show a+1<b+1 by omega) dvd).elim
    · exact same
    · exact (maximal (a+1) (by omega) (by have := h.2.1;omega) h.1).elim
  subst b
  exact g.time h.2.2.2


def origin : Tape 17 := ⟨0,[false,false],false,zero 48 []⟩
theorem beginning : run M (blank 0) 0=some (view origin) := by
  change some _=_
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | ofNat j => cases j with
    | zero => rfl
    | succ j => exact (allZero_zero 48 allZero_nil j).symm
  | negSucc j => exact (allZero_zero 2 allZero_nil j).symm

def c1164 : Tape 17 := TwigColor.trial code labels 5 0 (one 3 (zero 2 [])) (zero 36 [])
theorem e1164 : Go M 1164 origin c1164 := by
  unfold Go
  decide +kernel

def c1470 : Tape 17 := gate (5+0+2) 0 (one 3 (zero 2 [])) (zero 36 [])
theorem e1470 : Go M 306 c1164 c1470 :=
  skip 5 0 0 306 (one 3 (zero 2 [])) (zero 36 []) (by decide +kernel)

def c1533 : Tape 17 := TwigColor.trial code labels 8 0 (zero 1 []) (one 2 (zero 35 []))
theorem e1533 : Go M 63 c1470 c1533 := by
  unfold Go
  decide +kernel

def c1809 : Tape 17 := gate (8+0+2) 4 (zero 1 []) (one 2 (zero 35 []))
theorem e1809 : Go M 276 c1533 c1809 :=
  skip 8 0 4 276 (zero 1 []) (one 2 (zero 35 [])) (by decide +kernel)

def c1842 : Tape 17 := TwigColor.trial code labels 7 0 (zero 1 []) (one 3 (zero 35 []))
theorem e1842 : Go M 33 c1809 c1842 := by
  unfold Go
  decide +kernel

def c2192 : Tape 17 := gate (7+0+2) 2 (zero 1 []) (one 3 (zero 35 []))
theorem e2192 : Go M 350 c1842 c2192 :=
  skip 7 0 2 350 (zero 1 []) (one 3 (zero 35 [])) (by decide +kernel)

def c2406 : Tape 17 := TwigColor.trial code labels 5 0 (zero 1 []) (one 5 (zero 35 []))
theorem e2406 : Go M 214 c2192 c2406 := by
  unfold Go
  decide +kernel

def c2712 : Tape 17 := gate (5+0+2) 0 (zero 1 []) (one 5 (zero 35 []))
theorem e2712 : Go M 306 c2406 c2712 :=
  skip 5 0 0 306 (zero 1 []) (one 5 (zero 35 [])) (by decide +kernel)

def c3412 : Tape 17 := TwigColor.trial code labels 7 0 (one 3 (zero 2 [])) (zero 34 [])
theorem e3412 : Go M 700 c2712 c3412 := by
  unfold Go
  decide +kernel

def c3762 : Tape 17 := gate (7+0+2) 2 (one 3 (zero 2 [])) (zero 34 [])
theorem e3762 : Go M 350 c3412 c3762 :=
  skip 7 0 2 350 (one 3 (zero 2 [])) (zero 34 []) (by decide +kernel)

def c3834 : Tape 17 := TwigColor.trial code labels 11 0 (zero 1 []) (zero 34 [])
theorem e3834 : Go M 72 c3762 c3834 := by
  unfold Go
  decide +kernel

def c5470 : Tape 17 := gate (11+0+2) 0 (zero 1 []) (zero 34 [])
theorem e5470 : Go M 1636 c3834 c5470 :=
  skip 11 0 0 1636 (zero 1 []) (zero 34 []) (by decide +kernel)

def c5504 : Tape 17 := TwigColor.trial code labels 11 0 (zero 1 []) (one 1 (zero 33 []))
theorem e5504 : Go M 34 c5470 c5504 := by
  unfold Go
  decide +kernel

def c7140 : Tape 17 := gate (11+0+2) 0 (zero 1 []) (one 1 (zero 33 []))
theorem e7140 : Go M 1636 c5504 c7140 :=
  skip 11 0 0 1636 (zero 1 []) (one 1 (zero 33 [])) (by decide +kernel)

theorem g7140 : Go M 7140 origin c7140 :=
  (((((((((((((e1164.plus e1470).plus e1533).plus e1809).plus e1842).plus e2192).plus e2406).plus e2712).plus e3412).plus e3762).plus e3834).plus e5470).plus e5504).plus e7140).time (by decide +kernel)
theorem p7140 : run M (blank 0) 7140=some (view c7140) :=
  extendPath beginning g7140 (by decide)

def c7529 : Tape 17 := TwigColor.trial code labels 14 0 (zero 1 []) (one 1 (zero 30 []))
theorem e7529 : Go M 389 c7140 c7529 := by
  unfold Go
  decide +kernel

def c8482 : Tape 17 := gate (14+0+2) 7 (zero 1 []) (one 1 (zero 30 []))
theorem e8482 : Go M 953 c7529 c8482 :=
  skip 14 0 7 953 (zero 1 []) (one 1 (zero 30 [])) (by decide +kernel)

def c8530 : Tape 17 := TwigColor.trial code labels 13 0 (zero 1 []) (one 2 (zero 30 []))
theorem e8530 : Go M 48 c8482 c8530 := by
  unfold Go
  decide +kernel

def c9842 : Tape 17 := gate (13+0+2) 4 (zero 1 []) (one 2 (zero 30 []))
theorem e9842 : Go M 1312 c8530 c9842 :=
  skip 13 0 4 1312 (zero 1 []) (one 2 (zero 30 [])) (by decide +kernel)

def c9853 : Tape 17 := pair 14 2 [] (zero 28 [])
theorem e9853 : Go M 11 c9842 c9853 := by
  unfold Go
  decide +kernel

theorem g9853 : Go M 2713 c7140 c9853 :=
  ((((e7529.plus e8482).plus e8530).plus e9842).plus e9853).time (by decide +kernel)
theorem p9853 : run M (blank 0) 9853=some (view c9853) :=
  extendPath p7140 g9853 (by decide)

def c9885 : Tape 17 := TwigColor.trial code labels 12 0 (zero 1 []) (one 3 (zero 30 []))
theorem e9885 : Go M 32 c9853 c9885 := by
  unfold Go
  decide +kernel

def c10551 : Tape 17 := gate (12+0+2) 6 (zero 1 []) (one 3 (zero 30 []))
theorem e10551 : Go M 666 c9885 c10551 :=
  skip 12 0 6 666 (zero 1 []) (one 3 (zero 30 [])) (by decide +kernel)

def c10564 : Tape 17 := pair 13 3 [] (zero 28 [])
theorem e10564 : Go M 13 c10551 c10564 := by
  unfold Go
  decide +kernel

theorem g10564 : Go M 711 c9853 c10564 :=
  ((e9885.plus e10551).plus e10564).time (by decide +kernel)
theorem p10564 : run M (blank 0) 10564=some (view c10564) :=
  extendPath p9853 g10564 (by decide)

def c10594 : Tape 17 := TwigColor.trial code labels 11 0 (zero 1 []) (one 4 (zero 30 []))
theorem e10594 : Go M 30 c10564 c10594 := by
  unfold Go
  decide +kernel

def c12230 : Tape 17 := gate (11+0+2) 0 (zero 1 []) (one 4 (zero 30 []))
theorem e12230 : Go M 1636 c10594 c12230 :=
  skip 11 0 0 1636 (zero 1 []) (one 4 (zero 30 [])) (by decide +kernel)

def c12267 : Tape 17 := tag 13 3 [] (zero 28 [])
theorem e12267 : Go M 37 c12230 c12267 := by
  unfold Go
  decide +kernel

theorem g12267 : Go M 1703 c10564 c12267 :=
  ((e10594.plus e12230).plus e12267).time (by decide +kernel)
theorem p12267 : run M (blank 0) 12267=some (view c12267) :=
  extendPath p10564 g12267 (by decide)

def c12305 : Tape 17 := TwigColor.trial code labels 10 0 (zero 1 []) (one 5 (zero 1 (one 1 (zero 28 []))))
theorem e12305 : Go M 38 c12267 c12305 := by
  unfold Go
  decide +kernel

def c12748 : Tape 17 := gate (10+0+2) 5 (zero 1 []) (one 5 (zero 1 (one 1 (zero 28 []))))
theorem e12748 : Go M 443 c12305 c12748 :=
  skip 10 0 5 443 (zero 1 []) (one 5 (zero 1 (one 1 (zero 28 [])))) (by decide +kernel)

def c12786 : Tape 17 := TwigColor.trial code labels 9 0 (zero 1 []) (one 6 (zero 1 (one 1 (zero 28 []))))
theorem e12786 : Go M 38 c12748 c12786 := by
  unfold Go
  decide +kernel

def c13820 : Tape 17 := gate (9+0+2) 0 (zero 1 []) (one 6 (zero 1 (one 1 (zero 28 []))))
theorem e13820 : Go M 1034 c12786 c13820 :=
  skip 9 0 0 1034 (zero 1 []) (one 6 (zero 1 (one 1 (zero 28 [])))) (by decide +kernel)

def c14093 : Tape 17 := TwigColor.trial code labels 8 0 (zero 1 []) (one 10 (zero 1 (one 1 (zero 25 []))))
theorem e14093 : Go M 273 c13820 c14093 := by
  unfold Go
  decide +kernel

def c14369 : Tape 17 := gate (8+0+2) 4 (zero 1 []) (one 10 (zero 1 (one 1 (zero 25 []))))
theorem e14369 : Go M 276 c14093 c14369 :=
  skip 8 0 4 276 (zero 1 []) (one 10 (zero 1 (one 1 (zero 25 [])))) (by decide +kernel)

def c14402 : Tape 17 := TwigColor.trial code labels 7 0 (zero 1 []) (one 11 (zero 1 (one 1 (zero 25 []))))
theorem e14402 : Go M 33 c14369 c14402 := by
  unfold Go
  decide +kernel

def c14752 : Tape 17 := gate (7+0+2) 2 (zero 1 []) (one 11 (zero 1 (one 1 (zero 25 []))))
theorem e14752 : Go M 350 c14402 c14752 :=
  skip 7 0 2 350 (zero 1 []) (one 11 (zero 1 (one 1 (zero 25 [])))) (by decide +kernel)

def c14966 : Tape 17 := TwigColor.trial code labels 5 0 (zero 1 []) (one 13 (zero 1 (one 1 (zero 25 []))))
theorem e14966 : Go M 214 c14752 c14966 := by
  unfold Go
  decide +kernel

def c15272 : Tape 17 := gate (5+0+2) 0 (zero 1 []) (one 13 (zero 1 (one 1 (zero 25 []))))
theorem e15272 : Go M 306 c14966 c15272 :=
  skip 5 0 0 306 (zero 1 []) (one 13 (zero 1 (one 1 (zero 25 [])))) (by decide +kernel)

def c15286 : Tape 17 := TwigColor.trial code labels 10 0 (one 8 (zero 2 [])) (one 1 (zero 25 []))
theorem e15286 : Go M 14 c15272 c15286 := by
  unfold Go
  decide +kernel

def c15729 : Tape 17 := gate (10+0+2) 5 (one 8 (zero 2 [])) (one 1 (zero 25 []))
theorem e15729 : Go M 443 c15286 c15729 :=
  skip 10 0 5 443 (one 8 (zero 2 [])) (one 1 (zero 25 [])) (by decide +kernel)

def c16013 : Tape 17 := TwigColor.trial code labels 11 0 (one 6 (zero 2 [])) (one 2 (zero 25 []))
theorem e16013 : Go M 284 c15729 c16013 := by
  unfold Go
  decide +kernel

theorem g16013 : Go M 3746 c12267 c16013 :=
  ((((((((((((e12305.plus e12748).plus e12786).plus e13820).plus e14093).plus e14369).plus e14402).plus e14752).plus e14966).plus e15272).plus e15286).plus e15729).plus e16013).time (by decide +kernel)
theorem p16013 : run M (blank 0) 16013=some (view c16013) :=
  extendPath p12267 g16013 (by decide)

def c17649 : Tape 17 := gate (11+0+2) 0 (one 6 (zero 2 [])) (one 2 (zero 25 []))
theorem e17649 : Go M 1636 c16013 c17649 :=
  skip 11 0 0 1636 (one 6 (zero 2 [])) (one 2 (zero 25 [])) (by decide +kernel)

def c17788 : Tape 17 := TwigColor.trial code labels 12 0 (one 4 (zero 2 [])) (one 4 (zero 1 (one 1 (zero 22 []))))
theorem e17788 : Go M 139 c17649 c17788 := by
  unfold Go
  decide +kernel

def c18454 : Tape 17 := gate (12+0+2) 6 (one 4 (zero 2 [])) (one 4 (zero 1 (one 1 (zero 22 []))))
theorem e18454 : Go M 666 c17788 c18454 :=
  skip 12 0 6 666 (one 4 (zero 2 [])) (one 4 (zero 1 (one 1 (zero 22 [])))) (by decide +kernel)

def c18517 : Tape 17 := TwigColor.trial code labels 12 0 (one 3 (zero 2 [])) (one 5 (zero 1 (one 1 (zero 22 []))))
theorem e18517 : Go M 63 c18454 c18517 := by
  unfold Go
  decide +kernel

def c19183 : Tape 17 := gate (12+0+2) 6 (one 3 (zero 2 [])) (one 5 (zero 1 (one 1 (zero 22 []))))
theorem e19183 : Go M 666 c18517 c19183 :=
  skip 12 0 6 666 (one 3 (zero 2 [])) (one 5 (zero 1 (one 1 (zero 22 [])))) (by decide +kernel)

def c19279 : Tape 17 := TwigColor.trial code labels 14 0 (zero 1 []) (one 7 (zero 1 (one 1 (zero 22 []))))
theorem e19279 : Go M 96 c19183 c19279 := by
  unfold Go
  decide +kernel

def c20232 : Tape 17 := gate (14+0+2) 7 (zero 1 []) (one 7 (zero 1 (one 1 (zero 22 []))))
theorem e20232 : Go M 953 c19279 c20232 :=
  skip 14 0 7 953 (zero 1 []) (one 7 (zero 1 (one 1 (zero 22 [])))) (by decide +kernel)

def c20280 : Tape 17 := TwigColor.trial code labels 13 0 (zero 1 []) (one 8 (zero 1 (one 1 (zero 22 []))))
theorem e20280 : Go M 48 c20232 c20280 := by
  unfold Go
  decide +kernel

def c21592 : Tape 17 := gate (13+0+2) 4 (zero 1 []) (one 8 (zero 1 (one 1 (zero 22 []))))
theorem e21592 : Go M 1312 c20280 c21592 :=
  skip 13 0 4 1312 (zero 1 []) (one 8 (zero 1 (one 1 (zero 22 [])))) (by decide +kernel)

def c21635 : Tape 17 := TwigColor.trial code labels 12 0 (zero 1 []) (one 9 (zero 1 (one 1 (zero 22 []))))
theorem e21635 : Go M 43 c21592 c21635 := by
  unfold Go
  decide +kernel

def c22301 : Tape 17 := gate (12+0+2) 6 (zero 1 []) (one 9 (zero 1 (one 1 (zero 22 []))))
theorem e22301 : Go M 666 c21635 c22301 :=
  skip 12 0 6 666 (zero 1 []) (one 9 (zero 1 (one 1 (zero 22 [])))) (by decide +kernel)

def c22344 : Tape 17 := TwigColor.trial code labels 11 0 (zero 1 []) (one 10 (zero 1 (one 1 (zero 22 []))))
theorem e22344 : Go M 43 c22301 c22344 := by
  unfold Go
  decide +kernel

def c23980 : Tape 17 := gate (11+0+2) 0 (zero 1 []) (one 10 (zero 1 (one 1 (zero 22 []))))
theorem e23980 : Go M 1636 c22344 c23980 :=
  skip 11 0 0 1636 (zero 1 []) (one 10 (zero 1 (one 1 (zero 22 [])))) (by decide +kernel)

theorem g23980 : Go M 7967 c16013 c23980 :=
  ((((((((((((e17649.plus e17788).plus e18454).plus e18517).plus e19183).plus e19279).plus e20232).plus e20280).plus e21592).plus e21635).plus e22301).plus e22344).plus e23980).time (by decide +kernel)
theorem p23980 : run M (blank 0) 23980=some (view c23980) :=
  extendPath p16013 g23980 (by decide)

def c23991 : Tape 17 := TwigColor.trial code labels 7 0 (one 14 (zero 2 [])) (one 1 (zero 22 []))
theorem e23991 : Go M 11 c23980 c23991 := by
  unfold Go
  decide +kernel

def c24341 : Tape 17 := gate (7+0+2) 2 (one 14 (zero 2 [])) (one 1 (zero 22 []))
theorem e24341 : Go M 350 c23991 c24341 :=
  skip 7 0 2 350 (one 14 (zero 2 [])) (one 1 (zero 22 [])) (by decide +kernel)

def c24391 : Tape 17 := TwigColor.trial code labels 10 0 (zero 1 []) (one 10 (zero 1 (one 2 (zero 22 []))))
theorem e24391 : Go M 50 c24341 c24391 := by
  unfold Go
  decide +kernel

def c24834 : Tape 17 := gate (10+0+2) 5 (zero 1 []) (one 10 (zero 1 (one 2 (zero 22 []))))
theorem e24834 : Go M 443 c24391 c24834 :=
  skip 10 0 5 443 (zero 1 []) (one 10 (zero 1 (one 2 (zero 22 [])))) (by decide +kernel)

def c24872 : Tape 17 := TwigColor.trial code labels 9 0 (zero 1 []) (one 11 (zero 1 (one 2 (zero 22 []))))
theorem e24872 : Go M 38 c24834 c24872 := by
  unfold Go
  decide +kernel

def c25906 : Tape 17 := gate (9+0+2) 0 (zero 1 []) (one 11 (zero 1 (one 2 (zero 22 []))))
theorem e25906 : Go M 1034 c24872 c25906 :=
  skip 9 0 0 1034 (zero 1 []) (one 11 (zero 1 (one 2 (zero 22 [])))) (by decide +kernel)

def c25918 : Tape 17 := TwigColor.trial code labels 8 0 (one 12 (zero 2 [])) (one 2 (zero 22 []))
theorem e25918 : Go M 12 c25906 c25918 := by
  unfold Go
  decide +kernel

def c26194 : Tape 17 := gate (8+0+2) 4 (one 12 (zero 2 [])) (one 2 (zero 22 []))
theorem e26194 : Go M 276 c25918 c26194 :=
  skip 8 0 4 276 (one 12 (zero 2 [])) (one 2 (zero 22 [])) (by decide +kernel)

def c26243 : Tape 17 := TwigColor.trial code labels 8 0 (zero 1 []) (one 11 (zero 1 (one 3 (zero 22 []))))
theorem e26243 : Go M 49 c26194 c26243 := by
  unfold Go
  decide +kernel

def c26519 : Tape 17 := gate (8+0+2) 4 (zero 1 []) (one 11 (zero 1 (one 3 (zero 22 []))))
theorem e26519 : Go M 276 c26243 c26519 :=
  skip 8 0 4 276 (zero 1 []) (one 11 (zero 1 (one 3 (zero 22 [])))) (by decide +kernel)

def c26552 : Tape 17 := TwigColor.trial code labels 7 0 (zero 1 []) (one 12 (zero 1 (one 3 (zero 22 []))))
theorem e26552 : Go M 33 c26519 c26552 := by
  unfold Go
  decide +kernel

def c26902 : Tape 17 := gate (7+0+2) 2 (zero 1 []) (one 12 (zero 1 (one 3 (zero 22 []))))
theorem e26902 : Go M 350 c26552 c26902 :=
  skip 7 0 2 350 (zero 1 []) (one 12 (zero 1 (one 3 (zero 22 [])))) (by decide +kernel)

def c27116 : Tape 17 := TwigColor.trial code labels 5 0 (zero 1 []) (one 14 (zero 1 (one 3 (zero 22 []))))
theorem e27116 : Go M 214 c26902 c27116 := by
  unfold Go
  decide +kernel

theorem g27116 : Go M 3136 c23980 c27116 :=
  ((((((((((((e23991.plus e24341).plus e24391).plus e24834).plus e24872).plus e25906).plus e25918).plus e26194).plus e26243).plus e26519).plus e26552).plus e26902).plus e27116).time (by decide +kernel)
theorem p27116 : run M (blank 0) 27116=some (view c27116) :=
  extendPath p23980 g27116 (by decide)

def c27422 : Tape 17 := gate (5+0+2) 0 (zero 1 []) (one 14 (zero 1 (one 3 (zero 22 []))))
theorem e27422 : Go M 306 c27116 c27422 :=
  skip 5 0 0 306 (zero 1 []) (one 14 (zero 1 (one 3 (zero 22 [])))) (by decide +kernel)

def c27437 : Tape 17 := TwigColor.trial code labels 11 0 (one 8 (zero 2 [])) (one 3 (zero 22 []))
theorem e27437 : Go M 15 c27422 c27437 := by
  unfold Go
  decide +kernel

def c29073 : Tape 17 := gate (11+0+2) 0 (one 8 (zero 2 [])) (one 3 (zero 22 []))
theorem e29073 : Go M 1636 c27437 c29073 :=
  skip 11 0 0 1636 (one 8 (zero 2 [])) (one 3 (zero 22 [])) (by decide +kernel)

def c29370 : Tape 17 := TwigColor.trial code labels 12 0 (one 6 (zero 2 [])) (one 4 (zero 1 (one 1 (zero 20 []))))
theorem e29370 : Go M 297 c29073 c29370 := by
  unfold Go
  decide +kernel

def c30036 : Tape 17 := gate (12+0+2) 6 (one 6 (zero 2 [])) (one 4 (zero 1 (one 1 (zero 20 []))))
theorem e30036 : Go M 666 c29370 c30036 :=
  skip 12 0 6 666 (one 6 (zero 2 [])) (one 4 (zero 1 (one 1 (zero 20 [])))) (by decide +kernel)

def c30175 : Tape 17 := TwigColor.trial code labels 13 0 (one 4 (zero 2 [])) (one 5 (zero 1 (one 1 (zero 20 []))))
theorem e30175 : Go M 139 c30036 c30175 := by
  unfold Go
  decide +kernel

def c31487 : Tape 17 := gate (13+0+2) 4 (one 4 (zero 2 [])) (one 5 (zero 1 (one 1 (zero 20 []))))
theorem e31487 : Go M 1312 c30175 c31487 :=
  skip 13 0 4 1312 (one 4 (zero 2 [])) (one 5 (zero 1 (one 1 (zero 20 [])))) (by decide +kernel)

def c31550 : Tape 17 := TwigColor.trial code labels 13 0 (one 3 (zero 2 [])) (one 6 (zero 1 (one 1 (zero 20 []))))
theorem e31550 : Go M 63 c31487 c31550 := by
  unfold Go
  decide +kernel

def c32862 : Tape 17 := gate (13+0+2) 4 (one 3 (zero 2 [])) (one 6 (zero 1 (one 1 (zero 20 []))))
theorem e32862 : Go M 1312 c31550 c32862 :=
  skip 13 0 4 1312 (one 3 (zero 2 [])) (one 6 (zero 1 (one 1 (zero 20 [])))) (by decide +kernel)

def c32960 : Tape 17 := TwigColor.trial code labels 15 0 (zero 1 []) (one 8 (zero 1 (one 1 (zero 20 []))))
theorem e32960 : Go M 98 c32862 c32960 := by
  unfold Go
  decide +kernel

def c36396 : Tape 17 := gate (15+0+2) 0 (zero 1 []) (one 8 (zero 1 (one 1 (zero 20 []))))
theorem e36396 : Go M 3436 c32960 c36396 :=
  skip 15 0 0 3436 (zero 1 []) (one 8 (zero 1 (one 1 (zero 20 [])))) (by decide +kernel)

def c36405 : Tape 17 := TwigColor.trial code labels 5 0 (one 18 (zero 2 [])) (one 1 (zero 20 []))
theorem e36405 : Go M 9 c36396 c36405 := by
  unfold Go
  decide +kernel

def c36711 : Tape 17 := gate (5+0+2) 0 (one 18 (zero 2 [])) (one 1 (zero 20 []))
theorem e36711 : Go M 306 c36405 c36711 :=
  skip 5 0 0 306 (one 18 (zero 2 [])) (one 1 (zero 20 [])) (by decide +kernel)

theorem g36711 : Go M 9595 c27116 c36711 :=
  ((((((((((((e27422.plus e27437).plus e29073).plus e29370).plus e30036).plus e30175).plus e31487).plus e31550).plus e32862).plus e32960).plus e36396).plus e36405).plus e36711).time (by decide +kernel)
theorem p36711 : run M (blank 0) 36711=some (view c36711) :=
  extendPath p27116 g36711 (by decide)

def c36917 : Tape 17 := TwigColor.trial code labels 14 0 (zero 1 []) (one 12 (zero 1 (one 1 (zero 17 []))))
theorem e36917 : Go M 206 c36711 c36917 := by
  unfold Go
  decide +kernel

def c37870 : Tape 17 := gate (14+0+2) 7 (zero 1 []) (one 12 (zero 1 (one 1 (zero 17 []))))
theorem e37870 : Go M 953 c36917 c37870 :=
  skip 14 0 7 953 (zero 1 []) (one 12 (zero 1 (one 1 (zero 17 [])))) (by decide +kernel)

def c37918 : Tape 17 := TwigColor.trial code labels 13 0 (zero 1 []) (one 13 (zero 1 (one 1 (zero 17 []))))
theorem e37918 : Go M 48 c37870 c37918 := by
  unfold Go
  decide +kernel

def c39230 : Tape 17 := gate (13+0+2) 4 (zero 1 []) (one 13 (zero 1 (one 1 (zero 17 []))))
theorem e39230 : Go M 1312 c37918 c39230 :=
  skip 13 0 4 1312 (zero 1 []) (one 13 (zero 1 (one 1 (zero 17 [])))) (by decide +kernel)

def c39273 : Tape 17 := TwigColor.trial code labels 12 0 (zero 1 []) (one 14 (zero 1 (one 1 (zero 17 []))))
theorem e39273 : Go M 43 c39230 c39273 := by
  unfold Go
  decide +kernel

def c39939 : Tape 17 := gate (12+0+2) 6 (zero 1 []) (one 14 (zero 1 (one 1 (zero 17 []))))
theorem e39939 : Go M 666 c39273 c39939 :=
  skip 12 0 6 666 (zero 1 []) (one 14 (zero 1 (one 1 (zero 17 [])))) (by decide +kernel)

def c39982 : Tape 17 := TwigColor.trial code labels 11 0 (zero 1 []) (one 15 (zero 1 (one 1 (zero 17 []))))
theorem e39982 : Go M 43 c39939 c39982 := by
  unfold Go
  decide +kernel

def c41618 : Tape 17 := gate (11+0+2) 0 (zero 1 []) (one 15 (zero 1 (one 1 (zero 17 []))))
theorem e41618 : Go M 1636 c39982 c41618 :=
  skip 11 0 0 1636 (zero 1 []) (one 15 (zero 1 (one 1 (zero 17 [])))) (by decide +kernel)

def c41634 : Tape 17 := TwigColor.trial code labels 12 0 (one 14 (zero 2 [])) (one 1 (zero 17 []))
theorem e41634 : Go M 16 c41618 c41634 := by
  unfold Go
  decide +kernel

def c42300 : Tape 17 := gate (12+0+2) 6 (one 14 (zero 2 [])) (one 1 (zero 17 []))
theorem e42300 : Go M 666 c41634 c42300 :=
  skip 12 0 6 666 (one 14 (zero 2 [])) (one 1 (zero 17 [])) (by decide +kernel)

def c42359 : Tape 17 := TwigColor.trial code labels 10 0 (zero 1 []) (one 15 (zero 1 (one 2 (zero 17 []))))
theorem e42359 : Go M 59 c42300 c42359 := by
  unfold Go
  decide +kernel

def c42802 : Tape 17 := gate (10+0+2) 5 (zero 1 []) (one 15 (zero 1 (one 2 (zero 17 []))))
theorem e42802 : Go M 443 c42359 c42802 :=
  skip 10 0 5 443 (zero 1 []) (one 15 (zero 1 (one 2 (zero 17 [])))) (by decide +kernel)

def c42840 : Tape 17 := TwigColor.trial code labels 9 0 (zero 1 []) (one 16 (zero 1 (one 2 (zero 17 []))))
theorem e42840 : Go M 38 c42802 c42840 := by
  unfold Go
  decide +kernel

theorem g42840 : Go M 6129 c36711 c42840 :=
  ((((((((((((e36917.plus e37870).plus e37918).plus e39230).plus e39273).plus e39939).plus e39982).plus e41618).plus e41634).plus e42300).plus e42359).plus e42802).plus e42840).time (by decide +kernel)
theorem p42840 : run M (blank 0) 42840=some (view c42840) :=
  extendPath p36711 g42840 (by decide)

def c43874 : Tape 17 := gate (9+0+2) 0 (zero 1 []) (one 16 (zero 1 (one 2 (zero 17 []))))
theorem e43874 : Go M 1034 c42840 c43874 :=
  skip 9 0 0 1034 (zero 1 []) (one 16 (zero 1 (one 2 (zero 17 [])))) (by decide +kernel)

def c43891 : Tape 17 := TwigColor.trial code labels 13 0 (one 12 (zero 2 [])) (one 2 (zero 17 []))
theorem e43891 : Go M 17 c43874 c43891 := by
  unfold Go
  decide +kernel

def c45203 : Tape 17 := gate (13+0+2) 4 (one 12 (zero 2 [])) (one 2 (zero 17 []))
theorem e45203 : Go M 1312 c43891 c45203 :=
  skip 13 0 4 1312 (one 12 (zero 2 [])) (one 2 (zero 17 [])) (by decide +kernel)

def c45257 : Tape 17 := TwigColor.trial code labels 8 0 (zero 1 []) (one 16 (zero 1 (one 3 (zero 17 []))))
theorem e45257 : Go M 54 c45203 c45257 := by
  unfold Go
  decide +kernel

def c45533 : Tape 17 := gate (8+0+2) 4 (zero 1 []) (one 16 (zero 1 (one 3 (zero 17 []))))
theorem e45533 : Go M 276 c45257 c45533 :=
  skip 8 0 4 276 (zero 1 []) (one 16 (zero 1 (one 3 (zero 17 [])))) (by decide +kernel)

def c45566 : Tape 17 := TwigColor.trial code labels 7 0 (zero 1 []) (one 17 (zero 1 (one 3 (zero 17 []))))
theorem e45566 : Go M 33 c45533 c45566 := by
  unfold Go
  decide +kernel

def c45916 : Tape 17 := gate (7+0+2) 2 (zero 1 []) (one 17 (zero 1 (one 3 (zero 17 []))))
theorem e45916 : Go M 350 c45566 c45916 :=
  skip 7 0 2 350 (zero 1 []) (one 17 (zero 1 (one 3 (zero 17 [])))) (by decide +kernel)

def c46130 : Tape 17 := TwigColor.trial code labels 5 0 (zero 1 []) (one 19 (zero 1 (one 3 (zero 17 []))))
theorem e46130 : Go M 214 c45916 c46130 := by
  unfold Go
  decide +kernel

def c46436 : Tape 17 := gate (5+0+2) 0 (zero 1 []) (one 19 (zero 1 (one 3 (zero 17 []))))
theorem e46436 : Go M 306 c46130 c46436 :=
  skip 5 0 0 306 (zero 1 []) (one 19 (zero 1 (one 3 (zero 17 [])))) (by decide +kernel)

def c46456 : Tape 17 := TwigColor.trial code labels 16 0 (one 8 (zero 2 [])) (one 3 (zero 17 []))
theorem e46456 : Go M 20 c46436 c46456 := by
  unfold Go
  decide +kernel

def c47768 : Tape 17 := gate (16+0+2) 8 (one 8 (zero 2 [])) (one 3 (zero 17 []))
theorem e47768 : Go M 1312 c46456 c47768 :=
  skip 16 0 8 1312 (one 8 (zero 2 [])) (one 3 (zero 17 [])) (by decide +kernel)

def c48067 : Tape 17 := TwigColor.trial code labels 17 0 (one 6 (zero 2 [])) (one 4 (zero 17 []))
theorem e48067 : Go M 299 c47768 c48067 := by
  unfold Go
  decide +kernel

def c52755 : Tape 17 := gate (17+0+2) 0 (one 6 (zero 2 [])) (one 4 (zero 17 []))
theorem e52755 : Go M 4688 c48067 c52755 :=
  skip 17 0 0 4688 (one 6 (zero 2 [])) (one 4 (zero 17 [])) (by decide +kernel)

theorem g52755 : Go M 9915 c42840 c52755 :=
  ((((((((((((e43874.plus e43891).plus e45203).plus e45257).plus e45533).plus e45566).plus e45916).plus e46130).plus e46436).plus e46456).plus e47768).plus e48067).plus e52755).time (by decide +kernel)
theorem p52755 : run M (blank 0) 52755=some (view c52755) :=
  extendPath p42840 g52755 (by decide)

def c52938 : Tape 17 := TwigColor.trial code labels 18 0 (one 4 (zero 2 [])) (one 5 (zero 1 (one 1 (zero 15 []))))
theorem e52938 : Go M 183 c52755 c52938 := by
  unfold Go
  decide +kernel

def c54689 : Tape 17 := gate (18+0+2) 9 (one 4 (zero 2 [])) (one 5 (zero 1 (one 1 (zero 15 []))))
theorem e54689 : Go M 1751 c52938 c54689 :=
  skip 18 0 9 1751 (one 4 (zero 2 [])) (one 5 (zero 1 (one 1 (zero 15 [])))) (by decide +kernel)

def c54767 : Tape 17 := TwigColor.trial code labels 18 0 (one 3 (zero 2 [])) (one 6 (zero 1 (one 1 (zero 15 []))))
theorem e54767 : Go M 78 c54689 c54767 := by
  unfold Go
  decide +kernel

def c56518 : Tape 17 := gate (18+0+2) 9 (one 3 (zero 2 [])) (one 6 (zero 1 (one 1 (zero 15 []))))
theorem e56518 : Go M 1751 c54767 c56518 :=
  skip 18 0 9 1751 (one 3 (zero 2 [])) (one 6 (zero 1 (one 1 (zero 15 [])))) (by decide +kernel)

def c56641 : Tape 17 := TwigColor.trial code labels 20 0 (zero 1 []) (one 8 (zero 1 (one 1 (zero 15 []))))
theorem e56641 : Go M 123 c56518 c56641 := by
  unfold Go
  decide +kernel

def c58919 : Tape 17 := gate (20+0+2) 10 (zero 1 []) (one 8 (zero 1 (one 1 (zero 15 []))))
theorem e58919 : Go M 2278 c56641 c58919 :=
  skip 20 0 10 2278 (zero 1 []) (one 8 (zero 1 (one 1 (zero 15 [])))) (by decide +kernel)

def c58982 : Tape 17 := TwigColor.trial code labels 19 0 (zero 1 []) (one 9 (zero 1 (one 1 (zero 15 []))))
theorem e58982 : Go M 63 c58919 c58982 := by
  unfold Go
  decide +kernel

def c62246 : Tape 17 := gate (19+0+2) 6 (zero 1 []) (one 9 (zero 1 (one 1 (zero 15 []))))
theorem e62246 : Go M 3264 c58982 c62246 :=
  skip 19 0 6 3264 (zero 1 []) (one 9 (zero 1 (one 1 (zero 15 [])))) (by decide +kernel)

def c62303 : Tape 17 := TwigColor.trial code labels 18 0 (zero 1 []) (one 10 (zero 1 (one 1 (zero 15 []))))
theorem e62303 : Go M 57 c62246 c62303 := by
  unfold Go
  decide +kernel

def c64054 : Tape 17 := gate (18+0+2) 9 (zero 1 []) (one 10 (zero 1 (one 1 (zero 15 []))))
theorem e64054 : Go M 1751 c62303 c64054 :=
  skip 18 0 9 1751 (zero 1 []) (one 10 (zero 1 (one 1 (zero 15 [])))) (by decide +kernel)

def c64112 : Tape 17 := TwigColor.trial code labels 17 0 (zero 1 []) (one 11 (zero 1 (one 1 (zero 15 []))))
theorem e64112 : Go M 58 c64054 c64112 := by
  unfold Go
  decide +kernel

def c68800 : Tape 17 := gate (17+0+2) 0 (zero 1 []) (one 11 (zero 1 (one 1 (zero 15 []))))
theorem e68800 : Go M 4688 c64112 c68800 :=
  skip 17 0 0 4688 (zero 1 []) (one 11 (zero 1 (one 1 (zero 15 [])))) (by decide +kernel)

def c68812 : Tape 17 := TwigColor.trial code labels 8 0 (one 20 (zero 2 [])) (one 1 (zero 15 []))
theorem e68812 : Go M 12 c68800 c68812 := by
  unfold Go
  decide +kernel

theorem g68812 : Go M 16057 c52755 c68812 :=
  ((((((((((((e52938.plus e54689).plus e54767).plus e56518).plus e56641).plus e58919).plus e58982).plus e62246).plus e62303).plus e64054).plus e64112).plus e68800).plus e68812).time (by decide +kernel)
theorem p68812 : run M (blank 0) 68812=some (view c68812) :=
  extendPath p52755 g68812 (by decide)

def c69088 : Tape 17 := gate (8+0+2) 4 (one 20 (zero 2 [])) (one 1 (zero 15 []))
theorem e69088 : Go M 276 c68812 c69088 :=
  skip 8 0 4 276 (one 20 (zero 2 [])) (one 1 (zero 15 [])) (by decide +kernel)

def c69153 : Tape 17 := TwigColor.trial code labels 16 0 (zero 1 []) (one 11 (zero 1 (one 2 (zero 15 []))))
theorem e69153 : Go M 65 c69088 c69153 := by
  unfold Go
  decide +kernel

def c70465 : Tape 17 := gate (16+0+2) 8 (zero 1 []) (one 11 (zero 1 (one 2 (zero 15 []))))
theorem e70465 : Go M 1312 c69153 c70465 :=
  skip 16 0 8 1312 (zero 1 []) (one 11 (zero 1 (one 2 (zero 15 [])))) (by decide +kernel)

def c70518 : Tape 17 := TwigColor.trial code labels 15 0 (zero 1 []) (one 12 (zero 1 (one 2 (zero 15 []))))
theorem e70518 : Go M 53 c70465 c70518 := by
  unfold Go
  decide +kernel

def c73954 : Tape 17 := gate (15+0+2) 0 (zero 1 []) (one 12 (zero 1 (one 2 (zero 15 []))))
theorem e73954 : Go M 3436 c70518 c73954 :=
  skip 15 0 0 3436 (zero 1 []) (one 12 (zero 1 (one 2 (zero 15 [])))) (by decide +kernel)

def c73967 : Tape 17 := TwigColor.trial code labels 9 0 (one 18 (zero 2 [])) (one 2 (zero 15 []))
theorem e73967 : Go M 13 c73954 c73967 := by
  unfold Go
  decide +kernel

def c75001 : Tape 17 := gate (9+0+2) 0 (one 18 (zero 2 [])) (one 2 (zero 15 []))
theorem e75001 : Go M 1034 c73967 c75001 :=
  skip 9 0 0 1034 (one 18 (zero 2 [])) (one 2 (zero 15 [])) (by decide +kernel)

def c75067 : Tape 17 := TwigColor.trial code labels 14 0 (zero 1 []) (one 12 (zero 1 (one 4 (zero 1 (one 1 (zero 12 []))))))
theorem e75067 : Go M 66 c75001 c75067 := by
  unfold Go
  decide +kernel

def c76020 : Tape 17 := gate (14+0+2) 7 (zero 1 []) (one 12 (zero 1 (one 4 (zero 1 (one 1 (zero 12 []))))))
theorem e76020 : Go M 953 c75067 c76020 :=
  skip 14 0 7 953 (zero 1 []) (one 12 (zero 1 (one 4 (zero 1 (one 1 (zero 12 [])))))) (by decide +kernel)

def c76068 : Tape 17 := TwigColor.trial code labels 13 0 (zero 1 []) (one 13 (zero 1 (one 4 (zero 1 (one 1 (zero 12 []))))))
theorem e76068 : Go M 48 c76020 c76068 := by
  unfold Go
  decide +kernel

def c77380 : Tape 17 := gate (13+0+2) 4 (zero 1 []) (one 13 (zero 1 (one 4 (zero 1 (one 1 (zero 12 []))))))
theorem e77380 : Go M 1312 c76068 c77380 :=
  skip 13 0 4 1312 (zero 1 []) (one 13 (zero 1 (one 4 (zero 1 (one 1 (zero 12 [])))))) (by decide +kernel)

def c77423 : Tape 17 := TwigColor.trial code labels 12 0 (zero 1 []) (one 14 (zero 1 (one 4 (zero 1 (one 1 (zero 12 []))))))
theorem e77423 : Go M 43 c77380 c77423 := by
  unfold Go
  decide +kernel

def c78089 : Tape 17 := gate (12+0+2) 6 (zero 1 []) (one 14 (zero 1 (one 4 (zero 1 (one 1 (zero 12 []))))))
theorem e78089 : Go M 666 c77423 c78089 :=
  skip 12 0 6 666 (zero 1 []) (one 14 (zero 1 (one 4 (zero 1 (one 1 (zero 12 [])))))) (by decide +kernel)

theorem g78089 : Go M 9277 c68812 c78089 :=
  ((((((((((((e69088.plus e69153).plus e70465).plus e70518).plus e73954).plus e73967).plus e75001).plus e75067).plus e76020).plus e76068).plus e77380).plus e77423).plus e78089).time (by decide +kernel)
theorem p78089 : run M (blank 0) 78089=some (view c78089) :=
  extendPath p68812 g78089 (by decide)

def c78132 : Tape 17 := TwigColor.trial code labels 11 0 (zero 1 []) (one 15 (zero 1 (one 4 (zero 1 (one 1 (zero 12 []))))))
theorem e78132 : Go M 43 c78089 c78132 := by
  unfold Go
  decide +kernel

def c79768 : Tape 17 := gate (11+0+2) 0 (zero 1 []) (one 15 (zero 1 (one 4 (zero 1 (one 1 (zero 12 []))))))
theorem e79768 : Go M 1636 c78132 c79768 :=
  skip 11 0 0 1636 (zero 1 []) (one 15 (zero 1 (one 4 (zero 1 (one 1 (zero 12 [])))))) (by decide +kernel)

def c79784 : Tape 17 := TwigColor.trial code labels 12 0 (one 14 (zero 2 [])) (one 4 (zero 1 (one 1 (zero 12 []))))
theorem e79784 : Go M 16 c79768 c79784 := by
  unfold Go
  decide +kernel

def c80450 : Tape 17 := gate (12+0+2) 6 (one 14 (zero 2 [])) (one 4 (zero 1 (one 1 (zero 12 []))))
theorem e80450 : Go M 666 c79784 c80450 :=
  skip 12 0 6 666 (one 14 (zero 2 [])) (one 4 (zero 1 (one 1 (zero 12 [])))) (by decide +kernel)

def c80509 : Tape 17 := TwigColor.trial code labels 10 0 (zero 1 []) (one 15 (zero 1 (one 5 (zero 1 (one 1 (zero 12 []))))))
theorem e80509 : Go M 59 c80450 c80509 := by
  unfold Go
  decide +kernel

def c80952 : Tape 17 := gate (10+0+2) 5 (zero 1 []) (one 15 (zero 1 (one 5 (zero 1 (one 1 (zero 12 []))))))
theorem e80952 : Go M 443 c80509 c80952 :=
  skip 10 0 5 443 (zero 1 []) (one 15 (zero 1 (one 5 (zero 1 (one 1 (zero 12 [])))))) (by decide +kernel)

def c80990 : Tape 17 := TwigColor.trial code labels 9 0 (zero 1 []) (one 16 (zero 1 (one 5 (zero 1 (one 1 (zero 12 []))))))
theorem e80990 : Go M 38 c80952 c80990 := by
  unfold Go
  decide +kernel

def c82024 : Tape 17 := gate (9+0+2) 0 (zero 1 []) (one 16 (zero 1 (one 5 (zero 1 (one 1 (zero 12 []))))))
theorem e82024 : Go M 1034 c80990 c82024 :=
  skip 9 0 0 1034 (zero 1 []) (one 16 (zero 1 (one 5 (zero 1 (one 1 (zero 12 [])))))) (by decide +kernel)

def c82041 : Tape 17 := TwigColor.trial code labels 13 0 (one 12 (zero 2 [])) (one 5 (zero 1 (one 1 (zero 12 []))))
theorem e82041 : Go M 17 c82024 c82041 := by
  unfold Go
  decide +kernel

def c83353 : Tape 17 := gate (13+0+2) 4 (one 12 (zero 2 [])) (one 5 (zero 1 (one 1 (zero 12 []))))
theorem e83353 : Go M 1312 c82041 c83353 :=
  skip 13 0 4 1312 (one 12 (zero 2 [])) (one 5 (zero 1 (one 1 (zero 12 [])))) (by decide +kernel)

def c83407 : Tape 17 := TwigColor.trial code labels 8 0 (zero 1 []) (one 16 (zero 1 (one 6 (zero 1 (one 1 (zero 12 []))))))
theorem e83407 : Go M 54 c83353 c83407 := by
  unfold Go
  decide +kernel

def c83683 : Tape 17 := gate (8+0+2) 4 (zero 1 []) (one 16 (zero 1 (one 6 (zero 1 (one 1 (zero 12 []))))))
theorem e83683 : Go M 276 c83407 c83683 :=
  skip 8 0 4 276 (zero 1 []) (one 16 (zero 1 (one 6 (zero 1 (one 1 (zero 12 [])))))) (by decide +kernel)

def c83716 : Tape 17 := TwigColor.trial code labels 7 0 (zero 1 []) (one 17 (zero 1 (one 6 (zero 1 (one 1 (zero 12 []))))))
theorem e83716 : Go M 33 c83683 c83716 := by
  unfold Go
  decide +kernel

theorem g83716 : Go M 5627 c78089 c83716 :=
  ((((((((((((e78132.plus e79768).plus e79784).plus e80450).plus e80509).plus e80952).plus e80990).plus e82024).plus e82041).plus e83353).plus e83407).plus e83683).plus e83716).time (by decide +kernel)
theorem p83716 : run M (blank 0) 83716=some (view c83716) :=
  extendPath p78089 g83716 (by decide)

def c84066 : Tape 17 := gate (7+0+2) 2 (zero 1 []) (one 17 (zero 1 (one 6 (zero 1 (one 1 (zero 12 []))))))
theorem e84066 : Go M 350 c83716 c84066 :=
  skip 7 0 2 350 (zero 1 []) (one 17 (zero 1 (one 6 (zero 1 (one 1 (zero 12 [])))))) (by decide +kernel)

def c84280 : Tape 17 := TwigColor.trial code labels 5 0 (zero 1 []) (one 19 (zero 1 (one 6 (zero 1 (one 1 (zero 12 []))))))
theorem e84280 : Go M 214 c84066 c84280 := by
  unfold Go
  decide +kernel

def c84586 : Tape 17 := gate (5+0+2) 0 (zero 1 []) (one 19 (zero 1 (one 6 (zero 1 (one 1 (zero 12 []))))))
theorem e84586 : Go M 306 c84280 c84586 :=
  skip 5 0 0 306 (zero 1 []) (one 19 (zero 1 (one 6 (zero 1 (one 1 (zero 12 [])))))) (by decide +kernel)

def c84606 : Tape 17 := TwigColor.trial code labels 16 0 (one 8 (zero 2 [])) (one 6 (zero 1 (one 1 (zero 12 []))))
theorem e84606 : Go M 20 c84586 c84606 := by
  unfold Go
  decide +kernel

def c85918 : Tape 17 := gate (16+0+2) 8 (one 8 (zero 2 [])) (one 6 (zero 1 (one 1 (zero 12 []))))
theorem e85918 : Go M 1312 c84606 c85918 :=
  skip 16 0 8 1312 (one 8 (zero 2 [])) (one 6 (zero 1 (one 1 (zero 12 [])))) (by decide +kernel)

def c86217 : Tape 17 := TwigColor.trial code labels 17 0 (one 6 (zero 2 [])) (one 7 (zero 1 (one 1 (zero 12 []))))
theorem e86217 : Go M 299 c85918 c86217 := by
  unfold Go
  decide +kernel

def c90905 : Tape 17 := gate (17+0+2) 0 (one 6 (zero 2 [])) (one 7 (zero 1 (one 1 (zero 12 []))))
theorem e90905 : Go M 4688 c86217 c90905 :=
  skip 17 0 0 4688 (one 6 (zero 2 [])) (one 7 (zero 1 (one 1 (zero 12 [])))) (by decide +kernel)

def c91146 : Tape 17 := TwigColor.trial code labels 18 0 (one 4 (zero 2 [])) (one 7 (zero 1 (one 2 (zero 12 []))))
theorem e91146 : Go M 241 c90905 c91146 := by
  unfold Go
  decide +kernel

def c92897 : Tape 17 := gate (18+0+2) 9 (one 4 (zero 2 [])) (one 7 (zero 1 (one 2 (zero 12 []))))
theorem e92897 : Go M 1751 c91146 c92897 :=
  skip 18 0 9 1751 (one 4 (zero 2 [])) (one 7 (zero 1 (one 2 (zero 12 [])))) (by decide +kernel)

def c92975 : Tape 17 := TwigColor.trial code labels 18 0 (one 3 (zero 2 [])) (one 8 (zero 1 (one 2 (zero 12 []))))
theorem e92975 : Go M 78 c92897 c92975 := by
  unfold Go
  decide +kernel

def c94726 : Tape 17 := gate (18+0+2) 9 (one 3 (zero 2 [])) (one 8 (zero 1 (one 2 (zero 12 []))))
theorem e94726 : Go M 1751 c92975 c94726 :=
  skip 18 0 9 1751 (one 3 (zero 2 [])) (one 8 (zero 1 (one 2 (zero 12 [])))) (by decide +kernel)

def c94849 : Tape 17 := TwigColor.trial code labels 20 0 (zero 1 []) (one 10 (zero 1 (one 2 (zero 12 []))))
theorem e94849 : Go M 123 c94726 c94849 := by
  unfold Go
  decide +kernel

def c97127 : Tape 17 := gate (20+0+2) 10 (zero 1 []) (one 10 (zero 1 (one 2 (zero 12 []))))
theorem e97127 : Go M 2278 c94849 c97127 :=
  skip 20 0 10 2278 (zero 1 []) (one 10 (zero 1 (one 2 (zero 12 [])))) (by decide +kernel)

theorem g97127 : Go M 13411 c83716 c97127 :=
  ((((((((((((e84066.plus e84280).plus e84586).plus e84606).plus e85918).plus e86217).plus e90905).plus e91146).plus e92897).plus e92975).plus e94726).plus e94849).plus e97127).time (by decide +kernel)
theorem p97127 : run M (blank 0) 97127=some (view c97127) :=
  extendPath p83716 g97127 (by decide)

def c97190 : Tape 17 := TwigColor.trial code labels 19 0 (zero 1 []) (one 11 (zero 1 (one 2 (zero 12 []))))
theorem e97190 : Go M 63 c97127 c97190 := by
  unfold Go
  decide +kernel

def c100454 : Tape 17 := gate (19+0+2) 6 (zero 1 []) (one 11 (zero 1 (one 2 (zero 12 []))))
theorem e100454 : Go M 3264 c97190 c100454 :=
  skip 19 0 6 3264 (zero 1 []) (one 11 (zero 1 (one 2 (zero 12 [])))) (by decide +kernel)

def c100511 : Tape 17 := TwigColor.trial code labels 18 0 (zero 1 []) (one 12 (zero 1 (one 2 (zero 12 []))))
theorem e100511 : Go M 57 c100454 c100511 := by
  unfold Go
  decide +kernel

def c102262 : Tape 17 := gate (18+0+2) 9 (zero 1 []) (one 12 (zero 1 (one 2 (zero 12 []))))
theorem e102262 : Go M 1751 c100511 c102262 :=
  skip 18 0 9 1751 (zero 1 []) (one 12 (zero 1 (one 2 (zero 12 [])))) (by decide +kernel)

def c102320 : Tape 17 := TwigColor.trial code labels 17 0 (zero 1 []) (one 13 (zero 1 (one 2 (zero 12 []))))
theorem e102320 : Go M 58 c102262 c102320 := by
  unfold Go
  decide +kernel

def c107008 : Tape 17 := gate (17+0+2) 0 (zero 1 []) (one 13 (zero 1 (one 2 (zero 12 []))))
theorem e107008 : Go M 4688 c102320 c107008 :=
  skip 17 0 0 4688 (zero 1 []) (one 13 (zero 1 (one 2 (zero 12 [])))) (by decide +kernel)

def c107022 : Tape 17 := TwigColor.trial code labels 10 0 (one 20 (zero 2 [])) (one 2 (zero 12 []))
theorem e107022 : Go M 14 c107008 c107022 := by
  unfold Go
  decide +kernel

def c107465 : Tape 17 := gate (10+0+2) 5 (one 20 (zero 2 [])) (one 2 (zero 12 []))
theorem e107465 : Go M 443 c107022 c107465 :=
  skip 10 0 5 443 (one 20 (zero 2 [])) (one 2 (zero 12 [])) (by decide +kernel)

def c107533 : Tape 17 := TwigColor.trial code labels 16 0 (zero 1 []) (one 13 (zero 1 (one 3 (zero 12 []))))
theorem e107533 : Go M 68 c107465 c107533 := by
  unfold Go
  decide +kernel

def c108845 : Tape 17 := gate (16+0+2) 8 (zero 1 []) (one 13 (zero 1 (one 3 (zero 12 []))))
theorem e108845 : Go M 1312 c107533 c108845 :=
  skip 16 0 8 1312 (zero 1 []) (one 13 (zero 1 (one 3 (zero 12 [])))) (by decide +kernel)

def c108898 : Tape 17 := TwigColor.trial code labels 15 0 (zero 1 []) (one 14 (zero 1 (one 3 (zero 12 []))))
theorem e108898 : Go M 53 c108845 c108898 := by
  unfold Go
  decide +kernel

def c112334 : Tape 17 := gate (15+0+2) 0 (zero 1 []) (one 14 (zero 1 (one 3 (zero 12 []))))
theorem e112334 : Go M 3436 c108898 c112334 :=
  skip 15 0 0 3436 (zero 1 []) (one 14 (zero 1 (one 3 (zero 12 [])))) (by decide +kernel)

theorem g112334 : Go M 15207 c97127 c112334 :=
  (((((((((((e97190.plus e100454).plus e100511).plus e102262).plus e102320).plus e107008).plus e107022).plus e107465).plus e107533).plus e108845).plus e108898).plus e112334).time (by decide +kernel)
theorem p112334 : run M (blank 0) 112334=some (view c112334) :=
  extendPath p97127 g112334 (by decide)

def c112349 : Tape 17 := TwigColor.trial code labels 11 0 (one 18 (zero 2 [])) (one 3 (zero 12 []))
theorem e112349 : Go M 15 c112334 c112349 := by
  unfold Go
  decide +kernel

def c113985 : Tape 17 := gate (11+0+2) 0 (one 18 (zero 2 [])) (one 3 (zero 12 []))
theorem e113985 : Go M 1636 c112349 c113985 :=
  skip 11 0 0 1636 (one 18 (zero 2 [])) (one 3 (zero 12 [])) (by decide +kernel)

def c114061 : Tape 17 := TwigColor.trial code labels 14 0 (zero 1 []) (one 14 (zero 1 (one 4 (zero 1 (one 1 (zero 10 []))))))
theorem e114061 : Go M 76 c113985 c114061 := by
  unfold Go
  decide +kernel

def c115014 : Tape 17 := gate (14+0+2) 7 (zero 1 []) (one 14 (zero 1 (one 4 (zero 1 (one 1 (zero 10 []))))))
theorem e115014 : Go M 953 c114061 c115014 :=
  skip 14 0 7 953 (zero 1 []) (one 14 (zero 1 (one 4 (zero 1 (one 1 (zero 10 [])))))) (by decide +kernel)

def c115062 : Tape 17 := TwigColor.trial code labels 13 0 (zero 1 []) (one 15 (zero 1 (one 4 (zero 1 (one 1 (zero 10 []))))))
theorem e115062 : Go M 48 c115014 c115062 := by
  unfold Go
  decide +kernel

def c116374 : Tape 17 := gate (13+0+2) 4 (zero 1 []) (one 15 (zero 1 (one 4 (zero 1 (one 1 (zero 10 []))))))
theorem e116374 : Go M 1312 c115062 c116374 :=
  skip 13 0 4 1312 (zero 1 []) (one 15 (zero 1 (one 4 (zero 1 (one 1 (zero 10 [])))))) (by decide +kernel)

def c116417 : Tape 17 := TwigColor.trial code labels 12 0 (zero 1 []) (one 16 (zero 1 (one 4 (zero 1 (one 1 (zero 10 []))))))
theorem e116417 : Go M 43 c116374 c116417 := by
  unfold Go
  decide +kernel

def c117083 : Tape 17 := gate (12+0+2) 6 (zero 1 []) (one 16 (zero 1 (one 4 (zero 1 (one 1 (zero 10 []))))))
theorem e117083 : Go M 666 c116417 c117083 :=
  skip 12 0 6 666 (zero 1 []) (one 16 (zero 1 (one 4 (zero 1 (one 1 (zero 10 [])))))) (by decide +kernel)

def c117126 : Tape 17 := TwigColor.trial code labels 11 0 (zero 1 []) (one 17 (zero 1 (one 4 (zero 1 (one 1 (zero 10 []))))))
theorem e117126 : Go M 43 c117083 c117126 := by
  unfold Go
  decide +kernel

def c118762 : Tape 17 := gate (11+0+2) 0 (zero 1 []) (one 17 (zero 1 (one 4 (zero 1 (one 1 (zero 10 []))))))
theorem e118762 : Go M 1636 c117126 c118762 :=
  skip 11 0 0 1636 (zero 1 []) (one 17 (zero 1 (one 4 (zero 1 (one 1 (zero 10 [])))))) (by decide +kernel)

def c118780 : Tape 17 := TwigColor.trial code labels 14 0 (one 14 (zero 2 [])) (one 4 (zero 1 (one 1 (zero 10 []))))
theorem e118780 : Go M 18 c118762 c118780 := by
  unfold Go
  decide +kernel

def c119733 : Tape 17 := gate (14+0+2) 7 (one 14 (zero 2 [])) (one 4 (zero 1 (one 1 (zero 10 []))))
theorem e119733 : Go M 953 c118780 c119733 :=
  skip 14 0 7 953 (one 14 (zero 2 [])) (one 4 (zero 1 (one 1 (zero 10 [])))) (by decide +kernel)

theorem g119733 : Go M 7399 c112334 c119733 :=
  (((((((((((e112349.plus e113985).plus e114061).plus e115014).plus e115062).plus e116374).plus e116417).plus e117083).plus e117126).plus e118762).plus e118780).plus e119733).time (by decide +kernel)
theorem p119733 : run M (blank 0) 119733=some (view c119733) :=
  extendPath p112334 g119733 (by decide)

def c119795 : Tape 17 := TwigColor.trial code labels 10 0 (zero 1 []) (one 17 (zero 1 (one 5 (zero 1 (one 1 (zero 10 []))))))
theorem e119795 : Go M 62 c119733 c119795 := by
  unfold Go
  decide +kernel

def c120238 : Tape 17 := gate (10+0+2) 5 (zero 1 []) (one 17 (zero 1 (one 5 (zero 1 (one 1 (zero 10 []))))))
theorem e120238 : Go M 443 c119795 c120238 :=
  skip 10 0 5 443 (zero 1 []) (one 17 (zero 1 (one 5 (zero 1 (one 1 (zero 10 [])))))) (by decide +kernel)

def c120276 : Tape 17 := TwigColor.trial code labels 9 0 (zero 1 []) (one 18 (zero 1 (one 5 (zero 1 (one 1 (zero 10 []))))))
theorem e120276 : Go M 38 c120238 c120276 := by
  unfold Go
  decide +kernel

def c121310 : Tape 17 := gate (9+0+2) 0 (zero 1 []) (one 18 (zero 1 (one 5 (zero 1 (one 1 (zero 10 []))))))
theorem e121310 : Go M 1034 c120276 c121310 :=
  skip 9 0 0 1034 (zero 1 []) (one 18 (zero 1 (one 5 (zero 1 (one 1 (zero 10 [])))))) (by decide +kernel)

def c121329 : Tape 17 := TwigColor.trial code labels 15 0 (one 12 (zero 2 [])) (one 5 (zero 1 (one 1 (zero 10 []))))
theorem e121329 : Go M 19 c121310 c121329 := by
  unfold Go
  decide +kernel

def c124765 : Tape 17 := gate (15+0+2) 0 (one 12 (zero 2 [])) (one 5 (zero 1 (one 1 (zero 10 []))))
theorem e124765 : Go M 3436 c121329 c124765 :=
  skip 15 0 0 3436 (one 12 (zero 2 [])) (one 5 (zero 1 (one 1 (zero 10 [])))) (by decide +kernel)

def c124863 : Tape 17 := TwigColor.trial code labels 8 0 (zero 1 []) (one 18 (zero 1 (one 5 (zero 1 (one 2 (zero 10 []))))))
theorem e124863 : Go M 98 c124765 c124863 := by
  unfold Go
  decide +kernel

def c125139 : Tape 17 := gate (8+0+2) 4 (zero 1 []) (one 18 (zero 1 (one 5 (zero 1 (one 2 (zero 10 []))))))
theorem e125139 : Go M 276 c124863 c125139 :=
  skip 8 0 4 276 (zero 1 []) (one 18 (zero 1 (one 5 (zero 1 (one 2 (zero 10 [])))))) (by decide +kernel)

def c125172 : Tape 17 := TwigColor.trial code labels 7 0 (zero 1 []) (one 19 (zero 1 (one 5 (zero 1 (one 2 (zero 10 []))))))
theorem e125172 : Go M 33 c125139 c125172 := by
  unfold Go
  decide +kernel

def c125522 : Tape 17 := gate (7+0+2) 2 (zero 1 []) (one 19 (zero 1 (one 5 (zero 1 (one 2 (zero 10 []))))))
theorem e125522 : Go M 350 c125172 c125522 :=
  skip 7 0 2 350 (zero 1 []) (one 19 (zero 1 (one 5 (zero 1 (one 2 (zero 10 [])))))) (by decide +kernel)

def c125736 : Tape 17 := TwigColor.trial code labels 5 0 (zero 1 []) (one 21 (zero 1 (one 5 (zero 1 (one 2 (zero 10 []))))))
theorem e125736 : Go M 214 c125522 c125736 := by
  unfold Go
  decide +kernel

def c126042 : Tape 17 := gate (5+0+2) 0 (zero 1 []) (one 21 (zero 1 (one 5 (zero 1 (one 2 (zero 10 []))))))
theorem e126042 : Go M 306 c125736 c126042 :=
  skip 5 0 0 306 (zero 1 []) (one 21 (zero 1 (one 5 (zero 1 (one 2 (zero 10 [])))))) (by decide +kernel)

theorem g126042 : Go M 6309 c119733 c126042 :=
  (((((((((((e119795.plus e120238).plus e120276).plus e121310).plus e121329).plus e124765).plus e124863).plus e125139).plus e125172).plus e125522).plus e125736).plus e126042).time (by decide +kernel)
theorem p126042 : run M (blank 0) 126042=some (view c126042) :=
  extendPath p119733 g126042 (by decide)

def c126064 : Tape 17 := TwigColor.trial code labels 18 0 (one 8 (zero 2 [])) (one 5 (zero 1 (one 2 (zero 10 []))))
theorem e126064 : Go M 22 c126042 c126064 := by
  unfold Go
  decide +kernel

def c127815 : Tape 17 := gate (18+0+2) 9 (one 8 (zero 2 [])) (one 5 (zero 1 (one 2 (zero 10 []))))
theorem e127815 : Go M 1751 c126064 c127815 :=
  skip 18 0 9 1751 (one 8 (zero 2 [])) (one 5 (zero 1 (one 2 (zero 10 [])))) (by decide +kernel)

def c128119 : Tape 17 := TwigColor.trial code labels 19 0 (one 6 (zero 2 [])) (one 6 (zero 1 (one 2 (zero 10 []))))
theorem e128119 : Go M 304 c127815 c128119 := by
  unfold Go
  decide +kernel

def c131383 : Tape 17 := gate (19+0+2) 6 (one 6 (zero 2 [])) (one 6 (zero 1 (one 2 (zero 10 []))))
theorem e131383 : Go M 3264 c128119 c131383 :=
  skip 19 0 6 3264 (one 6 (zero 2 [])) (one 6 (zero 1 (one 2 (zero 10 [])))) (by decide +kernel)

def c131536 : Tape 17 := TwigColor.trial code labels 20 0 (one 4 (zero 2 [])) (one 7 (zero 1 (one 2 (zero 10 []))))
theorem e131536 : Go M 153 c131383 c131536 := by
  unfold Go
  decide +kernel

def c133814 : Tape 17 := gate (20+0+2) 10 (one 4 (zero 2 [])) (one 7 (zero 1 (one 2 (zero 10 []))))
theorem e133814 : Go M 2278 c131536 c133814 :=
  skip 20 0 10 2278 (one 4 (zero 2 [])) (one 7 (zero 1 (one 2 (zero 10 [])))) (by decide +kernel)

def c133897 : Tape 17 := TwigColor.trial code labels 20 0 (one 3 (zero 2 [])) (one 8 (zero 1 (one 2 (zero 10 []))))
theorem e133897 : Go M 83 c133814 c133897 := by
  unfold Go
  decide +kernel

def c136175 : Tape 17 := gate (20+0+2) 10 (one 3 (zero 2 [])) (one 8 (zero 1 (one 2 (zero 10 []))))
theorem e136175 : Go M 2278 c133897 c136175 :=
  skip 20 0 10 2278 (one 3 (zero 2 [])) (one 8 (zero 1 (one 2 (zero 10 [])))) (by decide +kernel)

def c136307 : Tape 17 := TwigColor.trial code labels 22 0 (zero 1 []) (one 10 (zero 1 (one 2 (zero 10 []))))
theorem e136307 : Go M 132 c136175 c136307 := by
  unfold Go
  decide +kernel

def c139208 : Tape 17 := gate (22+0+2) 11 (zero 1 []) (one 10 (zero 1 (one 2 (zero 10 []))))
theorem e139208 : Go M 2901 c136307 c139208 :=
  skip 22 0 11 2901 (zero 1 []) (one 10 (zero 1 (one 2 (zero 10 [])))) (by decide +kernel)

def c139276 : Tape 17 := TwigColor.trial code labels 21 0 (zero 1 []) (one 11 (zero 1 (one 2 (zero 10 []))))
theorem e139276 : Go M 68 c139208 c139276 := by
  unfold Go
  decide +kernel

def c147308 : Tape 17 := gate (21+0+2) 0 (zero 1 []) (one 11 (zero 1 (one 2 (zero 10 []))))
theorem e147308 : Go M 8032 c139276 c147308 :=
  skip 21 0 0 8032 (zero 1 []) (one 11 (zero 1 (one 2 (zero 10 [])))) (by decide +kernel)

theorem g147308 : Go M 21266 c126042 c147308 :=
  (((((((((((e126064.plus e127815).plus e128119).plus e131383).plus e131536).plus e133814).plus e133897).plus e136175).plus e136307).plus e139208).plus e139276).plus e147308).time (by decide +kernel)
theorem p147308 : run M (blank 0) 147308=some (view c147308) :=
  extendPath p126042 g147308 (by decide)

def c147320 : Tape 17 := TwigColor.trial code labels 8 0 (one 24 (zero 2 [])) (one 2 (zero 10 []))
theorem e147320 : Go M 12 c147308 c147320 := by
  unfold Go
  decide +kernel

def c147596 : Tape 17 := gate (8+0+2) 4 (one 24 (zero 2 [])) (one 2 (zero 10 []))
theorem e147596 : Go M 276 c147320 c147596 :=
  skip 8 0 4 276 (one 24 (zero 2 [])) (one 2 (zero 10 [])) (by decide +kernel)

def c147669 : Tape 17 := TwigColor.trial code labels 20 0 (zero 1 []) (one 11 (zero 1 (one 3 (zero 10 []))))
theorem e147669 : Go M 73 c147596 c147669 := by
  unfold Go
  decide +kernel

def c149947 : Tape 17 := gate (20+0+2) 10 (zero 1 []) (one 11 (zero 1 (one 3 (zero 10 []))))
theorem e149947 : Go M 2278 c147669 c149947 :=
  skip 20 0 10 2278 (zero 1 []) (one 11 (zero 1 (one 3 (zero 10 [])))) (by decide +kernel)

def c150010 : Tape 17 := TwigColor.trial code labels 19 0 (zero 1 []) (one 12 (zero 1 (one 3 (zero 10 []))))
theorem e150010 : Go M 63 c149947 c150010 := by
  unfold Go
  decide +kernel

def c153274 : Tape 17 := gate (19+0+2) 6 (zero 1 []) (one 12 (zero 1 (one 3 (zero 10 []))))
theorem e153274 : Go M 3264 c150010 c153274 :=
  skip 19 0 6 3264 (zero 1 []) (one 12 (zero 1 (one 3 (zero 10 [])))) (by decide +kernel)

def c153331 : Tape 17 := TwigColor.trial code labels 18 0 (zero 1 []) (one 13 (zero 1 (one 3 (zero 10 []))))
theorem e153331 : Go M 57 c153274 c153331 := by
  unfold Go
  decide +kernel

def c155082 : Tape 17 := gate (18+0+2) 9 (zero 1 []) (one 13 (zero 1 (one 3 (zero 10 []))))
theorem e155082 : Go M 1751 c153331 c155082 :=
  skip 18 0 9 1751 (zero 1 []) (one 13 (zero 1 (one 3 (zero 10 [])))) (by decide +kernel)

def c155140 : Tape 17 := TwigColor.trial code labels 17 0 (zero 1 []) (one 14 (zero 1 (one 3 (zero 10 []))))
theorem e155140 : Go M 58 c155082 c155140 := by
  unfold Go
  decide +kernel

def c159828 : Tape 17 := gate (17+0+2) 0 (zero 1 []) (one 14 (zero 1 (one 3 (zero 10 []))))
theorem e159828 : Go M 4688 c155140 c159828 :=
  skip 17 0 0 4688 (zero 1 []) (one 14 (zero 1 (one 3 (zero 10 [])))) (by decide +kernel)

def c159843 : Tape 17 := TwigColor.trial code labels 11 0 (one 20 (zero 2 [])) (one 3 (zero 10 []))
theorem e159843 : Go M 15 c159828 c159843 := by
  unfold Go
  decide +kernel

def c161479 : Tape 17 := gate (11+0+2) 0 (one 20 (zero 2 [])) (one 3 (zero 10 []))
theorem e161479 : Go M 1636 c159843 c161479 :=
  skip 11 0 0 1636 (one 20 (zero 2 [])) (one 3 (zero 10 [])) (by decide +kernel)

theorem g161479 : Go M 14171 c147308 c161479 :=
  (((((((((((e147320.plus e147596).plus e147669).plus e149947).plus e150010).plus e153274).plus e153331).plus e155082).plus e155140).plus e159828).plus e159843).plus e161479).time (by decide +kernel)
theorem p161479 : run M (blank 0) 161479=some (view c161479) :=
  extendPath p147308 g161479 (by decide)

def c161559 : Tape 17 := TwigColor.trial code labels 16 0 (zero 1 []) (one 14 (zero 1 (one 4 (zero 1 (one 1 (zero 8 []))))))
theorem e161559 : Go M 80 c161479 c161559 := by
  unfold Go
  decide +kernel

def c162871 : Tape 17 := gate (16+0+2) 8 (zero 1 []) (one 14 (zero 1 (one 4 (zero 1 (one 1 (zero 8 []))))))
theorem e162871 : Go M 1312 c161559 c162871 :=
  skip 16 0 8 1312 (zero 1 []) (one 14 (zero 1 (one 4 (zero 1 (one 1 (zero 8 [])))))) (by decide +kernel)

def c162924 : Tape 17 := TwigColor.trial code labels 15 0 (zero 1 []) (one 15 (zero 1 (one 4 (zero 1 (one 1 (zero 8 []))))))
theorem e162924 : Go M 53 c162871 c162924 := by
  unfold Go
  decide +kernel

def c166360 : Tape 17 := gate (15+0+2) 0 (zero 1 []) (one 15 (zero 1 (one 4 (zero 1 (one 1 (zero 8 []))))))
theorem e166360 : Go M 3436 c162924 c166360 :=
  skip 15 0 0 3436 (zero 1 []) (one 15 (zero 1 (one 4 (zero 1 (one 1 (zero 8 [])))))) (by decide +kernel)

def c166376 : Tape 17 := TwigColor.trial code labels 12 0 (one 18 (zero 2 [])) (one 4 (zero 1 (one 1 (zero 8 []))))
theorem e166376 : Go M 16 c166360 c166376 := by
  unfold Go
  decide +kernel

def c167042 : Tape 17 := gate (12+0+2) 6 (one 18 (zero 2 [])) (one 4 (zero 1 (one 1 (zero 8 []))))
theorem e167042 : Go M 666 c166376 c167042 :=
  skip 12 0 6 666 (one 18 (zero 2 [])) (one 4 (zero 1 (one 1 (zero 8 [])))) (by decide +kernel)

def c167109 : Tape 17 := TwigColor.trial code labels 14 0 (zero 1 []) (one 15 (zero 1 (one 5 (zero 1 (one 1 (zero 8 []))))))
theorem e167109 : Go M 67 c167042 c167109 := by
  unfold Go
  decide +kernel

def c168062 : Tape 17 := gate (14+0+2) 7 (zero 1 []) (one 15 (zero 1 (one 5 (zero 1 (one 1 (zero 8 []))))))
theorem e168062 : Go M 953 c167109 c168062 :=
  skip 14 0 7 953 (zero 1 []) (one 15 (zero 1 (one 5 (zero 1 (one 1 (zero 8 [])))))) (by decide +kernel)

def c168110 : Tape 17 := TwigColor.trial code labels 13 0 (zero 1 []) (one 16 (zero 1 (one 5 (zero 1 (one 1 (zero 8 []))))))
theorem e168110 : Go M 48 c168062 c168110 := by
  unfold Go
  decide +kernel

def c169422 : Tape 17 := gate (13+0+2) 4 (zero 1 []) (one 16 (zero 1 (one 5 (zero 1 (one 1 (zero 8 []))))))
theorem e169422 : Go M 1312 c168110 c169422 :=
  skip 13 0 4 1312 (zero 1 []) (one 16 (zero 1 (one 5 (zero 1 (one 1 (zero 8 [])))))) (by decide +kernel)

def c169465 : Tape 17 := TwigColor.trial code labels 12 0 (zero 1 []) (one 17 (zero 1 (one 5 (zero 1 (one 1 (zero 8 []))))))
theorem e169465 : Go M 43 c169422 c169465 := by
  unfold Go
  decide +kernel

def c170131 : Tape 17 := gate (12+0+2) 6 (zero 1 []) (one 17 (zero 1 (one 5 (zero 1 (one 1 (zero 8 []))))))
theorem e170131 : Go M 666 c169465 c170131 :=
  skip 12 0 6 666 (zero 1 []) (one 17 (zero 1 (one 5 (zero 1 (one 1 (zero 8 [])))))) (by decide +kernel)

theorem g170131 : Go M 8652 c161479 c170131 :=
  (((((((((((e161559.plus e162871).plus e162924).plus e166360).plus e166376).plus e167042).plus e167109).plus e168062).plus e168110).plus e169422).plus e169465).plus e170131).time (by decide +kernel)
theorem p170131 : run M (blank 0) 170131=some (view c170131) :=
  extendPath p161479 g170131 (by decide)

def c170174 : Tape 17 := TwigColor.trial code labels 11 0 (zero 1 []) (one 18 (zero 1 (one 5 (zero 1 (one 1 (zero 8 []))))))
theorem e170174 : Go M 43 c170131 c170174 := by
  unfold Go
  decide +kernel

def c171810 : Tape 17 := gate (11+0+2) 0 (zero 1 []) (one 18 (zero 1 (one 5 (zero 1 (one 1 (zero 8 []))))))
theorem e171810 : Go M 1636 c170174 c171810 :=
  skip 11 0 0 1636 (zero 1 []) (one 18 (zero 1 (one 5 (zero 1 (one 1 (zero 8 [])))))) (by decide +kernel)

def c171829 : Tape 17 := TwigColor.trial code labels 15 0 (one 14 (zero 2 [])) (one 5 (zero 1 (one 1 (zero 8 []))))
theorem e171829 : Go M 19 c171810 c171829 := by
  unfold Go
  decide +kernel

def c175265 : Tape 17 := gate (15+0+2) 0 (one 14 (zero 2 [])) (one 5 (zero 1 (one 1 (zero 8 []))))
theorem e175265 : Go M 3436 c171829 c175265 :=
  skip 15 0 0 3436 (one 14 (zero 2 [])) (one 5 (zero 1 (one 1 (zero 8 [])))) (by decide +kernel)

def c175367 : Tape 17 := TwigColor.trial code labels 10 0 (zero 1 []) (one 18 (zero 1 (one 5 (zero 1 (one 2 (zero 8 []))))))
theorem e175367 : Go M 102 c175265 c175367 := by
  unfold Go
  decide +kernel

def c175810 : Tape 17 := gate (10+0+2) 5 (zero 1 []) (one 18 (zero 1 (one 5 (zero 1 (one 2 (zero 8 []))))))
theorem e175810 : Go M 443 c175367 c175810 :=
  skip 10 0 5 443 (zero 1 []) (one 18 (zero 1 (one 5 (zero 1 (one 2 (zero 8 [])))))) (by decide +kernel)

def c175848 : Tape 17 := TwigColor.trial code labels 9 0 (zero 1 []) (one 19 (zero 1 (one 5 (zero 1 (one 2 (zero 8 []))))))
theorem e175848 : Go M 38 c175810 c175848 := by
  unfold Go
  decide +kernel

def c176882 : Tape 17 := gate (9+0+2) 0 (zero 1 []) (one 19 (zero 1 (one 5 (zero 1 (one 2 (zero 8 []))))))
theorem e176882 : Go M 1034 c175848 c176882 :=
  skip 9 0 0 1034 (zero 1 []) (one 19 (zero 1 (one 5 (zero 1 (one 2 (zero 8 [])))))) (by decide +kernel)

def c176902 : Tape 17 := TwigColor.trial code labels 16 0 (one 12 (zero 2 [])) (one 5 (zero 1 (one 2 (zero 8 []))))
theorem e176902 : Go M 20 c176882 c176902 := by
  unfold Go
  decide +kernel

def c178214 : Tape 17 := gate (16+0+2) 8 (one 12 (zero 2 [])) (one 5 (zero 1 (one 2 (zero 8 []))))
theorem e178214 : Go M 1312 c176902 c178214 :=
  skip 16 0 8 1312 (one 12 (zero 2 [])) (one 5 (zero 1 (one 2 (zero 8 [])))) (by decide +kernel)

def c178275 : Tape 17 := TwigColor.trial code labels 8 0 (zero 1 []) (one 19 (zero 1 (one 6 (zero 1 (one 2 (zero 8 []))))))
theorem e178275 : Go M 61 c178214 c178275 := by
  unfold Go
  decide +kernel

def c178551 : Tape 17 := gate (8+0+2) 4 (zero 1 []) (one 19 (zero 1 (one 6 (zero 1 (one 2 (zero 8 []))))))
theorem e178551 : Go M 276 c178275 c178551 :=
  skip 8 0 4 276 (zero 1 []) (one 19 (zero 1 (one 6 (zero 1 (one 2 (zero 8 [])))))) (by decide +kernel)

theorem g178551 : Go M 8420 c170131 c178551 :=
  (((((((((((e170174.plus e171810).plus e171829).plus e175265).plus e175367).plus e175810).plus e175848).plus e176882).plus e176902).plus e178214).plus e178275).plus e178551).time (by decide +kernel)
theorem p178551 : run M (blank 0) 178551=some (view c178551) :=
  extendPath p170131 g178551 (by decide)

def c178584 : Tape 17 := TwigColor.trial code labels 7 0 (zero 1 []) (one 20 (zero 1 (one 6 (zero 1 (one 2 (zero 8 []))))))
theorem e178584 : Go M 33 c178551 c178584 := by
  unfold Go
  decide +kernel

def c178934 : Tape 17 := gate (7+0+2) 2 (zero 1 []) (one 20 (zero 1 (one 6 (zero 1 (one 2 (zero 8 []))))))
theorem e178934 : Go M 350 c178584 c178934 :=
  skip 7 0 2 350 (zero 1 []) (one 20 (zero 1 (one 6 (zero 1 (one 2 (zero 8 [])))))) (by decide +kernel)

def c179148 : Tape 17 := TwigColor.trial code labels 5 0 (zero 1 []) (one 22 (zero 1 (one 6 (zero 1 (one 2 (zero 8 []))))))
theorem e179148 : Go M 214 c178934 c179148 := by
  unfold Go
  decide +kernel

def c179454 : Tape 17 := gate (5+0+2) 0 (zero 1 []) (one 22 (zero 1 (one 6 (zero 1 (one 2 (zero 8 []))))))
theorem e179454 : Go M 306 c179148 c179454 :=
  skip 5 0 0 306 (zero 1 []) (one 22 (zero 1 (one 6 (zero 1 (one 2 (zero 8 [])))))) (by decide +kernel)

def c179477 : Tape 17 := TwigColor.trial code labels 19 0 (one 8 (zero 2 [])) (one 6 (zero 1 (one 2 (zero 8 []))))
theorem e179477 : Go M 23 c179454 c179477 := by
  unfold Go
  decide +kernel

def c182741 : Tape 17 := gate (19+0+2) 6 (one 8 (zero 2 [])) (one 6 (zero 1 (one 2 (zero 8 []))))
theorem e182741 : Go M 3264 c179477 c182741 :=
  skip 19 0 6 3264 (one 8 (zero 2 [])) (one 6 (zero 1 (one 2 (zero 8 [])))) (by decide +kernel)

def c183044 : Tape 17 := TwigColor.trial code labels 20 0 (one 6 (zero 2 [])) (one 7 (zero 1 (one 2 (zero 8 []))))
theorem e183044 : Go M 303 c182741 c183044 := by
  unfold Go
  decide +kernel

def c185322 : Tape 17 := gate (20+0+2) 10 (one 6 (zero 2 [])) (one 7 (zero 1 (one 2 (zero 8 []))))
theorem e185322 : Go M 2278 c183044 c185322 :=
  skip 20 0 10 2278 (one 6 (zero 2 [])) (one 7 (zero 1 (one 2 (zero 8 [])))) (by decide +kernel)

def c185481 : Tape 17 := TwigColor.trial code labels 21 0 (one 4 (zero 2 [])) (one 8 (zero 1 (one 2 (zero 8 []))))
theorem e185481 : Go M 159 c185322 c185481 := by
  unfold Go
  decide +kernel

def c193513 : Tape 17 := gate (21+0+2) 0 (one 4 (zero 2 [])) (one 8 (zero 1 (one 2 (zero 8 []))))
theorem e193513 : Go M 8032 c185481 c193513 :=
  skip 21 0 0 8032 (one 4 (zero 2 [])) (one 8 (zero 1 (one 2 (zero 8 [])))) (by decide +kernel)

def c193522 : Tape 17 := TwigColor.trial code labels 5 0 (one 24 (zero 1 (one 4 (zero 2 [])))) (one 2 (zero 8 []))
theorem e193522 : Go M 9 c193513 c193522 := by
  unfold Go
  decide +kernel

def c193828 : Tape 17 := gate (5+0+2) 0 (one 24 (zero 1 (one 4 (zero 2 [])))) (one 2 (zero 8 []))
theorem e193828 : Go M 306 c193522 c193828 :=
  skip 5 0 0 306 (one 24 (zero 1 (one 4 (zero 2 [])))) (one 2 (zero 8 [])) (by decide +kernel)

theorem g193828 : Go M 15277 c178551 c193828 :=
  (((((((((((e178584.plus e178934).plus e179148).plus e179454).plus e179477).plus e182741).plus e183044).plus e185322).plus e185481).plus e193513).plus e193522).plus e193828).time (by decide +kernel)
theorem p193828 : run M (blank 0) 193828=some (view c193828) :=
  extendPath p178551 g193828 (by decide)

def c193922 : Tape 17 := TwigColor.trial code labels 21 0 (one 3 (zero 2 [])) (one 8 (zero 1 (one 4 (zero 1 (one 1 (zero 5 []))))))
theorem e193922 : Go M 94 c193828 c193922 := by
  unfold Go
  decide +kernel

def c201954 : Tape 17 := gate (21+0+2) 0 (one 3 (zero 2 [])) (one 8 (zero 1 (one 4 (zero 1 (one 1 (zero 5 []))))))
theorem e201954 : Go M 8032 c193922 c201954 :=
  skip 21 0 0 8032 (one 3 (zero 2 [])) (one 8 (zero 1 (one 4 (zero 1 (one 1 (zero 5 [])))))) (by decide +kernel)

def c201963 : Tape 17 := TwigColor.trial code labels 5 0 (one 24 (zero 1 (one 3 (zero 2 [])))) (one 4 (zero 1 (one 1 (zero 5 []))))
theorem e201963 : Go M 9 c201954 c201963 := by
  unfold Go
  decide +kernel

def c202269 : Tape 17 := gate (5+0+2) 0 (one 24 (zero 1 (one 3 (zero 2 [])))) (one 4 (zero 1 (one 1 (zero 5 []))))
theorem e202269 : Go M 306 c201963 c202269 :=
  skip 5 0 0 306 (one 24 (zero 1 (one 3 (zero 2 [])))) (one 4 (zero 1 (one 1 (zero 5 [])))) (by decide +kernel)

def c202508 : Tape 17 := TwigColor.trial code labels 23 0 (zero 1 []) (one 9 (zero 1 (one 8 (zero 1 (one 1 (zero 2 []))))))
theorem e202508 : Go M 239 c202269 c202508 := by
  unfold Go
  decide +kernel

def c209790 : Tape 17 := gate (23+0+2) 4 (zero 1 []) (one 9 (zero 1 (one 8 (zero 1 (one 1 (zero 2 []))))))
theorem e209790 : Go M 7282 c202508 c209790 :=
  skip 23 0 4 7282 (zero 1 []) (one 9 (zero 1 (one 8 (zero 1 (one 1 (zero 2 [])))))) (by decide +kernel)

def c209853 : Tape 17 := TwigColor.trial code labels 22 0 (zero 1 []) (one 10 (zero 1 (one 8 (zero 1 (one 1 (zero 2 []))))))
theorem e209853 : Go M 63 c209790 c209853 := by
  unfold Go
  decide +kernel

def c212754 : Tape 17 := gate (22+0+2) 11 (zero 1 []) (one 10 (zero 1 (one 8 (zero 1 (one 1 (zero 2 []))))))
theorem e212754 : Go M 2901 c209853 c212754 :=
  skip 22 0 11 2901 (zero 1 []) (one 10 (zero 1 (one 8 (zero 1 (one 1 (zero 2 [])))))) (by decide +kernel)

def c212822 : Tape 17 := TwigColor.trial code labels 21 0 (zero 1 []) (one 11 (zero 1 (one 8 (zero 1 (one 1 (zero 2 []))))))
theorem e212822 : Go M 68 c212754 c212822 := by
  unfold Go
  decide +kernel

def c220854 : Tape 17 := gate (21+0+2) 0 (zero 1 []) (one 11 (zero 1 (one 8 (zero 1 (one 1 (zero 2 []))))))
theorem e220854 : Go M 8032 c212822 c220854 :=
  skip 21 0 0 8032 (zero 1 []) (one 11 (zero 1 (one 8 (zero 1 (one 1 (zero 2 [])))))) (by decide +kernel)

def c220866 : Tape 17 := TwigColor.trial code labels 8 0 (one 24 (zero 2 [])) (one 8 (zero 1 (one 1 (zero 2 []))))
theorem e220866 : Go M 12 c220854 c220866 := by
  unfold Go
  decide +kernel

def c221142 : Tape 17 := gate (8+0+2) 4 (one 24 (zero 2 [])) (one 8 (zero 1 (one 1 (zero 2 []))))
theorem e221142 : Go M 276 c220866 c221142 :=
  skip 8 0 4 276 (one 24 (zero 2 [])) (one 8 (zero 1 (one 1 (zero 2 [])))) (by decide +kernel)

theorem g221142 : Go M 27314 c193828 c221142 :=
  (((((((((((e193922.plus e201954).plus e201963).plus e202269).plus e202508).plus e209790).plus e209853).plus e212754).plus e212822).plus e220854).plus e220866).plus e221142).time (by decide +kernel)
theorem p221142 : run M (blank 0) 221142=some (view c221142) :=
  extendPath p193828 g221142 (by decide)

def c221215 : Tape 17 := TwigColor.trial code labels 20 0 (zero 1 []) (one 11 (zero 1 (one 9 (zero 1 (one 1 (zero 2 []))))))
theorem e221215 : Go M 73 c221142 c221215 := by
  unfold Go
  decide +kernel

def c223493 : Tape 17 := gate (20+0+2) 10 (zero 1 []) (one 11 (zero 1 (one 9 (zero 1 (one 1 (zero 2 []))))))
theorem e223493 : Go M 2278 c221215 c223493 :=
  skip 20 0 10 2278 (zero 1 []) (one 11 (zero 1 (one 9 (zero 1 (one 1 (zero 2 [])))))) (by decide +kernel)

def c223556 : Tape 17 := TwigColor.trial code labels 19 0 (zero 1 []) (one 12 (zero 1 (one 9 (zero 1 (one 1 (zero 2 []))))))
theorem e223556 : Go M 63 c223493 c223556 := by
  unfold Go
  decide +kernel

def c226820 : Tape 17 := gate (19+0+2) 6 (zero 1 []) (one 12 (zero 1 (one 9 (zero 1 (one 1 (zero 2 []))))))
theorem e226820 : Go M 3264 c223556 c226820 :=
  skip 19 0 6 3264 (zero 1 []) (one 12 (zero 1 (one 9 (zero 1 (one 1 (zero 2 [])))))) (by decide +kernel)

def c226877 : Tape 17 := TwigColor.trial code labels 18 0 (zero 1 []) (one 13 (zero 1 (one 9 (zero 1 (one 1 (zero 2 []))))))
theorem e226877 : Go M 57 c226820 c226877 := by
  unfold Go
  decide +kernel

def c228628 : Tape 17 := gate (18+0+2) 9 (zero 1 []) (one 13 (zero 1 (one 9 (zero 1 (one 1 (zero 2 []))))))
theorem e228628 : Go M 1751 c226877 c228628 :=
  skip 18 0 9 1751 (zero 1 []) (one 13 (zero 1 (one 9 (zero 1 (one 1 (zero 2 [])))))) (by decide +kernel)

def c228686 : Tape 17 := TwigColor.trial code labels 17 0 (zero 1 []) (one 14 (zero 1 (one 9 (zero 1 (one 1 (zero 2 []))))))
theorem e228686 : Go M 58 c228628 c228686 := by
  unfold Go
  decide +kernel

def c233374 : Tape 17 := gate (17+0+2) 0 (zero 1 []) (one 14 (zero 1 (one 9 (zero 1 (one 1 (zero 2 []))))))
theorem e233374 : Go M 4688 c228686 c233374 :=
  skip 17 0 0 4688 (zero 1 []) (one 14 (zero 1 (one 9 (zero 1 (one 1 (zero 2 [])))))) (by decide +kernel)

def c233389 : Tape 17 := TwigColor.trial code labels 11 0 (one 20 (zero 2 [])) (one 9 (zero 1 (one 1 (zero 2 []))))
theorem e233389 : Go M 15 c233374 c233389 := by
  unfold Go
  decide +kernel

def c235025 : Tape 17 := gate (11+0+2) 0 (one 20 (zero 2 [])) (one 9 (zero 1 (one 1 (zero 2 []))))
theorem e235025 : Go M 1636 c233389 c235025 :=
  skip 11 0 0 1636 (one 20 (zero 2 [])) (one 9 (zero 1 (one 1 (zero 2 [])))) (by decide +kernel)

def c235271 : Tape 17 := TwigColor.trial code labels 16 0 (zero 1 []) (one 14 (zero 1 (one 9 (zero 1 (one 2 (zero 2 []))))))
theorem e235271 : Go M 246 c235025 c235271 := by
  unfold Go
  decide +kernel

def c236583 : Tape 17 := gate (16+0+2) 8 (zero 1 []) (one 14 (zero 1 (one 9 (zero 1 (one 2 (zero 2 []))))))
theorem e236583 : Go M 1312 c235271 c236583 :=
  skip 16 0 8 1312 (zero 1 []) (one 14 (zero 1 (one 9 (zero 1 (one 2 (zero 2 [])))))) (by decide +kernel)

theorem g236583 : Go M 15441 c221142 c236583 :=
  (((((((((((e221215.plus e223493).plus e223556).plus e226820).plus e226877).plus e228628).plus e228686).plus e233374).plus e233389).plus e235025).plus e235271).plus e236583).time (by decide +kernel)
theorem p236583 : run M (blank 0) 236583=some (view c236583) :=
  extendPath p221142 g236583 (by decide)

def c236636 : Tape 17 := TwigColor.trial code labels 15 0 (zero 1 []) (one 15 (zero 1 (one 9 (zero 1 (one 2 (zero 2 []))))))
theorem e236636 : Go M 53 c236583 c236636 := by
  unfold Go
  decide +kernel

def c240072 : Tape 17 := gate (15+0+2) 0 (zero 1 []) (one 15 (zero 1 (one 9 (zero 1 (one 2 (zero 2 []))))))
theorem e240072 : Go M 3436 c236636 c240072 :=
  skip 15 0 0 3436 (zero 1 []) (one 15 (zero 1 (one 9 (zero 1 (one 2 (zero 2 [])))))) (by decide +kernel)

def c240088 : Tape 17 := TwigColor.trial code labels 12 0 (one 18 (zero 2 [])) (one 9 (zero 1 (one 2 (zero 2 []))))
theorem e240088 : Go M 16 c240072 c240088 := by
  unfold Go
  decide +kernel

def c240754 : Tape 17 := gate (12+0+2) 6 (one 18 (zero 2 [])) (one 9 (zero 1 (one 2 (zero 2 []))))
theorem e240754 : Go M 666 c240088 c240754 :=
  skip 12 0 6 666 (one 18 (zero 2 [])) (one 9 (zero 1 (one 2 (zero 2 [])))) (by decide +kernel)

def c240821 : Tape 17 := TwigColor.trial code labels 14 0 (zero 1 []) (one 15 (zero 1 (one 10 (zero 1 (one 2 (zero 2 []))))))
theorem e240821 : Go M 67 c240754 c240821 := by
  unfold Go
  decide +kernel

def c241774 : Tape 17 := gate (14+0+2) 7 (zero 1 []) (one 15 (zero 1 (one 10 (zero 1 (one 2 (zero 2 []))))))
theorem e241774 : Go M 953 c240821 c241774 :=
  skip 14 0 7 953 (zero 1 []) (one 15 (zero 1 (one 10 (zero 1 (one 2 (zero 2 [])))))) (by decide +kernel)

def c241822 : Tape 17 := TwigColor.trial code labels 13 0 (zero 1 []) (one 16 (zero 1 (one 10 (zero 1 (one 2 (zero 2 []))))))
theorem e241822 : Go M 48 c241774 c241822 := by
  unfold Go
  decide +kernel

def c243134 : Tape 17 := gate (13+0+2) 4 (zero 1 []) (one 16 (zero 1 (one 10 (zero 1 (one 2 (zero 2 []))))))
theorem e243134 : Go M 1312 c241822 c243134 :=
  skip 13 0 4 1312 (zero 1 []) (one 16 (zero 1 (one 10 (zero 1 (one 2 (zero 2 [])))))) (by decide +kernel)

def c243177 : Tape 17 := TwigColor.trial code labels 12 0 (zero 1 []) (one 17 (zero 1 (one 10 (zero 1 (one 2 (zero 2 []))))))
theorem e243177 : Go M 43 c243134 c243177 := by
  unfold Go
  decide +kernel

def c243843 : Tape 17 := gate (12+0+2) 6 (zero 1 []) (one 17 (zero 1 (one 10 (zero 1 (one 2 (zero 2 []))))))
theorem e243843 : Go M 666 c243177 c243843 :=
  skip 12 0 6 666 (zero 1 []) (one 17 (zero 1 (one 10 (zero 1 (one 2 (zero 2 [])))))) (by decide +kernel)

def c243886 : Tape 17 := TwigColor.trial code labels 11 0 (zero 1 []) (one 18 (zero 1 (one 10 (zero 1 (one 2 (zero 2 []))))))
theorem e243886 : Go M 43 c243843 c243886 := by
  unfold Go
  decide +kernel

def c245522 : Tape 17 := gate (11+0+2) 0 (zero 1 []) (one 18 (zero 1 (one 10 (zero 1 (one 2 (zero 2 []))))))
theorem e245522 : Go M 1636 c243886 c245522 :=
  skip 11 0 0 1636 (zero 1 []) (one 18 (zero 1 (one 10 (zero 1 (one 2 (zero 2 [])))))) (by decide +kernel)

theorem g245522 : Go M 8939 c236583 c245522 :=
  (((((((((((e236636.plus e240072).plus e240088).plus e240754).plus e240821).plus e241774).plus e241822).plus e243134).plus e243177).plus e243843).plus e243886).plus e245522).time (by decide +kernel)
theorem p245522 : run M (blank 0) 245522=some (view c245522) :=
  extendPath p236583 g245522 (by decide)

def c245541 : Tape 17 := TwigColor.trial code labels 15 0 (one 14 (zero 2 [])) (one 10 (zero 1 (one 2 (zero 2 []))))
theorem e245541 : Go M 19 c245522 c245541 := by
  unfold Go
  decide +kernel

def c248977 : Tape 17 := gate (15+0+2) 0 (one 14 (zero 2 [])) (one 10 (zero 1 (one 2 (zero 2 []))))
theorem e248977 : Go M 3436 c245541 c248977 :=
  skip 15 0 0 3436 (one 14 (zero 2 [])) (one 10 (zero 1 (one 2 (zero 2 [])))) (by decide +kernel)

def c248988 : Tape 17 := TwigColor.trial code labels 7 0 (one 18 (zero 1 (one 14 (zero 2 [])))) (one 2 (zero 2 []))
theorem e248988 : Go M 11 c248977 c248988 := by
  unfold Go
  decide +kernel

def c249338 : Tape 17 := gate (7+0+2) 2 (one 18 (zero 1 (one 14 (zero 2 [])))) (one 2 (zero 2 []))
theorem e249338 : Go M 350 c248988 c249338 :=
  skip 7 0 2 350 (one 18 (zero 1 (one 14 (zero 2 [])))) (one 2 (zero 2 [])) (by decide +kernel)

def c249409 : Tape 17 := TwigColor.trial code labels 10 0 (zero 1 []) (one 18 (zero 1 (one 10 (zero 1 (one 3 (zero 2 []))))))
theorem e249409 : Go M 71 c249338 c249409 := by
  unfold Go
  decide +kernel

def c249852 : Tape 17 := gate (10+0+2) 5 (zero 1 []) (one 18 (zero 1 (one 10 (zero 1 (one 3 (zero 2 []))))))
theorem e249852 : Go M 443 c249409 c249852 :=
  skip 10 0 5 443 (zero 1 []) (one 18 (zero 1 (one 10 (zero 1 (one 3 (zero 2 [])))))) (by decide +kernel)

def c249890 : Tape 17 := TwigColor.trial code labels 9 0 (zero 1 []) (one 19 (zero 1 (one 10 (zero 1 (one 3 (zero 2 []))))))
theorem e249890 : Go M 38 c249852 c249890 := by
  unfold Go
  decide +kernel

def c250924 : Tape 17 := gate (9+0+2) 0 (zero 1 []) (one 19 (zero 1 (one 10 (zero 1 (one 3 (zero 2 []))))))
theorem e250924 : Go M 1034 c249890 c250924 :=
  skip 9 0 0 1034 (zero 1 []) (one 19 (zero 1 (one 10 (zero 1 (one 3 (zero 2 [])))))) (by decide +kernel)

def c250944 : Tape 17 := TwigColor.trial code labels 16 0 (one 12 (zero 2 [])) (one 10 (zero 1 (one 3 (zero 2 []))))
theorem e250944 : Go M 20 c250924 c250944 := by
  unfold Go
  decide +kernel

def c252256 : Tape 17 := gate (16+0+2) 8 (one 12 (zero 2 [])) (one 10 (zero 1 (one 3 (zero 2 []))))
theorem e252256 : Go M 1312 c250944 c252256 :=
  skip 16 0 8 1312 (one 12 (zero 2 [])) (one 10 (zero 1 (one 3 (zero 2 [])))) (by decide +kernel)

def c252317 : Tape 17 := TwigColor.trial code labels 8 0 (zero 1 []) (one 19 (zero 1 (one 11 (zero 1 (one 3 (zero 2 []))))))
theorem e252317 : Go M 61 c252256 c252317 := by
  unfold Go
  decide +kernel

def c252593 : Tape 17 := gate (8+0+2) 4 (zero 1 []) (one 19 (zero 1 (one 11 (zero 1 (one 3 (zero 2 []))))))
theorem e252593 : Go M 276 c252317 c252593 :=
  skip 8 0 4 276 (zero 1 []) (one 19 (zero 1 (one 11 (zero 1 (one 3 (zero 2 [])))))) (by decide +kernel)

theorem g252593 : Go M 7071 c245522 c252593 :=
  (((((((((((e245541.plus e248977).plus e248988).plus e249338).plus e249409).plus e249852).plus e249890).plus e250924).plus e250944).plus e252256).plus e252317).plus e252593).time (by decide +kernel)
theorem p252593 : run M (blank 0) 252593=some (view c252593) :=
  extendPath p245522 g252593 (by decide)

def c252626 : Tape 17 := TwigColor.trial code labels 7 0 (zero 1 []) (one 20 (zero 1 (one 11 (zero 1 (one 3 (zero 2 []))))))
theorem e252626 : Go M 33 c252593 c252626 := by
  unfold Go
  decide +kernel

def c252976 : Tape 17 := gate (7+0+2) 2 (zero 1 []) (one 20 (zero 1 (one 11 (zero 1 (one 3 (zero 2 []))))))
theorem e252976 : Go M 350 c252626 c252976 :=
  skip 7 0 2 350 (zero 1 []) (one 20 (zero 1 (one 11 (zero 1 (one 3 (zero 2 [])))))) (by decide +kernel)

def c253190 : Tape 17 := TwigColor.trial code labels 5 0 (zero 1 []) (one 22 (zero 1 (one 11 (zero 1 (one 3 (zero 2 []))))))
theorem e253190 : Go M 214 c252976 c253190 := by
  unfold Go
  decide +kernel

def c253496 : Tape 17 := gate (5+0+2) 0 (zero 1 []) (one 22 (zero 1 (one 11 (zero 1 (one 3 (zero 2 []))))))
theorem e253496 : Go M 306 c253190 c253496 :=
  skip 5 0 0 306 (zero 1 []) (one 22 (zero 1 (one 11 (zero 1 (one 3 (zero 2 [])))))) (by decide +kernel)

def c253519 : Tape 17 := TwigColor.trial code labels 19 0 (one 8 (zero 2 [])) (one 11 (zero 1 (one 3 (zero 2 []))))
theorem e253519 : Go M 23 c253496 c253519 := by
  unfold Go
  decide +kernel

def c256783 : Tape 17 := gate (19+0+2) 6 (one 8 (zero 2 [])) (one 11 (zero 1 (one 3 (zero 2 []))))
theorem e256783 : Go M 3264 c253519 c256783 :=
  skip 19 0 6 3264 (one 8 (zero 2 [])) (one 11 (zero 1 (one 3 (zero 2 [])))) (by decide +kernel)

def c257086 : Tape 17 := TwigColor.trial code labels 20 0 (one 6 (zero 2 [])) (one 12 (zero 1 (one 3 (zero 2 []))))
theorem e257086 : Go M 303 c256783 c257086 := by
  unfold Go
  decide +kernel

def c259364 : Tape 17 := gate (20+0+2) 10 (one 6 (zero 2 [])) (one 12 (zero 1 (one 3 (zero 2 []))))
theorem e259364 : Go M 2278 c257086 c259364 :=
  skip 20 0 10 2278 (one 6 (zero 2 [])) (one 12 (zero 1 (one 3 (zero 2 [])))) (by decide +kernel)

def c259523 : Tape 17 := TwigColor.trial code labels 21 0 (one 4 (zero 2 [])) (one 13 (zero 1 (one 3 (zero 2 []))))
theorem e259523 : Go M 159 c259364 c259523 := by
  unfold Go
  decide +kernel

def c267555 : Tape 17 := gate (21+0+2) 0 (one 4 (zero 2 [])) (one 13 (zero 1 (one 3 (zero 2 []))))
theorem e267555 : Go M 8032 c259523 c267555 :=
  skip 21 0 0 8032 (one 4 (zero 2 [])) (one 13 (zero 1 (one 3 (zero 2 [])))) (by decide +kernel)

def c267569 : Tape 17 := TwigColor.trial code labels 10 0 (one 24 (zero 1 (one 4 (zero 2 [])))) (one 3 (zero 2 []))
theorem e267569 : Go M 14 c267555 c267569 := by
  unfold Go
  decide +kernel

def c268012 : Tape 17 := gate (10+0+2) 5 (one 24 (zero 1 (one 4 (zero 2 [])))) (one 3 (zero 2 []))
theorem e268012 : Go M 443 c267569 c268012 :=
  skip 10 0 5 443 (one 24 (zero 1 (one 4 (zero 2 [])))) (one 3 (zero 2 [])) (by decide +kernel)

theorem g268012 : Go M 15419 c252593 c268012 :=
  (((((((((((e252626.plus e252976).plus e253190).plus e253496).plus e253519).plus e256783).plus e257086).plus e259364).plus e259523).plus e267555).plus e267569).plus e268012).time (by decide +kernel)
theorem p268012 : run M (blank 0) 268012=some (view c268012) :=
  extendPath p252593 g268012 (by decide)

def c268108 : Tape 17 := TwigColor.trial code labels 21 0 (one 3 (zero 2 [])) (one 13 (zero 1 (one 4 (zero 2 []))))
theorem e268108 : Go M 96 c268012 c268108 := by
  unfold Go
  decide +kernel

def c276140 : Tape 17 := gate (21+0+2) 0 (one 3 (zero 2 [])) (one 13 (zero 1 (one 4 (zero 2 []))))
theorem e276140 : Go M 8032 c268108 c276140 :=
  skip 21 0 0 8032 (one 3 (zero 2 [])) (one 13 (zero 1 (one 4 (zero 2 [])))) (by decide +kernel)

def c276154 : Tape 17 := TwigColor.trial code labels 10 0 (one 24 (zero 1 (one 3 (zero 2 [])))) (one 4 (zero 2 []))
theorem e276154 : Go M 14 c276140 c276154 := by
  unfold Go
  decide +kernel

def c276597 : Tape 17 := gate (10+0+2) 5 (one 24 (zero 1 (one 3 (zero 2 [])))) (one 4 (zero 2 []))
theorem e276597 : Go M 443 c276154 c276597 :=
  skip 10 0 5 443 (one 24 (zero 1 (one 3 (zero 2 [])))) (one 4 (zero 2 [])) (by decide +kernel)

def c276744 : Tape 17 := TwigColor.trial code labels 23 0 (zero 1 []) (one 14 (zero 1 (one 5 (zero 2 []))))
theorem e276744 : Go M 147 c276597 c276744 := by
  unfold Go
  decide +kernel

def c284026 : Tape 17 := gate (23+0+2) 4 (zero 1 []) (one 14 (zero 1 (one 5 (zero 2 []))))
theorem e284026 : Go M 7282 c276744 c284026 :=
  skip 23 0 4 7282 (zero 1 []) (one 14 (zero 1 (one 5 (zero 2 [])))) (by decide +kernel)

def c284089 : Tape 17 := TwigColor.trial code labels 22 0 (zero 1 []) (one 15 (zero 1 (one 5 (zero 2 []))))
theorem e284089 : Go M 63 c284026 c284089 := by
  unfold Go
  decide +kernel

def c286990 : Tape 17 := gate (22+0+2) 11 (zero 1 []) (one 15 (zero 1 (one 5 (zero 2 []))))
theorem e286990 : Go M 2901 c284089 c286990 :=
  skip 22 0 11 2901 (zero 1 []) (one 15 (zero 1 (one 5 (zero 2 [])))) (by decide +kernel)

def c287058 : Tape 17 := TwigColor.trial code labels 21 0 (zero 1 []) (one 16 (zero 1 (one 5 (zero 2 []))))
theorem e287058 : Go M 68 c286990 c287058 := by
  unfold Go
  decide +kernel

def c295090 : Tape 17 := gate (21+0+2) 0 (zero 1 []) (one 16 (zero 1 (one 5 (zero 2 []))))
theorem e295090 : Go M 8032 c287058 c295090 :=
  skip 21 0 0 8032 (zero 1 []) (one 16 (zero 1 (one 5 (zero 2 [])))) (by decide +kernel)

def c295107 : Tape 17 := TwigColor.trial code labels 13 0 (one 24 (zero 2 [])) (one 5 (zero 2 []))
theorem e295107 : Go M 17 c295090 c295107 := by
  unfold Go
  decide +kernel

def c296419 : Tape 17 := gate (13+0+2) 4 (one 24 (zero 2 [])) (one 5 (zero 2 []))
theorem e296419 : Go M 1312 c295107 c296419 :=
  skip 13 0 4 1312 (one 24 (zero 2 [])) (one 5 (zero 2 [])) (by decide +kernel)

theorem g296419 : Go M 28407 c268012 c296419 :=
  (((((((((((e268108.plus e276140).plus e276154).plus e276597).plus e276744).plus e284026).plus e284089).plus e286990).plus e287058).plus e295090).plus e295107).plus e296419).time (by decide +kernel)
theorem p296419 : run M (blank 0) 296419=some (view c296419) :=
  extendPath p268012 g296419 (by decide)

def c296497 : Tape 17 := TwigColor.trial code labels 20 0 (zero 1 []) (one 16 (zero 1 (one 6 (zero 2 []))))
theorem e296497 : Go M 78 c296419 c296497 := by
  unfold Go
  decide +kernel

def c298775 : Tape 17 := gate (20+0+2) 10 (zero 1 []) (one 16 (zero 1 (one 6 (zero 2 []))))
theorem e298775 : Go M 2278 c296497 c298775 :=
  skip 20 0 10 2278 (zero 1 []) (one 16 (zero 1 (one 6 (zero 2 [])))) (by decide +kernel)

def c298838 : Tape 17 := TwigColor.trial code labels 19 0 (zero 1 []) (one 17 (zero 1 (one 6 (zero 2 []))))
theorem e298838 : Go M 63 c298775 c298838 := by
  unfold Go
  decide +kernel

def c302102 : Tape 17 := gate (19+0+2) 6 (zero 1 []) (one 17 (zero 1 (one 6 (zero 2 []))))
theorem e302102 : Go M 3264 c298838 c302102 :=
  skip 19 0 6 3264 (zero 1 []) (one 17 (zero 1 (one 6 (zero 2 [])))) (by decide +kernel)

def c302159 : Tape 17 := TwigColor.trial code labels 18 0 (zero 1 []) (one 18 (zero 1 (one 6 (zero 2 []))))
theorem e302159 : Go M 57 c302102 c302159 := by
  unfold Go
  decide +kernel

def c303910 : Tape 17 := gate (18+0+2) 9 (zero 1 []) (one 18 (zero 1 (one 6 (zero 2 []))))
theorem e303910 : Go M 1751 c302159 c303910 :=
  skip 18 0 9 1751 (zero 1 []) (one 18 (zero 1 (one 6 (zero 2 [])))) (by decide +kernel)

def c303968 : Tape 17 := TwigColor.trial code labels 17 0 (zero 1 []) (one 19 (zero 1 (one 6 (zero 2 []))))
theorem e303968 : Go M 58 c303910 c303968 := by
  unfold Go
  decide +kernel

def c308656 : Tape 17 := gate (17+0+2) 0 (zero 1 []) (one 19 (zero 1 (one 6 (zero 2 []))))
theorem e308656 : Go M 4688 c303968 c308656 :=
  skip 17 0 0 4688 (zero 1 []) (one 19 (zero 1 (one 6 (zero 2 [])))) (by decide +kernel)

def c308676 : Tape 17 := TwigColor.trial code labels 16 0 (one 20 (zero 2 [])) (one 6 (zero 2 []))
theorem e308676 : Go M 20 c308656 c308676 := by
  unfold Go
  decide +kernel

def c309988 : Tape 17 := gate (16+0+2) 8 (one 20 (zero 2 [])) (one 6 (zero 2 []))
theorem e309988 : Go M 1312 c308676 c309988 :=
  skip 16 0 8 1312 (one 20 (zero 2 [])) (one 6 (zero 2 [])) (by decide +kernel)

def c310065 : Tape 17 := TwigColor.trial code labels 16 0 (zero 1 []) (one 19 (zero 1 (one 7 (zero 2 []))))
theorem e310065 : Go M 77 c309988 c310065 := by
  unfold Go
  decide +kernel

def c311377 : Tape 17 := gate (16+0+2) 8 (zero 1 []) (one 19 (zero 1 (one 7 (zero 2 []))))
theorem e311377 : Go M 1312 c310065 c311377 :=
  skip 16 0 8 1312 (zero 1 []) (one 19 (zero 1 (one 7 (zero 2 [])))) (by decide +kernel)

theorem g311377 : Go M 14958 c296419 c311377 :=
  (((((((((((e296497.plus e298775).plus e298838).plus e302102).plus e302159).plus e303910).plus e303968).plus e308656).plus e308676).plus e309988).plus e310065).plus e311377).time (by decide +kernel)
theorem p311377 : run M (blank 0) 311377=some (view c311377) :=
  extendPath p296419 g311377 (by decide)

def c311430 : Tape 17 := TwigColor.trial code labels 15 0 (zero 1 []) (one 20 (zero 1 (one 7 (zero 2 []))))
theorem e311430 : Go M 53 c311377 c311430 := by
  unfold Go
  decide +kernel

def c314866 : Tape 17 := gate (15+0+2) 0 (zero 1 []) (one 20 (zero 1 (one 7 (zero 2 []))))
theorem e314866 : Go M 3436 c311430 c314866 :=
  skip 15 0 0 3436 (zero 1 []) (one 20 (zero 1 (one 7 (zero 2 [])))) (by decide +kernel)

def c314887 : Tape 17 := TwigColor.trial code labels 17 0 (one 18 (zero 2 [])) (one 7 (zero 2 []))
theorem e314887 : Go M 21 c314866 c314887 := by
  unfold Go
  decide +kernel

def c319575 : Tape 17 := gate (17+0+2) 0 (one 18 (zero 2 [])) (one 7 (zero 2 []))
theorem e319575 : Go M 4688 c314887 c319575 :=
  skip 17 0 0 4688 (one 18 (zero 2 [])) (one 7 (zero 2 [])) (by decide +kernel)

def c319737 : Tape 17 := TwigColor.trial code labels 14 0 (zero 1 []) (one 20 (zero 1 (one 8 (zero 2 []))))
theorem e319737 : Go M 162 c319575 c319737 := by
  unfold Go
  decide +kernel

def c320690 : Tape 17 := gate (14+0+2) 7 (zero 1 []) (one 20 (zero 1 (one 8 (zero 2 []))))
theorem e320690 : Go M 953 c319737 c320690 :=
  skip 14 0 7 953 (zero 1 []) (one 20 (zero 1 (one 8 (zero 2 [])))) (by decide +kernel)

def c320738 : Tape 17 := TwigColor.trial code labels 13 0 (zero 1 []) (one 21 (zero 1 (one 8 (zero 2 []))))
theorem e320738 : Go M 48 c320690 c320738 := by
  unfold Go
  decide +kernel

def c322050 : Tape 17 := gate (13+0+2) 4 (zero 1 []) (one 21 (zero 1 (one 8 (zero 2 []))))
theorem e322050 : Go M 1312 c320738 c322050 :=
  skip 13 0 4 1312 (zero 1 []) (one 21 (zero 1 (one 8 (zero 2 [])))) (by decide +kernel)

def c322093 : Tape 17 := TwigColor.trial code labels 12 0 (zero 1 []) (one 22 (zero 1 (one 8 (zero 2 []))))
theorem e322093 : Go M 43 c322050 c322093 := by
  unfold Go
  decide +kernel

def c322759 : Tape 17 := gate (12+0+2) 6 (zero 1 []) (one 22 (zero 1 (one 8 (zero 2 []))))
theorem e322759 : Go M 666 c322093 c322759 :=
  skip 12 0 6 666 (zero 1 []) (one 22 (zero 1 (one 8 (zero 2 [])))) (by decide +kernel)

def c322802 : Tape 17 := TwigColor.trial code labels 11 0 (zero 1 []) (one 23 (zero 1 (one 8 (zero 2 []))))
theorem e322802 : Go M 43 c322759 c322802 := by
  unfold Go
  decide +kernel

def c324438 : Tape 17 := gate (11+0+2) 0 (zero 1 []) (one 23 (zero 1 (one 8 (zero 2 []))))
theorem e324438 : Go M 1636 c322802 c324438 :=
  skip 11 0 0 1636 (zero 1 []) (one 23 (zero 1 (one 8 (zero 2 [])))) (by decide +kernel)

theorem g324438 : Go M 13061 c311377 c324438 :=
  (((((((((((e311430.plus e314866).plus e314887).plus e319575).plus e319737).plus e320690).plus e320738).plus e322050).plus e322093).plus e322759).plus e322802).plus e324438).time (by decide +kernel)
theorem p324438 : run M (blank 0) 324438=some (view c324438) :=
  extendPath p311377 g324438 (by decide)

def c324462 : Tape 17 := TwigColor.trial code labels 20 0 (one 14 (zero 2 [])) (one 8 (zero 2 []))
theorem e324462 : Go M 24 c324438 c324462 := by
  unfold Go
  decide +kernel

def c326740 : Tape 17 := gate (20+0+2) 10 (one 14 (zero 2 [])) (one 8 (zero 2 []))
theorem e326740 : Go M 2278 c324462 c326740 :=
  skip 20 0 10 2278 (one 14 (zero 2 [])) (one 8 (zero 2 [])) (by decide +kernel)

def c326811 : Tape 17 := TwigColor.trial code labels 10 0 (zero 1 []) (one 23 (zero 1 (one 9 (zero 2 []))))
theorem e326811 : Go M 71 c326740 c326811 := by
  unfold Go
  decide +kernel

def c327254 : Tape 17 := gate (10+0+2) 5 (zero 1 []) (one 23 (zero 1 (one 9 (zero 2 []))))
theorem e327254 : Go M 443 c326811 c327254 :=
  skip 10 0 5 443 (zero 1 []) (one 23 (zero 1 (one 9 (zero 2 [])))) (by decide +kernel)

def c327292 : Tape 17 := TwigColor.trial code labels 9 0 (zero 1 []) (one 24 (zero 1 (one 9 (zero 2 []))))
theorem e327292 : Go M 38 c327254 c327292 := by
  unfold Go
  decide +kernel

def c328326 : Tape 17 := gate (9+0+2) 0 (zero 1 []) (one 24 (zero 1 (one 9 (zero 2 []))))
theorem e328326 : Go M 1034 c327292 c328326 :=
  skip 9 0 0 1034 (zero 1 []) (one 24 (zero 1 (one 9 (zero 2 [])))) (by decide +kernel)

def c328351 : Tape 17 := TwigColor.trial code labels 21 0 (one 12 (zero 2 [])) (one 9 (zero 2 []))
theorem e328351 : Go M 25 c328326 c328351 := by
  unfold Go
  decide +kernel

def c336383 : Tape 17 := gate (21+0+2) 0 (one 12 (zero 2 [])) (one 9 (zero 2 []))
theorem e336383 : Go M 8032 c328351 c336383 :=
  skip 21 0 0 8032 (one 12 (zero 2 [])) (one 9 (zero 2 [])) (by decide +kernel)

def c336621 : Tape 17 := TwigColor.trial code labels 8 0 (zero 1 []) (one 24 (zero 1 (one 10 (zero 2 []))))
theorem e336621 : Go M 238 c336383 c336621 := by
  unfold Go
  decide +kernel

def c336897 : Tape 17 := gate (8+0+2) 4 (zero 1 []) (one 24 (zero 1 (one 10 (zero 2 []))))
theorem e336897 : Go M 276 c336621 c336897 :=
  skip 8 0 4 276 (zero 1 []) (one 24 (zero 1 (one 10 (zero 2 [])))) (by decide +kernel)

def c336930 : Tape 17 := TwigColor.trial code labels 7 0 (zero 1 []) (one 25 (zero 1 (one 10 (zero 2 []))))
theorem e336930 : Go M 33 c336897 c336930 := by
  unfold Go
  decide +kernel

def c337280 : Tape 17 := gate (7+0+2) 2 (zero 1 []) (one 25 (zero 1 (one 10 (zero 2 []))))
theorem e337280 : Go M 350 c336930 c337280 :=
  skip 7 0 2 350 (zero 1 []) (one 25 (zero 1 (one 10 (zero 2 [])))) (by decide +kernel)

theorem g337280 : Go M 12842 c324438 c337280 :=
  (((((((((((e324462.plus e326740).plus e326811).plus e327254).plus e327292).plus e328326).plus e328351).plus e336383).plus e336621).plus e336897).plus e336930).plus e337280).time (by decide +kernel)
theorem p337280 : run M (blank 0) 337280=some (view c337280) :=
  extendPath p324438 g337280 (by decide)

def c337494 : Tape 17 := TwigColor.trial code labels 5 0 (zero 1 []) (one 27 (zero 1 (one 10 (zero 2 []))))
theorem e337494 : Go M 214 c337280 c337494 := by
  unfold Go
  decide +kernel

def c337800 : Tape 17 := gate (5+0+2) 0 (zero 1 []) (one 27 (zero 1 (one 10 (zero 2 []))))
theorem e337800 : Go M 306 c337494 c337800 :=
  skip 5 0 0 306 (zero 1 []) (one 27 (zero 1 (one 10 (zero 2 [])))) (by decide +kernel)

def c337828 : Tape 17 := TwigColor.trial code labels 24 0 (one 8 (zero 2 [])) (one 10 (zero 2 []))
theorem e337828 : Go M 28 c337800 c337828 := by
  unfold Go
  decide +kernel

def c341456 : Tape 17 := gate (24+0+2) 12 (one 8 (zero 2 [])) (one 10 (zero 2 []))
theorem e341456 : Go M 3628 c337828 c341456 :=
  skip 24 0 12 3628 (one 8 (zero 2 [])) (one 10 (zero 2 [])) (by decide +kernel)

def c341775 : Tape 17 := TwigColor.trial code labels 25 0 (one 6 (zero 2 [])) (one 11 (zero 2 []))
theorem e341775 : Go M 319 c341456 c341775 := by
  unfold Go
  decide +kernel

def c348329 : Tape 17 := gate (25+0+2) 8 (one 6 (zero 2 [])) (one 11 (zero 2 []))
theorem e348329 : Go M 6554 c341775 c348329 :=
  skip 25 0 8 6554 (one 6 (zero 2 [])) (one 11 (zero 2 [])) (by decide +kernel)

def c348496 : Tape 17 := TwigColor.trial code labels 26 0 (one 4 (zero 2 [])) (one 12 (zero 2 []))
theorem e348496 : Go M 167 c348329 c348496 := by
  unfold Go
  decide +kernel

def c352963 : Tape 17 := gate (26+0+2) 13 (one 4 (zero 2 [])) (one 12 (zero 2 []))
theorem e352963 : Go M 4467 c348496 c352963 :=
  skip 26 0 13 4467 (one 4 (zero 2 [])) (one 12 (zero 2 [])) (by decide +kernel)

def c353061 : Tape 17 := TwigColor.trial code labels 26 0 (one 3 (zero 2 [])) (one 13 (zero 2 []))
theorem e353061 : Go M 98 c352963 c353061 := by
  unfold Go
  decide +kernel

def c357528 : Tape 17 := gate (26+0+2) 13 (one 3 (zero 2 [])) (one 13 (zero 2 []))
theorem e357528 : Go M 4467 c353061 c357528 :=
  skip 26 0 13 4467 (one 3 (zero 2 [])) (one 13 (zero 2 [])) (by decide +kernel)

def c357623 : Tape 17 := pair 30 14 [] []
theorem e357623 : Go M 95 c357528 c357623 := by
  unfold Go
  decide +kernel

theorem g357623 : Go M 20343 c337280 c357623 :=
  ((((((((((e337494.plus e337800).plus e337828).plus e341456).plus e341775).plus e348329).plus e348496).plus e352963).plus e353061).plus e357528).plus e357623).time (by decide +kernel)
theorem p357623 : run M (blank 0) 357623=some (view c357623) :=
  extendPath p337280 g357623 (by decide)

end TM17.Braid.Switch
#print axioms TM17.Braid.Switch.p12267
#print axioms TM17.Braid.Switch.p357623
