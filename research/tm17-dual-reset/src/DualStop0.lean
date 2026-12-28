import DualHalt
import DualSteps0
import DualSteps1
import DualSteps2
import DualSteps3
import DualSteps4
import DualSteps5
import DualSteps6
-- Generated certificates. All transitions are checked by the kernel.
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 12000000
namespace TM17.Dual.Reset

theorem caseHX (q : Slot) : Answer (none,q) (some 0) := by
  refine Path.close (b := f0) ?_ rfl rfl rfl
  rw [←firstView]
  exact Path.empty _ _

theorem case0LCX (q : Slot) : Answer (some (false,false,2),q) (some 3) := by
  let o : Hole := (some (false,false,2),q)
  refine Path.close (b := f3) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2) (cert o 1 f0 f1 rfl) ?_
  refine Path.join (m := 1) (quiet o gf1) ?_
  exact (quiet o gf2)

theorem case0LFX (q : Slot) : Answer (some (false,false,5),q) (some 2786) := by
  let o : Hole := (some (false,false,5),q)
  refine Path.close (b := f17) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2785) (cert o 1 f0 f4 rfl) ?_
  refine Path.join (m := 2784) (quiet o gf4) ?_
  refine Path.join (m := 2783) (quiet o gf5) ?_
  refine Path.join (m := 2718) (quiet o gf6) ?_
  refine Path.join (m := 2238) (quiet o gf7) ?_
  refine Path.join (m := 1758) (quiet o gf8) ?_
  refine Path.join (m := 1278) (quiet o gf9) ?_
  refine Path.join (m := 958) (quiet o gf10) ?_
  refine Path.join (m := 957) (cert o 1 f11 f12 rfl) ?_
  refine Path.join (m := 956) (quiet o gf12) ?_
  refine Path.join (m := 955) (quiet o gf13) ?_
  refine Path.join (m := 740) (quiet o gf14) ?_
  refine Path.join (m := 260) (quiet o gf15) ?_
  exact (quiet o gf16)

theorem case0LGX (q : Slot) : Answer (some (false,false,6),q) (some 3580) := by
  let o : Hole := (some (false,false,6),q)
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3579) (cert o 1 f0 f18 rfl) ?_
  refine Path.join (m := 3578) (quiet o gf18) ?_
  refine Path.join (m := 3508) (quiet o gf19) ?_
  refine Path.join (m := 3507) (quiet o gf20) ?_
  refine Path.join (m := 3505) (quiet o gf21) ?_
  refine Path.join (m := 3422) (quiet o gf22) ?_
  refine Path.join (m := 3418) (quiet o gf23) ?_
  refine Path.join (m := 3417) (quiet o gf24) ?_
  refine Path.join (m := 2937) (quiet o gf25) ?_
  refine Path.join (m := 2457) (quiet o gf26) ?_
  refine Path.join (m := 1977) (quiet o gf27) ?_
  refine Path.join (m := 1497) (quiet o gf28) ?_
  refine Path.join (m := 1017) (quiet o gf29) ?_
  refine Path.join (m := 643) (quiet o gf30) ?_
  refine Path.join (m := 642) (cert o 1 f31 f32 rfl) ?_
  refine Path.join (m := 641) (quiet o gf32) ?_
  refine Path.join (m := 348) (quiet o gf33) ?_
  refine Path.join (m := 346) (quiet o gf34) ?_
  refine Path.join (m := 31) (quiet o gf35) ?_
  refine Path.join (m := 27) (quiet o gf36) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case0LJH : Answer (some (false,false,9),none) (some 4) := by
  let o : Hole := (some (false,false,9),none)
  refine Path.close (b := f41) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 1) (cert o 3 f0 f40 rfl) ?_
  exact (quiet o gf40)

theorem case0LJ0LC : Answer (some (false,false,9),some (false,false,2)) (some 8) := by
  let o : Hole := (some (false,false,9),some (false,false,2))
  refine Path.close (b := f43) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 5) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 4) (quiet o gf40) ?_
  refine Path.join (m := 3) (cert o 1 f41 f42 rfl) ?_
  exact (quiet o gf42)

theorem case0LJ0LD : Answer (some (false,false,9),some (false,false,3)) (some 1372) := by
  let o : Hole := (some (false,false,9),some (false,false,3))
  refine Path.close (b := f53) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 1369) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 1368) (quiet o gf40) ?_
  refine Path.join (m := 1367) (cert o 1 f41 f44 rfl) ?_
  refine Path.join (m := 1366) (quiet o gf44) ?_
  refine Path.join (m := 886) (quiet o gf45) ?_
  refine Path.join (m := 804) (quiet o gf46) ?_
  refine Path.join (m := 801) (cert o 3 f47 f48 rfl) ?_
  refine Path.join (m := 800) (quiet o gf48) ?_
  refine Path.join (m := 799) (cert o 1 f49 f50 rfl) ?_
  refine Path.join (m := 798) (quiet o gf50) ?_
  refine Path.join (m := 318) (quiet o gf51) ?_
  exact (quiet o gf52)

theorem case0LJ0LE : Answer (some (false,false,9),some (false,false,4)) (some 5) := by
  let o : Hole := (some (false,false,9),some (false,false,4))
  refine Path.close (b := f54) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 1) (quiet o gf40) ?_
  exact (cert o 1 f41 f54 rfl)

theorem case0LJ0LF : Answer (some (false,false,9),some (false,false,5)) (some 3342) := by
  let o : Hole := (some (false,false,9),some (false,false,5))
  refine Path.close (b := f17) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3339) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 3338) (quiet o gf40) ?_
  refine Path.join (m := 3337) (cert o 1 f41 f55 rfl) ?_
  refine Path.join (m := 3213) (quiet o gf55) ?_
  refine Path.join (m := 3210) (cert o 3 f56 f57 rfl) ?_
  refine Path.join (m := 3209) (quiet o gf57) ?_
  refine Path.join (m := 3208) (cert o 1 f58 f59 rfl) ?_
  refine Path.join (m := 3207) (quiet o gf59) ?_
  refine Path.join (m := 3206) (quiet o gf4) ?_
  refine Path.join (m := 3205) (quiet o gf5) ?_
  refine Path.join (m := 3140) (quiet o gf6) ?_
  refine Path.join (m := 2660) (quiet o gf7) ?_
  refine Path.join (m := 2180) (quiet o gf8) ?_
  refine Path.join (m := 1700) (quiet o gf9) ?_
  refine Path.join (m := 1380) (quiet o gf10) ?_
  refine Path.join (m := 1377) (cert o 3 f11 f60 rfl) ?_
  refine Path.join (m := 1376) (quiet o gf60) ?_
  refine Path.join (m := 1375) (cert o 1 f61 f62 rfl) ?_
  refine Path.join (m := 963) (quiet o gf62) ?_
  refine Path.join (m := 960) (cert o 3 f63 f64 rfl) ?_
  refine Path.join (m := 959) (quiet o gf64) ?_
  refine Path.join (m := 958) (cert o 1 f65 f66 rfl) ?_
  refine Path.join (m := 957) (quiet o gf66) ?_
  refine Path.join (m := 956) (quiet o gf12) ?_
  refine Path.join (m := 955) (quiet o gf13) ?_
  refine Path.join (m := 740) (quiet o gf14) ?_
  refine Path.join (m := 260) (quiet o gf15) ?_
  exact (quiet o gf16)

theorem case0LJ0LM : Answer (some (false,false,9),some (false,false,12)) (some 7) := by
  let o : Hole := (some (false,false,9),some (false,false,12))
  refine Path.close (b := f54) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 4) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 3) (quiet o gf40) ?_
  refine Path.join (m := 2) (cert o 1 f41 f67 rfl) ?_
  refine Path.join (m := 1) (quiet o gf67) ?_
  exact (quiet o gf68)

theorem case0LJ0LN : Answer (some (false,false,9),some (false,false,13)) (some 2154) := by
  let o : Hole := (some (false,false,9),some (false,false,13))
  refine Path.close (b := f85) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2151) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 2150) (quiet o gf40) ?_
  refine Path.join (m := 2149) (cert o 1 f41 f69 rfl) ?_
  refine Path.join (m := 2147) (quiet o gf69) ?_
  refine Path.join (m := 2098) (quiet o gf70) ?_
  refine Path.join (m := 2097) (quiet o gf71) ?_
  refine Path.join (m := 2096) (quiet o gf72) ?_
  refine Path.join (m := 1616) (quiet o gf73) ?_
  refine Path.join (m := 1136) (quiet o gf74) ?_
  refine Path.join (m := 656) (quiet o gf75) ?_
  refine Path.join (m := 219) (quiet o gf76) ?_
  refine Path.join (m := 216) (cert o 3 f77 f78 rfl) ?_
  refine Path.join (m := 215) (quiet o gf78) ?_
  refine Path.join (m := 214) (cert o 1 f79 f80 rfl) ?_
  refine Path.join (m := 212) (quiet o gf80) ?_
  refine Path.join (m := 25) (quiet o gf81) ?_
  refine Path.join (m := 24) (quiet o gf82) ?_
  refine Path.join (m := 23) (quiet o gf83) ?_
  exact (quiet o gf84)

theorem case0LJ0LP : Answer (some (false,false,9),some (false,false,15)) (some 1372) := by
  let o : Hole := (some (false,false,9),some (false,false,15))
  refine Path.close (b := f53) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 1369) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 1368) (quiet o gf40) ?_
  refine Path.join (m := 1367) (cert o 1 f41 f86 rfl) ?_
  refine Path.join (m := 1366) (quiet o gf86) ?_
  refine Path.join (m := 886) (quiet o gf45) ?_
  refine Path.join (m := 804) (quiet o gf46) ?_
  refine Path.join (m := 801) (cert o 3 f47 f48 rfl) ?_
  refine Path.join (m := 800) (quiet o gf48) ?_
  refine Path.join (m := 799) (cert o 1 f49 f87 rfl) ?_
  refine Path.join (m := 798) (quiet o gf87) ?_
  refine Path.join (m := 318) (quiet o gf51) ?_
  exact (quiet o gf52)

theorem case0LJ0LQ : Answer (some (false,false,9),some (false,false,16)) (some 2158) := by
  let o : Hole := (some (false,false,9),some (false,false,16))
  refine Path.close (b := f85) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2155) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 2154) (quiet o gf40) ?_
  refine Path.join (m := 2153) (cert o 1 f41 f88 rfl) ?_
  refine Path.join (m := 2152) (quiet o gf88) ?_
  refine Path.join (m := 2151) (quiet o gf89) ?_
  refine Path.join (m := 2149) (quiet o gf90) ?_
  refine Path.join (m := 2100) (quiet o gf70) ?_
  refine Path.join (m := 2099) (quiet o gf71) ?_
  refine Path.join (m := 2098) (quiet o gf72) ?_
  refine Path.join (m := 1618) (quiet o gf73) ?_
  refine Path.join (m := 1138) (quiet o gf74) ?_
  refine Path.join (m := 658) (quiet o gf75) ?_
  refine Path.join (m := 221) (quiet o gf76) ?_
  refine Path.join (m := 218) (cert o 3 f77 f78 rfl) ?_
  refine Path.join (m := 217) (quiet o gf78) ?_
  refine Path.join (m := 216) (cert o 1 f79 f91 rfl) ?_
  refine Path.join (m := 215) (quiet o gf91) ?_
  refine Path.join (m := 214) (quiet o gf92) ?_
  refine Path.join (m := 212) (quiet o gf93) ?_
  refine Path.join (m := 25) (quiet o gf81) ?_
  refine Path.join (m := 24) (quiet o gf82) ?_
  refine Path.join (m := 23) (quiet o gf83) ?_
  exact (quiet o gf84)

theorem case0LJ0RC : Answer (some (false,false,9),some (false,true,2)) (some 7) := by
  let o : Hole := (some (false,false,9),some (false,true,2))
  refine Path.close (b := f3) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 4) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 3) (quiet o gf40) ?_
  refine Path.join (m := 2) (cert o 1 f41 f1 rfl) ?_
  refine Path.join (m := 1) (quiet o gf1) ?_
  exact (quiet o gf2)

theorem case0LJ0RF : Answer (some (false,false,9),some (false,true,5)) (some 2794) := by
  let o : Hole := (some (false,false,9),some (false,true,5))
  refine Path.close (b := f17) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2791) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 2790) (quiet o gf40) ?_
  refine Path.join (m := 2789) (cert o 1 f41 f4 rfl) ?_
  refine Path.join (m := 2788) (quiet o gf4) ?_
  refine Path.join (m := 2787) (quiet o gf5) ?_
  refine Path.join (m := 2722) (quiet o gf6) ?_
  refine Path.join (m := 2242) (quiet o gf7) ?_
  refine Path.join (m := 1762) (quiet o gf8) ?_
  refine Path.join (m := 1282) (quiet o gf9) ?_
  refine Path.join (m := 962) (quiet o gf10) ?_
  refine Path.join (m := 959) (cert o 3 f11 f60 rfl) ?_
  refine Path.join (m := 958) (quiet o gf60) ?_
  refine Path.join (m := 957) (cert o 1 f61 f12 rfl) ?_
  refine Path.join (m := 956) (quiet o gf12) ?_
  refine Path.join (m := 955) (quiet o gf13) ?_
  refine Path.join (m := 740) (quiet o gf14) ?_
  refine Path.join (m := 260) (quiet o gf15) ?_
  exact (quiet o gf16)

theorem case0LJ0RG : Answer (some (false,false,9),some (false,true,6)) (some 3588) := by
  let o : Hole := (some (false,false,9),some (false,true,6))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3585) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 3584) (quiet o gf40) ?_
  refine Path.join (m := 3583) (cert o 1 f41 f18 rfl) ?_
  refine Path.join (m := 3582) (quiet o gf18) ?_
  refine Path.join (m := 3512) (quiet o gf19) ?_
  refine Path.join (m := 3511) (quiet o gf20) ?_
  refine Path.join (m := 3509) (quiet o gf21) ?_
  refine Path.join (m := 3426) (quiet o gf22) ?_
  refine Path.join (m := 3422) (quiet o gf23) ?_
  refine Path.join (m := 3421) (quiet o gf24) ?_
  refine Path.join (m := 2941) (quiet o gf25) ?_
  refine Path.join (m := 2461) (quiet o gf26) ?_
  refine Path.join (m := 1981) (quiet o gf27) ?_
  refine Path.join (m := 1501) (quiet o gf28) ?_
  refine Path.join (m := 1021) (quiet o gf29) ?_
  refine Path.join (m := 647) (quiet o gf30) ?_
  refine Path.join (m := 644) (cert o 3 f31 f94 rfl) ?_
  refine Path.join (m := 643) (quiet o gf94) ?_
  refine Path.join (m := 642) (cert o 1 f95 f32 rfl) ?_
  refine Path.join (m := 641) (quiet o gf32) ?_
  refine Path.join (m := 348) (quiet o gf33) ?_
  refine Path.join (m := 346) (quiet o gf34) ?_
  refine Path.join (m := 31) (quiet o gf35) ?_
  refine Path.join (m := 27) (quiet o gf36) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case0LJ1LB : Answer (some (false,false,9),some (true,false,1)) (some 2154) := by
  let o : Hole := (some (false,false,9),some (true,false,1))
  refine Path.close (b := f85) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2151) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 2150) (quiet o gf40) ?_
  refine Path.join (m := 2149) (cert o 1 f41 f90 rfl) ?_
  refine Path.join (m := 2147) (quiet o gf90) ?_
  refine Path.join (m := 2098) (quiet o gf70) ?_
  refine Path.join (m := 2097) (quiet o gf71) ?_
  refine Path.join (m := 2096) (quiet o gf72) ?_
  refine Path.join (m := 1616) (quiet o gf73) ?_
  refine Path.join (m := 1136) (quiet o gf74) ?_
  refine Path.join (m := 656) (quiet o gf75) ?_
  refine Path.join (m := 219) (quiet o gf76) ?_
  refine Path.join (m := 216) (cert o 3 f77 f78 rfl) ?_
  refine Path.join (m := 215) (quiet o gf78) ?_
  refine Path.join (m := 214) (cert o 1 f79 f93 rfl) ?_
  refine Path.join (m := 212) (quiet o gf93) ?_
  refine Path.join (m := 25) (quiet o gf81) ?_
  refine Path.join (m := 24) (quiet o gf82) ?_
  refine Path.join (m := 23) (quiet o gf83) ?_
  exact (quiet o gf84)

theorem case0LJ1LD : Answer (some (false,false,9),some (true,false,3)) (some 1912) := by
  let o : Hole := (some (false,false,9),some (true,false,3))
  refine Path.close (b := f85) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 1909) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 1908) (quiet o gf40) ?_
  refine Path.join (m := 1907) (cert o 1 f41 f96 rfl) ?_
  refine Path.join (m := 1906) (quiet o gf96) ?_
  refine Path.join (m := 1426) (quiet o gf73) ?_
  refine Path.join (m := 946) (quiet o gf74) ?_
  refine Path.join (m := 466) (quiet o gf75) ?_
  refine Path.join (m := 29) (quiet o gf76) ?_
  refine Path.join (m := 26) (cert o 3 f77 f78 rfl) ?_
  refine Path.join (m := 25) (quiet o gf78) ?_
  refine Path.join (m := 24) (cert o 1 f79 f97 rfl) ?_
  refine Path.join (m := 23) (quiet o gf97) ?_
  exact (quiet o gf84)

theorem case0LJ1LE : Answer (some (false,false,9),some (true,false,4)) (some 5) := by
  let o : Hole := (some (false,false,9),some (true,false,4))
  refine Path.close (b := f98) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 1) (quiet o gf40) ?_
  exact (cert o 1 f41 f98 rfl)

theorem case0LJ1LF : Answer (some (false,false,9),some (true,false,5)) (some 13862) := by
  let o : Hole := (some (false,false,9),some (true,false,5))
  refine Path.close (b := f155) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 13859) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 13858) (quiet o gf40) ?_
  refine Path.join (m := 13857) (cert o 1 f41 f99 rfl) ?_
  refine Path.join (m := 13800) (quiet o gf99) ?_
  refine Path.join (m := 13640) (quiet o gf100) ?_
  refine Path.join (m := 13637) (cert o 3 f101 f102 rfl) ?_
  refine Path.join (m := 13636) (quiet o gf102) ?_
  refine Path.join (m := 13635) (cert o 1 f103 f104 rfl) ?_
  refine Path.join (m := 13290) (quiet o gf104) ?_
  refine Path.join (m := 13287) (cert o 3 f105 f106 rfl) ?_
  refine Path.join (m := 13286) (quiet o gf106) ?_
  refine Path.join (m := 13285) (cert o 1 f107 f108 rfl) ?_
  refine Path.join (m := 13263) (quiet o gf108) ?_
  refine Path.join (m := 13258) (quiet o gf109) ?_
  refine Path.join (m := 13145) (quiet o gf110) ?_
  refine Path.join (m := 12665) (quiet o gf111) ?_
  refine Path.join (m := 12185) (quiet o gf112) ?_
  refine Path.join (m := 11915) (quiet o gf113) ?_
  refine Path.join (m := 11912) (quiet o gf114) ?_
  refine Path.join (m := 11432) (quiet o gf115) ?_
  refine Path.join (m := 11242) (quiet o gf116) ?_
  refine Path.join (m := 11239) (cert o 3 f117 f118 rfl) ?_
  refine Path.join (m := 11238) (quiet o gf118) ?_
  refine Path.join (m := 11237) (cert o 1 f119 f120 rfl) ?_
  refine Path.join (m := 10757) (quiet o gf120) ?_
  refine Path.join (m := 10366) (quiet o gf121) ?_
  refine Path.join (m := 10363) (cert o 3 f122 f123 rfl) ?_
  refine Path.join (m := 10362) (quiet o gf123) ?_
  refine Path.join (m := 10361) (cert o 1 f124 f125 rfl) ?_
  refine Path.join (m := 9881) (quiet o gf125) ?_
  refine Path.join (m := 9401) (quiet o gf126) ?_
  refine Path.join (m := 8921) (quiet o gf127) ?_
  refine Path.join (m := 8441) (quiet o gf128) ?_
  refine Path.join (m := 7961) (quiet o gf129) ?_
  refine Path.join (m := 7481) (quiet o gf130) ?_
  refine Path.join (m := 7001) (quiet o gf131) ?_
  refine Path.join (m := 6554) (quiet o gf132) ?_
  refine Path.join (m := 6552) (quiet o gf133) ?_
  refine Path.join (m := 6072) (quiet o gf134) ?_
  refine Path.join (m := 5592) (quiet o gf135) ?_
  refine Path.join (m := 5212) (quiet o gf136) ?_
  refine Path.join (m := 5209) (cert o 3 f137 f138 rfl) ?_
  refine Path.join (m := 5208) (quiet o gf138) ?_
  refine Path.join (m := 5207) (cert o 1 f139 f140 rfl) ?_
  refine Path.join (m := 4727) (quiet o gf140) ?_
  refine Path.join (m := 4247) (quiet o gf141) ?_
  refine Path.join (m := 3767) (quiet o gf142) ?_
  refine Path.join (m := 3594) (quiet o gf143) ?_
  refine Path.join (m := 3591) (cert o 3 f144 f145 rfl) ?_
  refine Path.join (m := 3590) (quiet o gf145) ?_
  refine Path.join (m := 3589) (cert o 1 f146 f147 rfl) ?_
  refine Path.join (m := 3109) (quiet o gf147) ?_
  refine Path.join (m := 2629) (quiet o gf148) ?_
  refine Path.join (m := 2149) (quiet o gf149) ?_
  refine Path.join (m := 1669) (quiet o gf150) ?_
  refine Path.join (m := 1189) (quiet o gf151) ?_
  refine Path.join (m := 709) (quiet o gf152) ?_
  refine Path.join (m := 229) (quiet o gf153) ?_
  exact (quiet o gf154)

theorem case0LJ1LN : Answer (some (false,false,9),some (true,false,13)) (some 10346) := by
  let o : Hole := (some (false,false,9),some (true,false,13))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 10343) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 10342) (quiet o gf40) ?_
  refine Path.join (m := 10341) (cert o 1 f41 f156 rfl) ?_
  refine Path.join (m := 10338) (quiet o gf156) ?_
  refine Path.join (m := 10282) (quiet o gf157) ?_
  refine Path.join (m := 10122) (quiet o gf100) ?_
  refine Path.join (m := 10119) (cert o 3 f101 f102 rfl) ?_
  refine Path.join (m := 10118) (quiet o gf102) ?_
  refine Path.join (m := 10117) (cert o 1 f103 f158 rfl) ?_
  refine Path.join (m := 10114) (quiet o gf158) ?_
  refine Path.join (m := 10023) (quiet o gf159) ?_
  refine Path.join (m := 9543) (quiet o gf160) ?_
  refine Path.join (m := 9063) (quiet o gf161) ?_
  refine Path.join (m := 8726) (quiet o gf162) ?_
  refine Path.join (m := 8723) (cert o 3 f163 f164 rfl) ?_
  refine Path.join (m := 8722) (quiet o gf164) ?_
  refine Path.join (m := 8721) (cert o 1 f165 f114 rfl) ?_
  refine Path.join (m := 8718) (quiet o gf114) ?_
  refine Path.join (m := 8238) (quiet o gf115) ?_
  refine Path.join (m := 8048) (quiet o gf116) ?_
  refine Path.join (m := 8045) (cert o 3 f117 f118 rfl) ?_
  refine Path.join (m := 8044) (quiet o gf118) ?_
  refine Path.join (m := 8043) (cert o 1 f119 f166 rfl) ?_
  refine Path.join (m := 8040) (quiet o gf166) ?_
  refine Path.join (m := 7783) (quiet o gf167) ?_
  refine Path.join (m := 7782) (quiet o gf168) ?_
  refine Path.join (m := 7302) (quiet o gf169) ?_
  refine Path.join (m := 6822) (quiet o gf170) ?_
  refine Path.join (m := 6342) (quiet o gf171) ?_
  refine Path.join (m := 5862) (quiet o gf172) ?_
  refine Path.join (m := 5382) (quiet o gf173) ?_
  refine Path.join (m := 4902) (quiet o gf174) ?_
  refine Path.join (m := 4422) (quiet o gf175) ?_
  refine Path.join (m := 4220) (quiet o gf176) ?_
  refine Path.join (m := 4217) (cert o 3 f177 f178 rfl) ?_
  refine Path.join (m := 4216) (quiet o gf178) ?_
  refine Path.join (m := 4215) (cert o 1 f179 f180 rfl) ?_
  refine Path.join (m := 4212) (quiet o gf180) ?_
  refine Path.join (m := 3732) (quiet o gf134) ?_
  refine Path.join (m := 3252) (quiet o gf135) ?_
  refine Path.join (m := 2872) (quiet o gf136) ?_
  refine Path.join (m := 2869) (cert o 3 f137 f138 rfl) ?_
  refine Path.join (m := 2868) (quiet o gf138) ?_
  refine Path.join (m := 2867) (cert o 1 f139 f181 rfl) ?_
  refine Path.join (m := 2864) (quiet o gf181) ?_
  refine Path.join (m := 2384) (quiet o gf182) ?_
  refine Path.join (m := 2369) (quiet o gf183) ?_
  refine Path.join (m := 2365) (quiet o gf184) ?_
  refine Path.join (m := 1885) (quiet o gf185) ?_
  refine Path.join (m := 1405) (quiet o gf186) ?_
  refine Path.join (m := 925) (quiet o gf187) ?_
  refine Path.join (m := 445) (quiet o gf188) ?_
  exact (quiet o gf189)

theorem case0LJ1LO : Answer (some (false,false,9),some (true,false,14)) (some 8) := by
  let o : Hole := (some (false,false,9),some (true,false,14))
  refine Path.close (b := f193) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 5) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 4) (quiet o gf40) ?_
  refine Path.join (m := 3) (cert o 1 f41 f191 rfl) ?_
  refine Path.join (m := 1) (quiet o gf191) ?_
  exact (quiet o gf192)

theorem case0LJ1LP : Answer (some (false,false,9),some (true,false,15)) (some 1912) := by
  let o : Hole := (some (false,false,9),some (true,false,15))
  refine Path.close (b := f85) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 1909) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 1908) (quiet o gf40) ?_
  refine Path.join (m := 1907) (cert o 1 f41 f72 rfl) ?_
  refine Path.join (m := 1906) (quiet o gf72) ?_
  refine Path.join (m := 1426) (quiet o gf73) ?_
  refine Path.join (m := 946) (quiet o gf74) ?_
  refine Path.join (m := 466) (quiet o gf75) ?_
  refine Path.join (m := 29) (quiet o gf76) ?_
  refine Path.join (m := 26) (cert o 3 f77 f78 rfl) ?_
  refine Path.join (m := 25) (quiet o gf78) ?_
  refine Path.join (m := 24) (cert o 1 f79 f83 rfl) ?_
  refine Path.join (m := 23) (quiet o gf83) ?_
  exact (quiet o gf84)

theorem case0LJ1LQ : Answer (some (false,false,9),some (true,false,16)) (some 9) := by
  let o : Hole := (some (false,false,9),some (true,false,16))
  refine Path.close (b := f3) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 6) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 5) (quiet o gf40) ?_
  refine Path.join (m := 4) (cert o 1 f41 f194 rfl) ?_
  refine Path.join (m := 2) (quiet o gf194) ?_
  refine Path.join (m := 1) (quiet o gf1) ?_
  exact (quiet o gf2)

theorem case0LJ1RB : Answer (some (false,false,9),some (true,true,1)) (some 6) := by
  let o : Hole := (some (false,false,9),some (true,true,1))
  refine Path.close (b := f193) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 2) (quiet o gf40) ?_
  refine Path.join (m := 1) (cert o 1 f41 f192 rfl) ?_
  exact (quiet o gf192)

theorem case0LJ1RG : Answer (some (false,false,9),some (true,true,6)) (some 3218) := by
  let o : Hole := (some (false,false,9),some (true,true,6))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3215) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 3214) (quiet o gf40) ?_
  refine Path.join (m := 3213) (cert o 1 f41 f22 rfl) ?_
  refine Path.join (m := 3130) (quiet o gf22) ?_
  refine Path.join (m := 3126) (quiet o gf23) ?_
  refine Path.join (m := 3125) (quiet o gf24) ?_
  refine Path.join (m := 2645) (quiet o gf25) ?_
  refine Path.join (m := 2165) (quiet o gf26) ?_
  refine Path.join (m := 1685) (quiet o gf27) ?_
  refine Path.join (m := 1205) (quiet o gf28) ?_
  refine Path.join (m := 725) (quiet o gf29) ?_
  refine Path.join (m := 351) (quiet o gf30) ?_
  refine Path.join (m := 348) (cert o 3 f31 f94 rfl) ?_
  refine Path.join (m := 347) (quiet o gf94) ?_
  refine Path.join (m := 346) (cert o 1 f95 f35 rfl) ?_
  refine Path.join (m := 31) (quiet o gf35) ?_
  refine Path.join (m := 27) (quiet o gf36) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case0LJ1RP : Answer (some (false,false,9),some (true,true,15)) (some 1916) := by
  let o : Hole := (some (false,false,9),some (true,true,15))
  refine Path.close (b := f85) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 1913) (cert o 3 f0 f40 rfl) ?_
  refine Path.join (m := 1912) (quiet o gf40) ?_
  refine Path.join (m := 1911) (cert o 1 f41 f195 rfl) ?_
  refine Path.join (m := 1910) (quiet o gf195) ?_
  refine Path.join (m := 1909) (quiet o gf71) ?_
  refine Path.join (m := 1908) (quiet o gf72) ?_
  refine Path.join (m := 1428) (quiet o gf73) ?_
  refine Path.join (m := 948) (quiet o gf74) ?_
  refine Path.join (m := 468) (quiet o gf75) ?_
  refine Path.join (m := 31) (quiet o gf76) ?_
  refine Path.join (m := 28) (cert o 3 f77 f78 rfl) ?_
  refine Path.join (m := 27) (quiet o gf78) ?_
  refine Path.join (m := 26) (cert o 1 f79 f196 rfl) ?_
  refine Path.join (m := 25) (quiet o gf196) ?_
  refine Path.join (m := 24) (quiet o gf82) ?_
  refine Path.join (m := 23) (quiet o gf83) ?_
  exact (quiet o gf84)

theorem case0LQH : Answer (some (false,false,16),none) (some 1) := by
  refine Path.close (b := f197) ?_ rfl rfl rfl
  rw [←firstView]
  exact (cert (some (false,false,16),none) 1 f0 f197 rfl)

theorem case0LQ0LB : Answer (some (false,false,16),some (false,false,1)) (some 3) := by
  let o : Hole := (some (false,false,16),some (false,false,1))
  refine Path.close (b := f54) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 1) (cert o 2 f0 f68 rfl) ?_
  exact (quiet o gf68)

theorem case0LQ0LC : Answer (some (false,false,16),some (false,false,2)) (some 2150) := by
  let o : Hole := (some (false,false,16),some (false,false,2))
  refine Path.close (b := f85) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2148) (cert o 2 f0 f89 rfl) ?_
  refine Path.join (m := 2147) (quiet o gf89) ?_
  refine Path.join (m := 2145) (quiet o gf90) ?_
  refine Path.join (m := 2096) (quiet o gf70) ?_
  refine Path.join (m := 2095) (quiet o gf71) ?_
  refine Path.join (m := 2094) (quiet o gf72) ?_
  refine Path.join (m := 1614) (quiet o gf73) ?_
  refine Path.join (m := 1134) (quiet o gf74) ?_
  refine Path.join (m := 654) (quiet o gf75) ?_
  refine Path.join (m := 217) (quiet o gf76) ?_
  refine Path.join (m := 215) (cert o 2 f77 f92 rfl) ?_
  refine Path.join (m := 214) (quiet o gf92) ?_
  refine Path.join (m := 212) (quiet o gf93) ?_
  refine Path.join (m := 25) (quiet o gf81) ?_
  refine Path.join (m := 24) (quiet o gf82) ?_
  refine Path.join (m := 23) (quiet o gf83) ?_
  exact (quiet o gf84)

theorem case0LQ0LJ : Answer (some (false,false,16),some (false,false,9)) (some 2154) := by
  let o : Hole := (some (false,false,16),some (false,false,9))
  refine Path.close (b := f85) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2151) (cert o 3 f0 f88 rfl) ?_
  refine Path.join (m := 2150) (quiet o gf88) ?_
  refine Path.join (m := 2149) (quiet o gf89) ?_
  refine Path.join (m := 2147) (quiet o gf90) ?_
  refine Path.join (m := 2098) (quiet o gf70) ?_
  refine Path.join (m := 2097) (quiet o gf71) ?_
  refine Path.join (m := 2096) (quiet o gf72) ?_
  refine Path.join (m := 1616) (quiet o gf73) ?_
  refine Path.join (m := 1136) (quiet o gf74) ?_
  refine Path.join (m := 656) (quiet o gf75) ?_
  refine Path.join (m := 219) (quiet o gf76) ?_
  refine Path.join (m := 216) (cert o 3 f77 f91 rfl) ?_
  refine Path.join (m := 215) (quiet o gf91) ?_
  refine Path.join (m := 214) (quiet o gf92) ?_
  refine Path.join (m := 212) (quiet o gf93) ?_
  refine Path.join (m := 25) (quiet o gf81) ?_
  refine Path.join (m := 24) (quiet o gf82) ?_
  refine Path.join (m := 23) (quiet o gf83) ?_
  exact (quiet o gf84)

theorem case0LQ0LP : Answer (some (false,false,16),some (false,false,15)) (some 1368) := by
  let o : Hole := (some (false,false,16),some (false,false,15))
  refine Path.close (b := f53) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 1366) (cert o 2 f0 f198 rfl) ?_
  refine Path.join (m := 1365) (quiet o gf198) ?_
  refine Path.join (m := 1364) (quiet o gf44) ?_
  refine Path.join (m := 884) (quiet o gf45) ?_
  refine Path.join (m := 802) (quiet o gf46) ?_
  refine Path.join (m := 800) (cert o 2 f47 f199 rfl) ?_
  refine Path.join (m := 799) (quiet o gf199) ?_
  refine Path.join (m := 798) (quiet o gf50) ?_
  refine Path.join (m := 318) (quiet o gf51) ?_
  exact (quiet o gf52)

theorem case0LQ0LQ : Answer (some (false,false,16),some (false,false,16)) (some 2154) := by
  let o : Hole := (some (false,false,16),some (false,false,16))
  refine Path.close (b := f85) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2151) (cert o 3 f0 f88 rfl) ?_
  refine Path.join (m := 2150) (quiet o gf88) ?_
  refine Path.join (m := 2149) (quiet o gf89) ?_
  refine Path.join (m := 2147) (quiet o gf90) ?_
  refine Path.join (m := 2098) (quiet o gf70) ?_
  refine Path.join (m := 2097) (quiet o gf71) ?_
  refine Path.join (m := 2096) (quiet o gf72) ?_
  refine Path.join (m := 1616) (quiet o gf73) ?_
  refine Path.join (m := 1136) (quiet o gf74) ?_
  refine Path.join (m := 656) (quiet o gf75) ?_
  refine Path.join (m := 219) (quiet o gf76) ?_
  refine Path.join (m := 216) (cert o 3 f77 f91 rfl) ?_
  refine Path.join (m := 215) (quiet o gf91) ?_
  refine Path.join (m := 214) (quiet o gf92) ?_
  refine Path.join (m := 212) (quiet o gf93) ?_
  refine Path.join (m := 25) (quiet o gf81) ?_
  refine Path.join (m := 24) (quiet o gf82) ?_
  refine Path.join (m := 23) (quiet o gf83) ?_
  exact (quiet o gf84)

theorem case0LQ0RE : Answer (some (false,false,16),some (false,true,4)) (some 3584) := by
  let o : Hole := (some (false,false,16),some (false,true,4))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3582) (cert o 2 f0 f200 rfl) ?_
  refine Path.join (m := 3581) (quiet o gf200) ?_
  refine Path.join (m := 3580) (quiet o gf18) ?_
  refine Path.join (m := 3510) (quiet o gf19) ?_
  refine Path.join (m := 3509) (quiet o gf20) ?_
  refine Path.join (m := 3507) (quiet o gf21) ?_
  refine Path.join (m := 3424) (quiet o gf22) ?_
  refine Path.join (m := 3420) (quiet o gf23) ?_
  refine Path.join (m := 3419) (quiet o gf24) ?_
  refine Path.join (m := 2939) (quiet o gf25) ?_
  refine Path.join (m := 2459) (quiet o gf26) ?_
  refine Path.join (m := 1979) (quiet o gf27) ?_
  refine Path.join (m := 1499) (quiet o gf28) ?_
  refine Path.join (m := 1019) (quiet o gf29) ?_
  refine Path.join (m := 645) (quiet o gf30) ?_
  refine Path.join (m := 643) (cert o 2 f31 f201 rfl) ?_
  refine Path.join (m := 642) (quiet o gf201) ?_
  refine Path.join (m := 641) (quiet o gf32) ?_
  refine Path.join (m := 348) (quiet o gf33) ?_
  refine Path.join (m := 346) (quiet o gf34) ?_
  refine Path.join (m := 31) (quiet o gf35) ?_
  refine Path.join (m := 27) (quiet o gf36) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case0LQ0RF : Answer (some (false,false,16),some (false,true,5)) (some 3492) := by
  let o : Hole := (some (false,false,16),some (false,true,5))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3490) (cert o 2 f0 f202 rfl) ?_
  refine Path.join (m := 3489) (quiet o gf202) ?_
  refine Path.join (m := 3488) (quiet o gf203) ?_
  refine Path.join (m := 3422) (quiet o gf204) ?_
  refine Path.join (m := 3420) (quiet o gf205) ?_
  refine Path.join (m := 3419) (quiet o gf24) ?_
  refine Path.join (m := 2939) (quiet o gf25) ?_
  refine Path.join (m := 2459) (quiet o gf26) ?_
  refine Path.join (m := 1979) (quiet o gf27) ?_
  refine Path.join (m := 1499) (quiet o gf28) ?_
  refine Path.join (m := 1019) (quiet o gf29) ?_
  refine Path.join (m := 645) (quiet o gf30) ?_
  refine Path.join (m := 643) (cert o 2 f31 f206 rfl) ?_
  refine Path.join (m := 642) (quiet o gf206) ?_
  refine Path.join (m := 641) (quiet o gf207) ?_
  refine Path.join (m := 349) (quiet o gf208) ?_
  refine Path.join (m := 348) (quiet o gf209) ?_
  refine Path.join (m := 346) (quiet o gf34) ?_
  refine Path.join (m := 31) (quiet o gf35) ?_
  refine Path.join (m := 27) (quiet o gf36) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case0LQ0RG : Answer (some (false,false,16),some (false,true,6)) (some 8860) := by
  let o : Hole := (some (false,false,16),some (false,true,6))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8858) (cert o 2 f0 f210 rfl) ?_
  refine Path.join (m := 8857) (quiet o gf210) ?_
  refine Path.join (m := 8856) (quiet o gf211) ?_
  refine Path.join (m := 8783) (quiet o gf212) ?_
  refine Path.join (m := 8780) (quiet o gf158) ?_
  refine Path.join (m := 8689) (quiet o gf159) ?_
  refine Path.join (m := 8209) (quiet o gf160) ?_
  refine Path.join (m := 7729) (quiet o gf161) ?_
  refine Path.join (m := 7392) (quiet o gf162) ?_
  refine Path.join (m := 7390) (cert o 2 f163 f213 rfl) ?_
  refine Path.join (m := 7389) (quiet o gf213) ?_
  refine Path.join (m := 7388) (quiet o gf214) ?_
  refine Path.join (m := 7156) (quiet o gf215) ?_
  refine Path.join (m := 7154) (quiet o gf216) ?_
  refine Path.join (m := 6897) (quiet o gf167) ?_
  refine Path.join (m := 6896) (quiet o gf168) ?_
  refine Path.join (m := 6416) (quiet o gf169) ?_
  refine Path.join (m := 5936) (quiet o gf170) ?_
  refine Path.join (m := 5456) (quiet o gf171) ?_
  refine Path.join (m := 4976) (quiet o gf172) ?_
  refine Path.join (m := 4496) (quiet o gf173) ?_
  refine Path.join (m := 4016) (quiet o gf174) ?_
  refine Path.join (m := 3536) (quiet o gf175) ?_
  refine Path.join (m := 3334) (quiet o gf176) ?_
  refine Path.join (m := 3332) (cert o 2 f177 f217 rfl) ?_
  refine Path.join (m := 3331) (quiet o gf217) ?_
  refine Path.join (m := 3330) (quiet o gf218) ?_
  refine Path.join (m := 2867) (quiet o gf219) ?_
  refine Path.join (m := 2864) (quiet o gf181) ?_
  refine Path.join (m := 2384) (quiet o gf182) ?_
  refine Path.join (m := 2369) (quiet o gf183) ?_
  refine Path.join (m := 2365) (quiet o gf184) ?_
  refine Path.join (m := 1885) (quiet o gf185) ?_
  refine Path.join (m := 1405) (quiet o gf186) ?_
  refine Path.join (m := 925) (quiet o gf187) ?_
  refine Path.join (m := 445) (quiet o gf188) ?_
  exact (quiet o gf189)

theorem case0LQ0RM : Answer (some (false,false,16),some (false,true,12)) (some 3584) := by
  let o : Hole := (some (false,false,16),some (false,true,12))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3582) (cert o 2 f0 f220 rfl) ?_
  refine Path.join (m := 3581) (quiet o gf220) ?_
  refine Path.join (m := 3580) (quiet o gf18) ?_
  refine Path.join (m := 3510) (quiet o gf19) ?_
  refine Path.join (m := 3509) (quiet o gf20) ?_
  refine Path.join (m := 3507) (quiet o gf21) ?_
  refine Path.join (m := 3424) (quiet o gf22) ?_
  refine Path.join (m := 3420) (quiet o gf23) ?_
  refine Path.join (m := 3419) (quiet o gf24) ?_
  refine Path.join (m := 2939) (quiet o gf25) ?_
  refine Path.join (m := 2459) (quiet o gf26) ?_
  refine Path.join (m := 1979) (quiet o gf27) ?_
  refine Path.join (m := 1499) (quiet o gf28) ?_
  refine Path.join (m := 1019) (quiet o gf29) ?_
  refine Path.join (m := 645) (quiet o gf30) ?_
  refine Path.join (m := 643) (cert o 2 f31 f221 rfl) ?_
  refine Path.join (m := 642) (quiet o gf221) ?_
  refine Path.join (m := 641) (quiet o gf32) ?_
  refine Path.join (m := 348) (quiet o gf33) ?_
  refine Path.join (m := 346) (quiet o gf34) ?_
  refine Path.join (m := 31) (quiet o gf35) ?_
  refine Path.join (m := 27) (quiet o gf36) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case0LQ0RN : Answer (some (false,false,16),some (false,true,13)) (some 3588) := by
  let o : Hole := (some (false,false,16),some (false,true,13))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3586) (cert o 2 f0 f222 rfl) ?_
  refine Path.join (m := 3585) (quiet o gf222) ?_
  refine Path.join (m := 3584) (quiet o gf223) ?_
  refine Path.join (m := 3583) (quiet o gf200) ?_
  refine Path.join (m := 3582) (quiet o gf18) ?_
  refine Path.join (m := 3512) (quiet o gf19) ?_
  refine Path.join (m := 3511) (quiet o gf20) ?_
  refine Path.join (m := 3509) (quiet o gf21) ?_
  refine Path.join (m := 3426) (quiet o gf22) ?_
  refine Path.join (m := 3422) (quiet o gf23) ?_
  refine Path.join (m := 3421) (quiet o gf24) ?_
  refine Path.join (m := 2941) (quiet o gf25) ?_
  refine Path.join (m := 2461) (quiet o gf26) ?_
  refine Path.join (m := 1981) (quiet o gf27) ?_
  refine Path.join (m := 1501) (quiet o gf28) ?_
  refine Path.join (m := 1021) (quiet o gf29) ?_
  refine Path.join (m := 647) (quiet o gf30) ?_
  refine Path.join (m := 645) (cert o 2 f31 f224 rfl) ?_
  refine Path.join (m := 644) (quiet o gf224) ?_
  refine Path.join (m := 643) (quiet o gf225) ?_
  refine Path.join (m := 642) (quiet o gf201) ?_
  refine Path.join (m := 641) (quiet o gf32) ?_
  refine Path.join (m := 348) (quiet o gf33) ?_
  refine Path.join (m := 346) (quiet o gf34) ?_
  refine Path.join (m := 31) (quiet o gf35) ?_
  refine Path.join (m := 27) (quiet o gf36) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case0LQ1LB : Answer (some (false,false,16),some (true,false,1)) (some 3) := by
  let o : Hole := (some (false,false,16),some (true,false,1))
  refine Path.close (b := f3) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 1) (cert o 2 f0 f2 rfl) ?_
  exact (quiet o gf2)

theorem case0LQ1LC : Answer (some (false,false,16),some (true,false,2)) (some 10334) := by
  let o : Hole := (some (false,false,16),some (true,false,2))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 10332) (cert o 2 f0 f226 rfl) ?_
  refine Path.join (m := 10328) (quiet o gf226) ?_
  refine Path.join (m := 10272) (quiet o gf157) ?_
  refine Path.join (m := 10112) (quiet o gf100) ?_
  refine Path.join (m := 10110) (cert o 2 f101 f227 rfl) ?_
  refine Path.join (m := 10108) (quiet o gf227) ?_
  refine Path.join (m := 10107) (quiet o gf228) ?_
  refine Path.join (m := 10106) (quiet o gf229) ?_
  refine Path.join (m := 10015) (quiet o gf159) ?_
  refine Path.join (m := 9535) (quiet o gf160) ?_
  refine Path.join (m := 9055) (quiet o gf161) ?_
  refine Path.join (m := 8718) (quiet o gf162) ?_
  refine Path.join (m := 8716) (cert o 2 f163 f230 rfl) ?_
  refine Path.join (m := 8712) (quiet o gf230) ?_
  refine Path.join (m := 8232) (quiet o gf115) ?_
  refine Path.join (m := 8042) (quiet o gf116) ?_
  refine Path.join (m := 8040) (cert o 2 f117 f231 rfl) ?_
  refine Path.join (m := 8038) (quiet o gf231) ?_
  refine Path.join (m := 8036) (quiet o gf216) ?_
  refine Path.join (m := 7779) (quiet o gf167) ?_
  refine Path.join (m := 7778) (quiet o gf168) ?_
  refine Path.join (m := 7298) (quiet o gf169) ?_
  refine Path.join (m := 6818) (quiet o gf170) ?_
  refine Path.join (m := 6338) (quiet o gf171) ?_
  refine Path.join (m := 5858) (quiet o gf172) ?_
  refine Path.join (m := 5378) (quiet o gf173) ?_
  refine Path.join (m := 4898) (quiet o gf174) ?_
  refine Path.join (m := 4418) (quiet o gf175) ?_
  refine Path.join (m := 4216) (quiet o gf176) ?_
  refine Path.join (m := 4214) (cert o 2 f177 f232 rfl) ?_
  refine Path.join (m := 4212) (quiet o gf232) ?_
  refine Path.join (m := 4210) (quiet o gf133) ?_
  refine Path.join (m := 3730) (quiet o gf134) ?_
  refine Path.join (m := 3250) (quiet o gf135) ?_
  refine Path.join (m := 2870) (quiet o gf136) ?_
  refine Path.join (m := 2868) (cert o 2 f137 f233 rfl) ?_
  refine Path.join (m := 2866) (quiet o gf233) ?_
  refine Path.join (m := 2865) (quiet o gf234) ?_
  refine Path.join (m := 2864) (quiet o gf235) ?_
  refine Path.join (m := 2384) (quiet o gf182) ?_
  refine Path.join (m := 2369) (quiet o gf183) ?_
  refine Path.join (m := 2365) (quiet o gf184) ?_
  refine Path.join (m := 1885) (quiet o gf185) ?_
  refine Path.join (m := 1405) (quiet o gf186) ?_
  refine Path.join (m := 925) (quiet o gf187) ?_
  refine Path.join (m := 445) (quiet o gf188) ?_
  exact (quiet o gf189)

theorem case0LQ1LE : Answer (some (false,false,16),some (true,false,4)) (some 2786) := by
  let o : Hole := (some (false,false,16),some (true,false,4))
  refine Path.close (b := f17) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2784) (cert o 2 f0 f236 rfl) ?_
  refine Path.join (m := 2783) (quiet o gf236) ?_
  refine Path.join (m := 2718) (quiet o gf6) ?_
  refine Path.join (m := 2238) (quiet o gf7) ?_
  refine Path.join (m := 1758) (quiet o gf8) ?_
  refine Path.join (m := 1278) (quiet o gf9) ?_
  refine Path.join (m := 958) (quiet o gf10) ?_
  refine Path.join (m := 956) (cert o 2 f11 f237 rfl) ?_
  refine Path.join (m := 955) (quiet o gf237) ?_
  refine Path.join (m := 740) (quiet o gf14) ?_
  refine Path.join (m := 260) (quiet o gf15) ?_
  exact (quiet o gf16)

theorem case0LQ1LG : Answer (some (false,false,16),some (true,false,6)) (some 3580) := by
  let o : Hole := (some (false,false,16),some (true,false,6))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3578) (cert o 2 f0 f19 rfl) ?_
  refine Path.join (m := 3508) (quiet o gf19) ?_
  refine Path.join (m := 3507) (quiet o gf20) ?_
  refine Path.join (m := 3505) (quiet o gf21) ?_
  refine Path.join (m := 3422) (quiet o gf22) ?_
  refine Path.join (m := 3418) (quiet o gf23) ?_
  refine Path.join (m := 3417) (quiet o gf24) ?_
  refine Path.join (m := 2937) (quiet o gf25) ?_
  refine Path.join (m := 2457) (quiet o gf26) ?_
  refine Path.join (m := 1977) (quiet o gf27) ?_
  refine Path.join (m := 1497) (quiet o gf28) ?_
  refine Path.join (m := 1017) (quiet o gf29) ?_
  refine Path.join (m := 643) (quiet o gf30) ?_
  refine Path.join (m := 641) (cert o 2 f31 f33 rfl) ?_
  refine Path.join (m := 348) (quiet o gf33) ?_
  refine Path.join (m := 346) (quiet o gf34) ?_
  refine Path.join (m := 31) (quiet o gf35) ?_
  refine Path.join (m := 27) (quiet o gf36) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case0LQ1LJ : Answer (some (false,false,16),some (true,false,9)) (some 10346) := by
  let o : Hole := (some (false,false,16),some (true,false,9))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 10343) (cert o 3 f0 f238 rfl) ?_
  refine Path.join (m := 10342) (quiet o gf238) ?_
  refine Path.join (m := 10338) (quiet o gf226) ?_
  refine Path.join (m := 10282) (quiet o gf157) ?_
  refine Path.join (m := 10122) (quiet o gf100) ?_
  refine Path.join (m := 10119) (cert o 3 f101 f239 rfl) ?_
  refine Path.join (m := 10118) (quiet o gf239) ?_
  refine Path.join (m := 10116) (quiet o gf227) ?_
  refine Path.join (m := 10115) (quiet o gf228) ?_
  refine Path.join (m := 10114) (quiet o gf229) ?_
  refine Path.join (m := 10023) (quiet o gf159) ?_
  refine Path.join (m := 9543) (quiet o gf160) ?_
  refine Path.join (m := 9063) (quiet o gf161) ?_
  refine Path.join (m := 8726) (quiet o gf162) ?_
  refine Path.join (m := 8723) (cert o 3 f163 f240 rfl) ?_
  refine Path.join (m := 8722) (quiet o gf240) ?_
  refine Path.join (m := 8718) (quiet o gf230) ?_
  refine Path.join (m := 8238) (quiet o gf115) ?_
  refine Path.join (m := 8048) (quiet o gf116) ?_
  refine Path.join (m := 8045) (cert o 3 f117 f241 rfl) ?_
  refine Path.join (m := 8044) (quiet o gf241) ?_
  refine Path.join (m := 8042) (quiet o gf231) ?_
  refine Path.join (m := 8040) (quiet o gf216) ?_
  refine Path.join (m := 7783) (quiet o gf167) ?_
  refine Path.join (m := 7782) (quiet o gf168) ?_
  refine Path.join (m := 7302) (quiet o gf169) ?_
  refine Path.join (m := 6822) (quiet o gf170) ?_
  refine Path.join (m := 6342) (quiet o gf171) ?_
  refine Path.join (m := 5862) (quiet o gf172) ?_
  refine Path.join (m := 5382) (quiet o gf173) ?_
  refine Path.join (m := 4902) (quiet o gf174) ?_
  refine Path.join (m := 4422) (quiet o gf175) ?_
  refine Path.join (m := 4220) (quiet o gf176) ?_
  refine Path.join (m := 4217) (cert o 3 f177 f242 rfl) ?_
  refine Path.join (m := 4216) (quiet o gf242) ?_
  refine Path.join (m := 4214) (quiet o gf232) ?_
  refine Path.join (m := 4212) (quiet o gf133) ?_
  refine Path.join (m := 3732) (quiet o gf134) ?_
  refine Path.join (m := 3252) (quiet o gf135) ?_
  refine Path.join (m := 2872) (quiet o gf136) ?_
  refine Path.join (m := 2869) (cert o 3 f137 f243 rfl) ?_
  refine Path.join (m := 2868) (quiet o gf243) ?_
  refine Path.join (m := 2866) (quiet o gf233) ?_
  refine Path.join (m := 2865) (quiet o gf234) ?_
  refine Path.join (m := 2864) (quiet o gf235) ?_
  refine Path.join (m := 2384) (quiet o gf182) ?_
  refine Path.join (m := 2369) (quiet o gf183) ?_
  refine Path.join (m := 2365) (quiet o gf184) ?_
  refine Path.join (m := 1885) (quiet o gf185) ?_
  refine Path.join (m := 1405) (quiet o gf186) ?_
  refine Path.join (m := 925) (quiet o gf187) ?_
  refine Path.join (m := 445) (quiet o gf188) ?_
  exact (quiet o gf189)

theorem case0LQ1LK : Answer (some (false,false,16),some (true,false,10)) (some 2504) := by
  let o : Hole := (some (false,false,16),some (true,false,10))
  refine Path.close (b := f17) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2502) (cert o 2 f0 f7 rfl) ?_
  refine Path.join (m := 2022) (quiet o gf7) ?_
  refine Path.join (m := 1542) (quiet o gf8) ?_
  refine Path.join (m := 1062) (quiet o gf9) ?_
  refine Path.join (m := 742) (quiet o gf10) ?_
  refine Path.join (m := 740) (cert o 2 f11 f15 rfl) ?_
  refine Path.join (m := 260) (quiet o gf15) ?_
  exact (quiet o gf16)

theorem case0LQ1LL : Answer (some (false,false,16),some (true,false,11)) (some 9172) := by
  let o : Hole := (some (false,false,16),some (true,false,11))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 9170) (cert o 2 f0 f244 rfl) ?_
  refine Path.join (m := 8965) (quiet o gf244) ?_
  refine Path.join (m := 8963) (cert o 2 f245 f246 rfl) ?_
  refine Path.join (m := 8926) (quiet o gf246) ?_
  refine Path.join (m := 8922) (quiet o gf247) ?_
  refine Path.join (m := 8799) (quiet o gf248) ?_
  refine Path.join (m := 8319) (quiet o gf111) ?_
  refine Path.join (m := 7839) (quiet o gf112) ?_
  refine Path.join (m := 7569) (quiet o gf113) ?_
  refine Path.join (m := 7566) (quiet o gf114) ?_
  refine Path.join (m := 7086) (quiet o gf115) ?_
  refine Path.join (m := 6896) (quiet o gf116) ?_
  refine Path.join (m := 6894) (cert o 2 f117 f249 rfl) ?_
  refine Path.join (m := 6414) (quiet o gf249) ?_
  refine Path.join (m := 6209) (quiet o gf250) ?_
  refine Path.join (m := 6207) (cert o 2 f251 f252 rfl) ?_
  refine Path.join (m := 6170) (quiet o gf252) ?_
  refine Path.join (m := 6166) (quiet o gf253) ?_
  refine Path.join (m := 5686) (quiet o gf254) ?_
  refine Path.join (m := 5206) (quiet o gf255) ?_
  refine Path.join (m := 4726) (quiet o gf256) ?_
  refine Path.join (m := 4246) (quiet o gf257) ?_
  refine Path.join (m := 3766) (quiet o gf258) ?_
  refine Path.join (m := 3286) (quiet o gf259) ?_
  refine Path.join (m := 2806) (quiet o gf260) ?_
  refine Path.join (m := 2365) (quiet o gf261) ?_
  refine Path.join (m := 1885) (quiet o gf185) ?_
  refine Path.join (m := 1405) (quiet o gf186) ?_
  refine Path.join (m := 925) (quiet o gf187) ?_
  refine Path.join (m := 445) (quiet o gf188) ?_
  exact (quiet o gf189)

theorem case0LQ1LM : Answer (some (false,false,16),some (true,false,12)) (some 2786) := by
  let o : Hole := (some (false,false,16),some (true,false,12))
  refine Path.close (b := f17) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2784) (cert o 2 f0 f5 rfl) ?_
  refine Path.join (m := 2783) (quiet o gf5) ?_
  refine Path.join (m := 2718) (quiet o gf6) ?_
  refine Path.join (m := 2238) (quiet o gf7) ?_
  refine Path.join (m := 1758) (quiet o gf8) ?_
  refine Path.join (m := 1278) (quiet o gf9) ?_
  refine Path.join (m := 958) (quiet o gf10) ?_
  refine Path.join (m := 956) (cert o 2 f11 f13 rfl) ?_
  refine Path.join (m := 955) (quiet o gf13) ?_
  refine Path.join (m := 740) (quiet o gf14) ?_
  refine Path.join (m := 260) (quiet o gf15) ?_
  exact (quiet o gf16)

theorem case0LQ1LO : Answer (some (false,false,16),some (true,false,14)) (some 8) := by
  let o : Hole := (some (false,false,16),some (true,false,14))
  refine Path.close (b := f266) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 6) (cert o 2 f0 f262 rfl) ?_
  refine Path.join (m := 4) (quiet o gf262) ?_
  refine Path.join (m := 3) (cert o 1 f263 f264 rfl) ?_
  refine Path.join (m := 2) (quiet o gf264) ?_
  exact (quiet o gf265)

theorem case0LQ1LP : Answer (some (false,false,16),some (true,false,15)) (some 3344) := by
  let o : Hole := (some (false,false,16),some (true,false,15))
  refine Path.close (b := f279) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3342) (cert o 2 f0 f267 rfl) ?_
  refine Path.join (m := 2862) (quiet o gf267) ?_
  refine Path.join (m := 2627) (quiet o gf268) ?_
  refine Path.join (m := 2625) (cert o 2 f269 f270 rfl) ?_
  refine Path.join (m := 2620) (quiet o gf270) ?_
  refine Path.join (m := 2140) (quiet o gf271) ?_
  refine Path.join (m := 1660) (quiet o gf272) ?_
  refine Path.join (m := 1180) (quiet o gf273) ?_
  refine Path.join (m := 700) (quiet o gf274) ?_
  refine Path.join (m := 220) (quiet o gf275) ?_
  refine Path.join (m := 32) (quiet o gf276) ?_
  refine Path.join (m := 30) (cert o 2 f277 f278 rfl) ?_
  exact (quiet o gf278)

theorem case0LQ1RB : Answer (some (false,false,16),some (true,true,1)) (some 3) := by
  let o : Hole := (some (false,false,16),some (true,true,1))
  refine Path.close (b := f281) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 1) (cert o 2 f0 f280 rfl) ?_
  exact (quiet o gf280)

theorem case0LQ1RC : Answer (some (false,false,16),some (true,true,2)) (some 3592) := by
  let o : Hole := (some (false,false,16),some (true,true,2))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3590) (cert o 2 f0 f282 rfl) ?_
  refine Path.join (m := 3589) (quiet o gf282) ?_
  refine Path.join (m := 3588) (quiet o gf283) ?_
  refine Path.join (m := 3587) (quiet o gf284) ?_
  refine Path.join (m := 3586) (quiet o gf223) ?_
  refine Path.join (m := 3585) (quiet o gf200) ?_
  refine Path.join (m := 3584) (quiet o gf18) ?_
  refine Path.join (m := 3514) (quiet o gf19) ?_
  refine Path.join (m := 3513) (quiet o gf20) ?_
  refine Path.join (m := 3511) (quiet o gf21) ?_
  refine Path.join (m := 3428) (quiet o gf22) ?_
  refine Path.join (m := 3424) (quiet o gf23) ?_
  refine Path.join (m := 3423) (quiet o gf24) ?_
  refine Path.join (m := 2943) (quiet o gf25) ?_
  refine Path.join (m := 2463) (quiet o gf26) ?_
  refine Path.join (m := 1983) (quiet o gf27) ?_
  refine Path.join (m := 1503) (quiet o gf28) ?_
  refine Path.join (m := 1023) (quiet o gf29) ?_
  refine Path.join (m := 649) (quiet o gf30) ?_
  refine Path.join (m := 647) (cert o 2 f31 f285 rfl) ?_
  refine Path.join (m := 646) (quiet o gf285) ?_
  refine Path.join (m := 645) (quiet o gf286) ?_
  refine Path.join (m := 644) (quiet o gf287) ?_
  refine Path.join (m := 643) (quiet o gf225) ?_
  refine Path.join (m := 642) (quiet o gf201) ?_
  refine Path.join (m := 641) (quiet o gf32) ?_
  refine Path.join (m := 348) (quiet o gf33) ?_
  refine Path.join (m := 346) (quiet o gf34) ?_
  refine Path.join (m := 31) (quiet o gf35) ?_
  refine Path.join (m := 27) (quiet o gf36) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case0LQ1RG : Answer (some (false,false,16),some (true,true,6)) (some 8126) := by
  let o : Hole := (some (false,false,16),some (true,true,6))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8124) (cert o 2 f0 f288 rfl) ?_
  refine Path.join (m := 8122) (quiet o gf288) ?_
  refine Path.join (m := 8025) (quiet o gf289) ?_
  refine Path.join (m := 7545) (quiet o gf160) ?_
  refine Path.join (m := 7065) (quiet o gf161) ?_
  refine Path.join (m := 6728) (quiet o gf162) ?_
  refine Path.join (m := 6726) (cert o 2 f163 f290 rfl) ?_
  refine Path.join (m := 6724) (quiet o gf290) ?_
  refine Path.join (m := 6453) (quiet o gf291) ?_
  refine Path.join (m := 6452) (quiet o gf168) ?_
  refine Path.join (m := 5972) (quiet o gf169) ?_
  refine Path.join (m := 5492) (quiet o gf170) ?_
  refine Path.join (m := 5012) (quiet o gf171) ?_
  refine Path.join (m := 4532) (quiet o gf172) ?_
  refine Path.join (m := 4052) (quiet o gf173) ?_
  refine Path.join (m := 3572) (quiet o gf174) ?_
  refine Path.join (m := 3092) (quiet o gf175) ?_
  refine Path.join (m := 2890) (quiet o gf176) ?_
  refine Path.join (m := 2888) (cert o 2 f177 f292 rfl) ?_
  refine Path.join (m := 2886) (quiet o gf292) ?_
  refine Path.join (m := 2406) (quiet o gf293) ?_
  refine Path.join (m := 2369) (quiet o gf294) ?_
  refine Path.join (m := 2365) (quiet o gf184) ?_
  refine Path.join (m := 1885) (quiet o gf185) ?_
  refine Path.join (m := 1405) (quiet o gf186) ?_
  refine Path.join (m := 925) (quiet o gf187) ?_
  refine Path.join (m := 445) (quiet o gf188) ?_
  exact (quiet o gf189)

theorem case0LQ1RJ : Answer (some (false,false,16),some (true,true,9)) (some 3596) := by
  let o : Hole := (some (false,false,16),some (true,true,9))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3593) (cert o 3 f0 f295 rfl) ?_
  refine Path.join (m := 3592) (quiet o gf295) ?_
  refine Path.join (m := 3591) (quiet o gf282) ?_
  refine Path.join (m := 3590) (quiet o gf283) ?_
  refine Path.join (m := 3589) (quiet o gf284) ?_
  refine Path.join (m := 3588) (quiet o gf223) ?_
  refine Path.join (m := 3587) (quiet o gf200) ?_
  refine Path.join (m := 3586) (quiet o gf18) ?_
  refine Path.join (m := 3516) (quiet o gf19) ?_
  refine Path.join (m := 3515) (quiet o gf20) ?_
  refine Path.join (m := 3513) (quiet o gf21) ?_
  refine Path.join (m := 3430) (quiet o gf22) ?_
  refine Path.join (m := 3426) (quiet o gf23) ?_
  refine Path.join (m := 3425) (quiet o gf24) ?_
  refine Path.join (m := 2945) (quiet o gf25) ?_
  refine Path.join (m := 2465) (quiet o gf26) ?_
  refine Path.join (m := 1985) (quiet o gf27) ?_
  refine Path.join (m := 1505) (quiet o gf28) ?_
  refine Path.join (m := 1025) (quiet o gf29) ?_
  refine Path.join (m := 651) (quiet o gf30) ?_
  refine Path.join (m := 648) (cert o 3 f31 f296 rfl) ?_
  refine Path.join (m := 647) (quiet o gf296) ?_
  refine Path.join (m := 646) (quiet o gf285) ?_
  refine Path.join (m := 645) (quiet o gf286) ?_
  refine Path.join (m := 644) (quiet o gf287) ?_
  refine Path.join (m := 643) (quiet o gf225) ?_
  refine Path.join (m := 642) (quiet o gf201) ?_
  refine Path.join (m := 641) (quiet o gf32) ?_
  refine Path.join (m := 348) (quiet o gf33) ?_
  refine Path.join (m := 346) (quiet o gf34) ?_
  refine Path.join (m := 31) (quiet o gf35) ?_
  refine Path.join (m := 27) (quiet o gf36) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case0LQ1RP : Answer (some (false,false,16),some (true,true,15)) (some 3350) := by
  let o : Hole := (some (false,false,16),some (true,true,15))
  refine Path.close (b := f279) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3348) (cert o 2 f0 f297 rfl) ?_
  refine Path.join (m := 3346) (quiet o gf297) ?_
  refine Path.join (m := 2866) (quiet o gf267) ?_
  refine Path.join (m := 2631) (quiet o gf268) ?_
  refine Path.join (m := 2629) (cert o 2 f269 f298 rfl) ?_
  refine Path.join (m := 2627) (quiet o gf298) ?_
  refine Path.join (m := 2622) (quiet o gf270) ?_
  refine Path.join (m := 2142) (quiet o gf271) ?_
  refine Path.join (m := 1662) (quiet o gf272) ?_
  refine Path.join (m := 1182) (quiet o gf273) ?_
  refine Path.join (m := 702) (quiet o gf274) ?_
  refine Path.join (m := 222) (quiet o gf275) ?_
  refine Path.join (m := 34) (quiet o gf276) ?_
  refine Path.join (m := 32) (cert o 2 f277 f299 rfl) ?_
  refine Path.join (m := 30) (quiet o gf299) ?_
  exact (quiet o gf278)

theorem case0RBX (q : Slot) : Answer (some (false,true,1),q) (some 3584) := by
  let o : Hole := (some (false,true,1),q)
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3583) (cert o 1 f0 f223 rfl) ?_
  refine Path.join (m := 3582) (quiet o gf223) ?_
  refine Path.join (m := 3581) (quiet o gf200) ?_
  refine Path.join (m := 3580) (quiet o gf18) ?_
  refine Path.join (m := 3510) (quiet o gf19) ?_
  refine Path.join (m := 3509) (quiet o gf20) ?_
  refine Path.join (m := 3507) (quiet o gf21) ?_
  refine Path.join (m := 3424) (quiet o gf22) ?_
  refine Path.join (m := 3420) (quiet o gf23) ?_
  refine Path.join (m := 3419) (quiet o gf24) ?_
  refine Path.join (m := 2939) (quiet o gf25) ?_
  refine Path.join (m := 2459) (quiet o gf26) ?_
  refine Path.join (m := 1979) (quiet o gf27) ?_
  refine Path.join (m := 1499) (quiet o gf28) ?_
  refine Path.join (m := 1019) (quiet o gf29) ?_
  refine Path.join (m := 645) (quiet o gf30) ?_
  refine Path.join (m := 644) (cert o 1 f31 f225 rfl) ?_
  refine Path.join (m := 643) (quiet o gf225) ?_
  refine Path.join (m := 642) (quiet o gf201) ?_
  refine Path.join (m := 641) (quiet o gf32) ?_
  refine Path.join (m := 348) (quiet o gf33) ?_
  refine Path.join (m := 346) (quiet o gf34) ?_
  refine Path.join (m := 31) (quiet o gf35) ?_
  refine Path.join (m := 27) (quiet o gf36) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case0RCX (q : Slot) : Answer (some (false,true,2),q) (some 7134) := by
  let o : Hole := (some (false,true,2),q)
  refine Path.close (b := f322) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 7133) (cert o 1 f0 f300 rfl) ?_
  refine Path.join (m := 7132) (quiet o gf300) ?_
  refine Path.join (m := 6971) (quiet o gf301) ?_
  refine Path.join (m := 6821) (quiet o gf302) ?_
  refine Path.join (m := 6820) (cert o 1 f303 f304 rfl) ?_
  refine Path.join (m := 6819) (quiet o gf304) ?_
  refine Path.join (m := 6339) (quiet o gf305) ?_
  refine Path.join (m := 5859) (quiet o gf306) ?_
  refine Path.join (m := 5379) (quiet o gf307) ?_
  refine Path.join (m := 4899) (quiet o gf308) ?_
  refine Path.join (m := 4419) (quiet o gf309) ?_
  refine Path.join (m := 3939) (quiet o gf310) ?_
  refine Path.join (m := 3459) (quiet o gf311) ?_
  refine Path.join (m := 2979) (quiet o gf312) ?_
  refine Path.join (m := 2499) (quiet o gf313) ?_
  refine Path.join (m := 2019) (quiet o gf314) ?_
  refine Path.join (m := 1539) (quiet o gf315) ?_
  refine Path.join (m := 1059) (quiet o gf316) ?_
  refine Path.join (m := 614) (quiet o gf317) ?_
  refine Path.join (m := 613) (cert o 1 f318 f319 rfl) ?_
  refine Path.join (m := 612) (quiet o gf319) ?_
  refine Path.join (m := 132) (quiet o gf320) ?_
  exact (quiet o gf321)

theorem case0REX (q : Slot) : Answer (some (false,true,4),q) (some 8860) := by
  let o : Hole := (some (false,true,4),q)
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8859) (cert o 1 f0 f323 rfl) ?_
  refine Path.join (m := 8858) (quiet o gf323) ?_
  refine Path.join (m := 8857) (quiet o gf210) ?_
  refine Path.join (m := 8856) (quiet o gf211) ?_
  refine Path.join (m := 8783) (quiet o gf212) ?_
  refine Path.join (m := 8780) (quiet o gf158) ?_
  refine Path.join (m := 8689) (quiet o gf159) ?_
  refine Path.join (m := 8209) (quiet o gf160) ?_
  refine Path.join (m := 7729) (quiet o gf161) ?_
  refine Path.join (m := 7392) (quiet o gf162) ?_
  refine Path.join (m := 7391) (cert o 1 f163 f324 rfl) ?_
  refine Path.join (m := 7390) (quiet o gf324) ?_
  refine Path.join (m := 7389) (quiet o gf213) ?_
  refine Path.join (m := 7388) (quiet o gf214) ?_
  refine Path.join (m := 7156) (quiet o gf215) ?_
  refine Path.join (m := 7154) (quiet o gf216) ?_
  refine Path.join (m := 6897) (quiet o gf167) ?_
  refine Path.join (m := 6896) (quiet o gf168) ?_
  refine Path.join (m := 6416) (quiet o gf169) ?_
  refine Path.join (m := 5936) (quiet o gf170) ?_
  refine Path.join (m := 5456) (quiet o gf171) ?_
  refine Path.join (m := 4976) (quiet o gf172) ?_
  refine Path.join (m := 4496) (quiet o gf173) ?_
  refine Path.join (m := 4016) (quiet o gf174) ?_
  refine Path.join (m := 3536) (quiet o gf175) ?_
  refine Path.join (m := 3334) (quiet o gf176) ?_
  refine Path.join (m := 3333) (cert o 1 f177 f325 rfl) ?_
  refine Path.join (m := 3332) (quiet o gf325) ?_
  refine Path.join (m := 3331) (quiet o gf217) ?_
  refine Path.join (m := 3330) (quiet o gf218) ?_
  refine Path.join (m := 2867) (quiet o gf219) ?_
  refine Path.join (m := 2864) (quiet o gf181) ?_
  refine Path.join (m := 2384) (quiet o gf182) ?_
  refine Path.join (m := 2369) (quiet o gf183) ?_
  refine Path.join (m := 2365) (quiet o gf184) ?_
  refine Path.join (m := 1885) (quiet o gf185) ?_
  refine Path.join (m := 1405) (quiet o gf186) ?_
  refine Path.join (m := 925) (quiet o gf187) ?_
  refine Path.join (m := 445) (quiet o gf188) ?_
  exact (quiet o gf189)

theorem case0RFX (q : Slot) : Answer (some (false,true,5),q) (some 8596) := by
  let o : Hole := (some (false,true,5),q)
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8595) (cert o 1 f0 f326 rfl) ?_
  refine Path.join (m := 8594) (quiet o gf326) ?_
  refine Path.join (m := 8593) (quiet o gf327) ?_
  refine Path.join (m := 8517) (quiet o gf328) ?_
  refine Path.join (m := 8516) (quiet o gf229) ?_
  refine Path.join (m := 8425) (quiet o gf159) ?_
  refine Path.join (m := 7945) (quiet o gf160) ?_
  refine Path.join (m := 7465) (quiet o gf161) ?_
  refine Path.join (m := 7128) (quiet o gf162) ?_
  refine Path.join (m := 7127) (cert o 1 f163 f329 rfl) ?_
  refine Path.join (m := 7126) (quiet o gf329) ?_
  refine Path.join (m := 7125) (quiet o gf330) ?_
  refine Path.join (m := 6896) (quiet o gf331) ?_
  refine Path.join (m := 6416) (quiet o gf169) ?_
  refine Path.join (m := 5936) (quiet o gf170) ?_
  refine Path.join (m := 5456) (quiet o gf171) ?_
  refine Path.join (m := 4976) (quiet o gf172) ?_
  refine Path.join (m := 4496) (quiet o gf173) ?_
  refine Path.join (m := 4016) (quiet o gf174) ?_
  refine Path.join (m := 3536) (quiet o gf175) ?_
  refine Path.join (m := 3334) (quiet o gf176) ?_
  refine Path.join (m := 3333) (cert o 1 f177 f332 rfl) ?_
  refine Path.join (m := 3332) (quiet o gf332) ?_
  refine Path.join (m := 3331) (quiet o gf333) ?_
  refine Path.join (m := 2865) (quiet o gf334) ?_
  refine Path.join (m := 2864) (quiet o gf235) ?_
  refine Path.join (m := 2384) (quiet o gf182) ?_
  refine Path.join (m := 2369) (quiet o gf183) ?_
  refine Path.join (m := 2365) (quiet o gf184) ?_
  refine Path.join (m := 1885) (quiet o gf185) ?_
  refine Path.join (m := 1405) (quiet o gf186) ?_
  refine Path.join (m := 925) (quiet o gf187) ?_
  refine Path.join (m := 445) (quiet o gf188) ?_
  exact (quiet o gf189)

theorem case0RGX (q : Slot) : Answer (some (false,true,6),q) (some 2948) := by
  let o : Hole := (some (false,true,6),q)
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2947) (cert o 1 f0 f335 rfl) ?_
  refine Path.join (m := 2946) (quiet o gf335) ?_
  refine Path.join (m := 2872) (quiet o gf336) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case0RMX (q : Slot) : Answer (some (false,true,12),q) (some 8860) := by
  let o : Hole := (some (false,true,12),q)
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8859) (cert o 1 f0 f344 rfl) ?_
  refine Path.join (m := 8858) (quiet o gf344) ?_
  refine Path.join (m := 8857) (quiet o gf210) ?_
  refine Path.join (m := 8856) (quiet o gf211) ?_
  refine Path.join (m := 8783) (quiet o gf212) ?_
  refine Path.join (m := 8780) (quiet o gf158) ?_
  refine Path.join (m := 8689) (quiet o gf159) ?_
  refine Path.join (m := 8209) (quiet o gf160) ?_
  refine Path.join (m := 7729) (quiet o gf161) ?_
  refine Path.join (m := 7392) (quiet o gf162) ?_
  refine Path.join (m := 7391) (cert o 1 f163 f345 rfl) ?_
  refine Path.join (m := 7390) (quiet o gf345) ?_
  refine Path.join (m := 7389) (quiet o gf213) ?_
  refine Path.join (m := 7388) (quiet o gf214) ?_
  refine Path.join (m := 7156) (quiet o gf215) ?_
  refine Path.join (m := 7154) (quiet o gf216) ?_
  refine Path.join (m := 6897) (quiet o gf167) ?_
  refine Path.join (m := 6896) (quiet o gf168) ?_
  refine Path.join (m := 6416) (quiet o gf169) ?_
  refine Path.join (m := 5936) (quiet o gf170) ?_
  refine Path.join (m := 5456) (quiet o gf171) ?_
  refine Path.join (m := 4976) (quiet o gf172) ?_
  refine Path.join (m := 4496) (quiet o gf173) ?_
  refine Path.join (m := 4016) (quiet o gf174) ?_
  refine Path.join (m := 3536) (quiet o gf175) ?_
  refine Path.join (m := 3334) (quiet o gf176) ?_
  refine Path.join (m := 3333) (cert o 1 f177 f346 rfl) ?_
  refine Path.join (m := 3332) (quiet o gf346) ?_
  refine Path.join (m := 3331) (quiet o gf217) ?_
  refine Path.join (m := 3330) (quiet o gf218) ?_
  refine Path.join (m := 2867) (quiet o gf219) ?_
  refine Path.join (m := 2864) (quiet o gf181) ?_
  refine Path.join (m := 2384) (quiet o gf182) ?_
  refine Path.join (m := 2369) (quiet o gf183) ?_
  refine Path.join (m := 2365) (quiet o gf184) ?_
  refine Path.join (m := 1885) (quiet o gf185) ?_
  refine Path.join (m := 1405) (quiet o gf186) ?_
  refine Path.join (m := 925) (quiet o gf187) ?_
  refine Path.join (m := 445) (quiet o gf188) ?_
  exact (quiet o gf189)
end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.case0RMX
