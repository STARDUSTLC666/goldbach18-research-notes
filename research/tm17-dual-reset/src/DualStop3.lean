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

theorem precase1LQ0LC : Path (some (true,false,16),some (false,false,2)) 2208 (signal 7 5) (view f600) := by
  let o : Hole := (some (true,false,16),some (false,false,2))
  rw [←firstView]
  refine Path.join (m := 2206) (cert o 2 f0 f595 rfl) ?_
  refine Path.join (m := 1726) (quiet o gf595) ?_
  refine Path.join (m := 1246) (quiet o gf596) ?_
  refine Path.join (m := 766) (quiet o gf597) ?_
  refine Path.join (m := 286) (quiet o gf598) ?_
  exact (quiet o gf599)

theorem case1LQ0LG : Answer (some (true,false,16),some (false,false,6)) (some 3488) := by
  let o : Hole := (some (true,false,16),some (false,false,6))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3486) (cert o 2 f0 f204 rfl) ?_
  refine Path.join (m := 3420) (quiet o gf204) ?_
  refine Path.join (m := 3418) (quiet o gf205) ?_
  refine Path.join (m := 3417) (quiet o gf24) ?_
  refine Path.join (m := 2937) (quiet o gf25) ?_
  refine Path.join (m := 2457) (quiet o gf26) ?_
  refine Path.join (m := 1977) (quiet o gf27) ?_
  refine Path.join (m := 1497) (quiet o gf28) ?_
  refine Path.join (m := 1017) (quiet o gf29) ?_
  refine Path.join (m := 643) (quiet o gf30) ?_
  refine Path.join (m := 641) (cert o 2 f31 f208 rfl) ?_
  refine Path.join (m := 349) (quiet o gf208) ?_
  refine Path.join (m := 348) (quiet o gf209) ?_
  refine Path.join (m := 346) (quiet o gf34) ?_
  refine Path.join (m := 31) (quiet o gf35) ?_
  refine Path.join (m := 27) (quiet o gf36) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case1LQ0LH : Answer (some (true,false,16),some (false,false,7)) (some 8120) := by
  let o : Hole := (some (true,false,16),some (false,false,7))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8118) (cert o 2 f0 f289 rfl) ?_
  refine Path.join (m := 8021) (quiet o gf289) ?_
  refine Path.join (m := 7541) (quiet o gf160) ?_
  refine Path.join (m := 7061) (quiet o gf161) ?_
  refine Path.join (m := 6724) (quiet o gf162) ?_
  refine Path.join (m := 6722) (cert o 2 f163 f291 rfl) ?_
  refine Path.join (m := 6451) (quiet o gf291) ?_
  refine Path.join (m := 6450) (quiet o gf168) ?_
  refine Path.join (m := 5970) (quiet o gf169) ?_
  refine Path.join (m := 5490) (quiet o gf170) ?_
  refine Path.join (m := 5010) (quiet o gf171) ?_
  refine Path.join (m := 4530) (quiet o gf172) ?_
  refine Path.join (m := 4050) (quiet o gf173) ?_
  refine Path.join (m := 3570) (quiet o gf174) ?_
  refine Path.join (m := 3090) (quiet o gf175) ?_
  refine Path.join (m := 2888) (quiet o gf176) ?_
  refine Path.join (m := 2886) (cert o 2 f177 f293 rfl) ?_
  refine Path.join (m := 2406) (quiet o gf293) ?_
  refine Path.join (m := 2369) (quiet o gf294) ?_
  refine Path.join (m := 2365) (quiet o gf184) ?_
  refine Path.join (m := 1885) (quiet o gf185) ?_
  refine Path.join (m := 1405) (quiet o gf186) ?_
  refine Path.join (m := 925) (quiet o gf187) ?_
  refine Path.join (m := 445) (quiet o gf188) ?_
  exact (quiet o gf189)

theorem case1LQ0LJ : Answer (some (true,false,16),some (false,false,9)) (some 7) := by
  let o : Hole := (some (true,false,16),some (false,false,9))
  refine Path.close (b := f502) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 4) (cert o 3 f0 f601 rfl) ?_
  refine Path.join (m := 2) (quiet o gf601) ?_
  refine Path.join (m := 1) (quiet o gf500) ?_
  exact (quiet o gf501)

theorem case1LQ0LL : Answer (some (true,false,16),some (false,false,11)) (some 3226) := by
  let o : Hole := (some (true,false,16),some (false,false,11))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3224) (cert o 2 f0 f602 rfl) ?_
  refine Path.join (m := 3220) (quiet o gf602) ?_
  refine Path.join (m := 3219) (quiet o gf20) ?_
  refine Path.join (m := 3217) (quiet o gf21) ?_
  refine Path.join (m := 3134) (quiet o gf22) ?_
  refine Path.join (m := 3130) (quiet o gf23) ?_
  refine Path.join (m := 3129) (quiet o gf24) ?_
  refine Path.join (m := 2649) (quiet o gf25) ?_
  refine Path.join (m := 2169) (quiet o gf26) ?_
  refine Path.join (m := 1689) (quiet o gf27) ?_
  refine Path.join (m := 1209) (quiet o gf28) ?_
  refine Path.join (m := 729) (quiet o gf29) ?_
  refine Path.join (m := 355) (quiet o gf30) ?_
  refine Path.join (m := 353) (cert o 2 f31 f603 rfl) ?_
  refine Path.join (m := 349) (quiet o gf603) ?_
  refine Path.join (m := 348) (quiet o gf209) ?_
  refine Path.join (m := 346) (quiet o gf34) ?_
  refine Path.join (m := 31) (quiet o gf35) ?_
  refine Path.join (m := 27) (quiet o gf36) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case1LQ0LO : Answer (some (true,false,16),some (false,false,14)) (some 3270) := by
  let o : Hole := (some (true,false,16),some (false,false,14))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3268) (cert o 2 f0 f604 rfl) ?_
  refine Path.join (m := 3267) (quiet o gf604) ?_
  refine Path.join (m := 3265) (cert o 2 f605 f606 rfl) ?_
  refine Path.join (m := 3264) (quiet o gf606) ?_
  refine Path.join (m := 3263) (quiet o gf506) ?_
  refine Path.join (m := 3189) (quiet o gf507) ?_
  refine Path.join (m := 3187) (quiet o gf21) ?_
  refine Path.join (m := 3104) (quiet o gf22) ?_
  refine Path.join (m := 3100) (quiet o gf23) ?_
  refine Path.join (m := 3099) (quiet o gf24) ?_
  refine Path.join (m := 2619) (quiet o gf25) ?_
  refine Path.join (m := 2139) (quiet o gf26) ?_
  refine Path.join (m := 1659) (quiet o gf27) ?_
  refine Path.join (m := 1179) (quiet o gf28) ?_
  refine Path.join (m := 699) (quiet o gf29) ?_
  refine Path.join (m := 325) (quiet o gf30) ?_
  refine Path.join (m := 323) (cert o 2 f31 f607 rfl) ?_
  refine Path.join (m := 322) (quiet o gf607) ?_
  refine Path.join (m := 320) (cert o 2 f608 f609 rfl) ?_
  refine Path.join (m := 319) (quiet o gf609) ?_
  refine Path.join (m := 318) (quiet o gf509) ?_
  refine Path.join (m := 29) (quiet o gf510) ?_
  refine Path.join (m := 27) (quiet o gf511) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem precase1LQ0LP : Path (some (true,false,16),some (false,false,15)) 567 (signal 7 5) (view f612) := by
  rw [←firstView]
  refine Path.join (m := 565) (cert (some (true,false,16),some (false,false,15)) 2 f0 f610 rfl) ?_
  refine Path.join (m := 85) (quiet (some (true,false,16),some (false,false,15)) gf610) ?_
  exact (quiet (some (true,false,16),some (false,false,15)) gf611)

theorem precase1LQ0LQ : Path (some (true,false,16),some (false,false,16)) 2210 (signal 7 5) (view f600) := by
  let o : Hole := (some (true,false,16),some (false,false,16))
  rw [←firstView]
  refine Path.join (m := 2207) (cert o 3 f0 f613 rfl) ?_
  refine Path.join (m := 2206) (quiet o gf613) ?_
  refine Path.join (m := 1726) (quiet o gf595) ?_
  refine Path.join (m := 1246) (quiet o gf596) ?_
  refine Path.join (m := 766) (quiet o gf597) ?_
  refine Path.join (m := 286) (quiet o gf598) ?_
  exact (quiet o gf599)

theorem case1LQ0RB : Answer (some (true,false,16),some (false,true,1)) (some 3588) := by
  let o : Hole := (some (true,false,16),some (false,true,1))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3586) (cert o 2 f0 f284 rfl) ?_
  refine Path.join (m := 3585) (quiet o gf284) ?_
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
  refine Path.join (m := 645) (cert o 2 f31 f287 rfl) ?_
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

theorem case1LQ0RC : Answer (some (true,false,16),some (false,true,2)) (some 7140) := by
  let o : Hole := (some (true,false,16),some (false,true,2))
  refine Path.close (b := f322) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 7138) (cert o 2 f0 f524 rfl) ?_
  refine Path.join (m := 7137) (quiet o gf524) ?_
  refine Path.join (m := 7136) (quiet o gf300) ?_
  refine Path.join (m := 6975) (quiet o gf301) ?_
  refine Path.join (m := 6825) (quiet o gf302) ?_
  refine Path.join (m := 6823) (cert o 2 f303 f527 rfl) ?_
  refine Path.join (m := 6822) (quiet o gf527) ?_
  refine Path.join (m := 6821) (quiet o gf304) ?_
  refine Path.join (m := 6341) (quiet o gf305) ?_
  refine Path.join (m := 5861) (quiet o gf306) ?_
  refine Path.join (m := 5381) (quiet o gf307) ?_
  refine Path.join (m := 4901) (quiet o gf308) ?_
  refine Path.join (m := 4421) (quiet o gf309) ?_
  refine Path.join (m := 3941) (quiet o gf310) ?_
  refine Path.join (m := 3461) (quiet o gf311) ?_
  refine Path.join (m := 2981) (quiet o gf312) ?_
  refine Path.join (m := 2501) (quiet o gf313) ?_
  refine Path.join (m := 2021) (quiet o gf314) ?_
  refine Path.join (m := 1541) (quiet o gf315) ?_
  refine Path.join (m := 1061) (quiet o gf316) ?_
  refine Path.join (m := 616) (quiet o gf317) ?_
  refine Path.join (m := 614) (cert o 2 f318 f530 rfl) ?_
  refine Path.join (m := 613) (quiet o gf530) ?_
  refine Path.join (m := 612) (quiet o gf319) ?_
  refine Path.join (m := 132) (quiet o gf320) ?_
  exact (quiet o gf321)

theorem case1LQ0RE : Answer (some (true,false,16),some (false,true,4)) (some 2) := by
  refine Path.close (b := f531) ?_ rfl rfl rfl
  rw [←firstView]
  exact (cert (some (true,false,16),some (false,true,4)) 2 f0 f531 rfl)

theorem case1LQ0RF : Answer (some (true,false,16),some (false,true,5)) (some 8602) := by
  let o : Hole := (some (true,false,16),some (false,true,5))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8600) (cert o 2 f0 f532 rfl) ?_
  refine Path.join (m := 8599) (quiet o gf532) ?_
  refine Path.join (m := 8598) (quiet o gf326) ?_
  refine Path.join (m := 8597) (quiet o gf327) ?_
  refine Path.join (m := 8521) (quiet o gf328) ?_
  refine Path.join (m := 8520) (quiet o gf229) ?_
  refine Path.join (m := 8429) (quiet o gf159) ?_
  refine Path.join (m := 7949) (quiet o gf160) ?_
  refine Path.join (m := 7469) (quiet o gf161) ?_
  refine Path.join (m := 7132) (quiet o gf162) ?_
  refine Path.join (m := 7130) (cert o 2 f163 f535 rfl) ?_
  refine Path.join (m := 7129) (quiet o gf535) ?_
  refine Path.join (m := 7128) (quiet o gf329) ?_
  refine Path.join (m := 7127) (quiet o gf330) ?_
  refine Path.join (m := 6898) (quiet o gf331) ?_
  refine Path.join (m := 6418) (quiet o gf169) ?_
  refine Path.join (m := 5938) (quiet o gf170) ?_
  refine Path.join (m := 5458) (quiet o gf171) ?_
  refine Path.join (m := 4978) (quiet o gf172) ?_
  refine Path.join (m := 4498) (quiet o gf173) ?_
  refine Path.join (m := 4018) (quiet o gf174) ?_
  refine Path.join (m := 3538) (quiet o gf175) ?_
  refine Path.join (m := 3336) (quiet o gf176) ?_
  refine Path.join (m := 3334) (cert o 2 f177 f538 rfl) ?_
  refine Path.join (m := 3333) (quiet o gf538) ?_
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

theorem case1LQ0RM : Answer (some (true,false,16),some (false,true,12)) (some 4) := by
  let o : Hole := (some (true,false,16),some (false,true,12))
  refine Path.close (b := f531) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2) (cert o 2 f0 f539 rfl) ?_
  refine Path.join (m := 1) (quiet o gf539) ?_
  exact (quiet o gf540)

theorem case1LQ0RN : Answer (some (true,false,16),some (false,true,13)) (some 8872) := by
  let o : Hole := (some (true,false,16),some (false,true,13))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8870) (cert o 2 f0 f541 rfl) ?_
  refine Path.join (m := 8869) (quiet o gf541) ?_
  refine Path.join (m := 8868) (quiet o gf347) ?_
  refine Path.join (m := 8867) (quiet o gf348) ?_
  refine Path.join (m := 8866) (quiet o gf323) ?_
  refine Path.join (m := 8865) (quiet o gf210) ?_
  refine Path.join (m := 8864) (quiet o gf211) ?_
  refine Path.join (m := 8791) (quiet o gf212) ?_
  refine Path.join (m := 8788) (quiet o gf158) ?_
  refine Path.join (m := 8697) (quiet o gf159) ?_
  refine Path.join (m := 8217) (quiet o gf160) ?_
  refine Path.join (m := 7737) (quiet o gf161) ?_
  refine Path.join (m := 7400) (quiet o gf162) ?_
  refine Path.join (m := 7398) (cert o 2 f163 f542 rfl) ?_
  refine Path.join (m := 7397) (quiet o gf542) ?_
  refine Path.join (m := 7396) (quiet o gf349) ?_
  refine Path.join (m := 7395) (quiet o gf350) ?_
  refine Path.join (m := 7394) (quiet o gf324) ?_
  refine Path.join (m := 7393) (quiet o gf213) ?_
  refine Path.join (m := 7392) (quiet o gf214) ?_
  refine Path.join (m := 7160) (quiet o gf215) ?_
  refine Path.join (m := 7158) (quiet o gf216) ?_
  refine Path.join (m := 6901) (quiet o gf167) ?_
  refine Path.join (m := 6900) (quiet o gf168) ?_
  refine Path.join (m := 6420) (quiet o gf169) ?_
  refine Path.join (m := 5940) (quiet o gf170) ?_
  refine Path.join (m := 5460) (quiet o gf171) ?_
  refine Path.join (m := 4980) (quiet o gf172) ?_
  refine Path.join (m := 4500) (quiet o gf173) ?_
  refine Path.join (m := 4020) (quiet o gf174) ?_
  refine Path.join (m := 3540) (quiet o gf175) ?_
  refine Path.join (m := 3338) (quiet o gf176) ?_
  refine Path.join (m := 3336) (cert o 2 f177 f543 rfl) ?_
  refine Path.join (m := 3335) (quiet o gf543) ?_
  refine Path.join (m := 3334) (quiet o gf351) ?_
  refine Path.join (m := 3333) (quiet o gf352) ?_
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

theorem case1LQ0RQ : Answer (some (true,false,16),some (false,true,16)) (some 8878) := by
  let o : Hole := (some (true,false,16),some (false,true,16))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8876) (cert o 2 f0 f544 rfl) ?_
  refine Path.join (m := 8875) (quiet o gf544) ?_
  refine Path.join (m := 8874) (quiet o gf545) ?_
  refine Path.join (m := 8873) (quiet o gf546) ?_
  refine Path.join (m := 8872) (quiet o gf478) ?_
  refine Path.join (m := 8871) (quiet o gf348) ?_
  refine Path.join (m := 8870) (quiet o gf323) ?_
  refine Path.join (m := 8869) (quiet o gf210) ?_
  refine Path.join (m := 8868) (quiet o gf211) ?_
  refine Path.join (m := 8795) (quiet o gf212) ?_
  refine Path.join (m := 8792) (quiet o gf158) ?_
  refine Path.join (m := 8701) (quiet o gf159) ?_
  refine Path.join (m := 8221) (quiet o gf160) ?_
  refine Path.join (m := 7741) (quiet o gf161) ?_
  refine Path.join (m := 7404) (quiet o gf162) ?_
  refine Path.join (m := 7402) (cert o 2 f163 f547 rfl) ?_
  refine Path.join (m := 7401) (quiet o gf547) ?_
  refine Path.join (m := 7400) (quiet o gf548) ?_
  refine Path.join (m := 7399) (quiet o gf549) ?_
  refine Path.join (m := 7398) (quiet o gf480) ?_
  refine Path.join (m := 7397) (quiet o gf350) ?_
  refine Path.join (m := 7396) (quiet o gf324) ?_
  refine Path.join (m := 7395) (quiet o gf213) ?_
  refine Path.join (m := 7394) (quiet o gf214) ?_
  refine Path.join (m := 7162) (quiet o gf215) ?_
  refine Path.join (m := 7160) (quiet o gf216) ?_
  refine Path.join (m := 6903) (quiet o gf167) ?_
  refine Path.join (m := 6902) (quiet o gf168) ?_
  refine Path.join (m := 6422) (quiet o gf169) ?_
  refine Path.join (m := 5942) (quiet o gf170) ?_
  refine Path.join (m := 5462) (quiet o gf171) ?_
  refine Path.join (m := 4982) (quiet o gf172) ?_
  refine Path.join (m := 4502) (quiet o gf173) ?_
  refine Path.join (m := 4022) (quiet o gf174) ?_
  refine Path.join (m := 3542) (quiet o gf175) ?_
  refine Path.join (m := 3340) (quiet o gf176) ?_
  refine Path.join (m := 3338) (cert o 2 f177 f550 rfl) ?_
  refine Path.join (m := 3337) (quiet o gf550) ?_
  refine Path.join (m := 3336) (quiet o gf551) ?_
  refine Path.join (m := 3335) (quiet o gf552) ?_
  refine Path.join (m := 3334) (quiet o gf482) ?_
  refine Path.join (m := 3333) (quiet o gf352) ?_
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

theorem case1LQ1LB : Answer (some (true,false,16),some (true,false,1)) (some 3) := by
  let o : Hole := (some (true,false,16),some (true,false,1))
  refine Path.close (b := f502) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 1) (cert o 2 f0 f501 rfl) ?_
  exact (quiet o gf501)

theorem case1LQ1LC : Answer (some (true,false,16),some (true,false,2)) (some 3134) := by
  let o : Hole := (some (true,false,16),some (true,false,2))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3132) (cert o 2 f0 f614 rfl) ?_
  refine Path.join (m := 3073) (quiet o gf614) ?_
  refine Path.join (m := 2593) (quiet o gf25) ?_
  refine Path.join (m := 2113) (quiet o gf26) ?_
  refine Path.join (m := 1633) (quiet o gf27) ?_
  refine Path.join (m := 1153) (quiet o gf28) ?_
  refine Path.join (m := 673) (quiet o gf29) ?_
  refine Path.join (m := 299) (quiet o gf30) ?_
  refine Path.join (m := 297) (cert o 2 f31 f615 rfl) ?_
  refine Path.join (m := 26) (quiet o gf615) ?_
  exact (quiet o gf38)

theorem case1LQ1LD : Answer (some (true,false,16),some (true,false,3)) (some 6) := by
  let o : Hole := (some (true,false,16),some (true,false,3))
  refine Path.close (b := f266) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 4) (cert o 2 f0 f616 rfl) ?_
  refine Path.join (m := 3) (quiet o gf616) ?_
  refine Path.join (m := 2) (quiet o gf264) ?_
  exact (quiet o gf265)

theorem case1LQ1LE : Answer (some (true,false,16),some (true,false,4)) (some 3262) := by
  let o : Hole := (some (true,false,16),some (true,false,4))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3260) (cert o 2 f0 f617 rfl) ?_
  refine Path.join (m := 3259) (quiet o gf617) ?_
  refine Path.join (m := 3185) (quiet o gf507) ?_
  refine Path.join (m := 3183) (quiet o gf21) ?_
  refine Path.join (m := 3100) (quiet o gf22) ?_
  refine Path.join (m := 3096) (quiet o gf23) ?_
  refine Path.join (m := 3095) (quiet o gf24) ?_
  refine Path.join (m := 2615) (quiet o gf25) ?_
  refine Path.join (m := 2135) (quiet o gf26) ?_
  refine Path.join (m := 1655) (quiet o gf27) ?_
  refine Path.join (m := 1175) (quiet o gf28) ?_
  refine Path.join (m := 695) (quiet o gf29) ?_
  refine Path.join (m := 321) (quiet o gf30) ?_
  refine Path.join (m := 319) (cert o 2 f31 f618 rfl) ?_
  refine Path.join (m := 318) (quiet o gf618) ?_
  refine Path.join (m := 29) (quiet o gf510) ?_
  refine Path.join (m := 27) (quiet o gf511) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case1LQ1LF : Answer (some (true,false,16),some (true,false,5)) (some 3596) := by
  let o : Hole := (some (true,false,16),some (true,false,5))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3594) (cert o 2 f0 f619 rfl) ?_
  refine Path.join (m := 3591) (quiet o gf619) ?_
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
  refine Path.join (m := 649) (cert o 2 f31 f620 rfl) ?_
  refine Path.join (m := 646) (quiet o gf620) ?_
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

theorem case1LQ1LG : Answer (some (true,false,16),some (true,false,6)) (some 8854) := by
  let o : Hole := (some (true,false,16),some (true,false,6))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8852) (cert o 2 f0 f212 rfl) ?_
  refine Path.join (m := 8779) (quiet o gf212) ?_
  refine Path.join (m := 8776) (quiet o gf158) ?_
  refine Path.join (m := 8685) (quiet o gf159) ?_
  refine Path.join (m := 8205) (quiet o gf160) ?_
  refine Path.join (m := 7725) (quiet o gf161) ?_
  refine Path.join (m := 7388) (quiet o gf162) ?_
  refine Path.join (m := 7386) (cert o 2 f163 f215 rfl) ?_
  refine Path.join (m := 7154) (quiet o gf215) ?_
  refine Path.join (m := 7152) (quiet o gf216) ?_
  refine Path.join (m := 6895) (quiet o gf167) ?_
  refine Path.join (m := 6894) (quiet o gf168) ?_
  refine Path.join (m := 6414) (quiet o gf169) ?_
  refine Path.join (m := 5934) (quiet o gf170) ?_
  refine Path.join (m := 5454) (quiet o gf171) ?_
  refine Path.join (m := 4974) (quiet o gf172) ?_
  refine Path.join (m := 4494) (quiet o gf173) ?_
  refine Path.join (m := 4014) (quiet o gf174) ?_
  refine Path.join (m := 3534) (quiet o gf175) ?_
  refine Path.join (m := 3332) (quiet o gf176) ?_
  refine Path.join (m := 3330) (cert o 2 f177 f219 rfl) ?_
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

theorem case1LQ1LJ : Answer (some (true,false,16),some (true,false,9)) (some 7152) := by
  let o : Hole := (some (true,false,16),some (true,false,9))
  refine Path.close (b := f322) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 7149) (cert o 3 f0 f621 rfl) ?_
  refine Path.join (m := 7146) (quiet o gf621) ?_
  refine Path.join (m := 7145) (quiet o gf524) ?_
  refine Path.join (m := 7144) (quiet o gf300) ?_
  refine Path.join (m := 6983) (quiet o gf301) ?_
  refine Path.join (m := 6833) (quiet o gf302) ?_
  refine Path.join (m := 6830) (cert o 3 f303 f622 rfl) ?_
  refine Path.join (m := 6827) (quiet o gf622) ?_
  refine Path.join (m := 6826) (quiet o gf527) ?_
  refine Path.join (m := 6825) (quiet o gf304) ?_
  refine Path.join (m := 6345) (quiet o gf305) ?_
  refine Path.join (m := 5865) (quiet o gf306) ?_
  refine Path.join (m := 5385) (quiet o gf307) ?_
  refine Path.join (m := 4905) (quiet o gf308) ?_
  refine Path.join (m := 4425) (quiet o gf309) ?_
  refine Path.join (m := 3945) (quiet o gf310) ?_
  refine Path.join (m := 3465) (quiet o gf311) ?_
  refine Path.join (m := 2985) (quiet o gf312) ?_
  refine Path.join (m := 2505) (quiet o gf313) ?_
  refine Path.join (m := 2025) (quiet o gf314) ?_
  refine Path.join (m := 1545) (quiet o gf315) ?_
  refine Path.join (m := 1065) (quiet o gf316) ?_
  refine Path.join (m := 620) (quiet o gf317) ?_
  refine Path.join (m := 617) (cert o 3 f318 f623 rfl) ?_
  refine Path.join (m := 614) (quiet o gf623) ?_
  refine Path.join (m := 613) (quiet o gf530) ?_
  refine Path.join (m := 612) (quiet o gf319) ?_
  refine Path.join (m := 132) (quiet o gf320) ?_
  exact (quiet o gf321)

theorem case1LQ1LK : Answer (some (true,false,16),some (true,false,10)) (some 2810) := by
  let o : Hole := (some (true,false,16),some (true,false,10))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2808) (cert o 2 f0 f205 rfl) ?_
  refine Path.join (m := 2806) (quiet o gf205) ?_
  refine Path.join (m := 2805) (quiet o gf24) ?_
  refine Path.join (m := 2325) (quiet o gf25) ?_
  refine Path.join (m := 1845) (quiet o gf26) ?_
  refine Path.join (m := 1365) (quiet o gf27) ?_
  refine Path.join (m := 885) (quiet o gf28) ?_
  refine Path.join (m := 405) (quiet o gf29) ?_
  refine Path.join (m := 31) (quiet o gf30) ?_
  refine Path.join (m := 29) (cert o 2 f31 f511 rfl) ?_
  refine Path.join (m := 27) (quiet o gf511) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case1LQ1LL : Answer (some (true,false,16),some (true,false,11)) (some 18068) := by
  let o : Hole := (some (true,false,16),some (true,false,11))
  refine Path.close (b := f666) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 18066) (cert o 2 f0 f624 rfl) ?_
  refine Path.join (m := 18065) (quiet o gf624) ?_
  refine Path.join (m := 17720) (quiet o gf104) ?_
  refine Path.join (m := 17718) (cert o 2 f105 f625 rfl) ?_
  refine Path.join (m := 17238) (quiet o gf625) ?_
  refine Path.join (m := 17046) (quiet o gf626) ?_
  refine Path.join (m := 17044) (cert o 2 f627 f628 rfl) ?_
  refine Path.join (m := 16564) (quiet o gf628) ?_
  refine Path.join (m := 16084) (quiet o gf629) ?_
  refine Path.join (m := 15604) (quiet o gf630) ?_
  refine Path.join (m := 15124) (quiet o gf631) ?_
  refine Path.join (m := 14644) (quiet o gf632) ?_
  refine Path.join (m := 14164) (quiet o gf633) ?_
  refine Path.join (m := 13684) (quiet o gf634) ?_
  refine Path.join (m := 13204) (quiet o gf635) ?_
  refine Path.join (m := 12724) (quiet o gf636) ?_
  refine Path.join (m := 12244) (quiet o gf637) ?_
  refine Path.join (m := 11764) (quiet o gf638) ?_
  refine Path.join (m := 11746) (quiet o gf639) ?_
  refine Path.join (m := 11744) (cert o 2 f640 f641 rfl) ?_
  refine Path.join (m := 11264) (quiet o gf641) ?_
  refine Path.join (m := 10784) (quiet o gf642) ?_
  refine Path.join (m := 10304) (quiet o gf643) ?_
  refine Path.join (m := 9824) (quiet o gf644) ?_
  refine Path.join (m := 9344) (quiet o gf645) ?_
  refine Path.join (m := 8864) (quiet o gf646) ?_
  refine Path.join (m := 8384) (quiet o gf647) ?_
  refine Path.join (m := 7904) (quiet o gf648) ?_
  refine Path.join (m := 7424) (quiet o gf649) ?_
  refine Path.join (m := 6944) (quiet o gf650) ?_
  refine Path.join (m := 6464) (quiet o gf651) ?_
  refine Path.join (m := 5984) (quiet o gf652) ?_
  refine Path.join (m := 5504) (quiet o gf653) ?_
  refine Path.join (m := 5024) (quiet o gf654) ?_
  refine Path.join (m := 4544) (quiet o gf655) ?_
  refine Path.join (m := 4064) (quiet o gf656) ?_
  refine Path.join (m := 3584) (quiet o gf657) ?_
  refine Path.join (m := 3104) (quiet o gf658) ?_
  refine Path.join (m := 2624) (quiet o gf659) ?_
  refine Path.join (m := 2144) (quiet o gf660) ?_
  refine Path.join (m := 1664) (quiet o gf661) ?_
  refine Path.join (m := 1184) (quiet o gf662) ?_
  refine Path.join (m := 704) (quiet o gf663) ?_
  refine Path.join (m := 224) (quiet o gf664) ?_
  exact (quiet o gf665)

theorem case1LQ1LM : Answer (some (true,false,16),some (true,false,12)) (some 3262) := by
  let o : Hole := (some (true,false,16),some (true,false,12))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3260) (cert o 2 f0 f506 rfl) ?_
  refine Path.join (m := 3259) (quiet o gf506) ?_
  refine Path.join (m := 3185) (quiet o gf507) ?_
  refine Path.join (m := 3183) (quiet o gf21) ?_
  refine Path.join (m := 3100) (quiet o gf22) ?_
  refine Path.join (m := 3096) (quiet o gf23) ?_
  refine Path.join (m := 3095) (quiet o gf24) ?_
  refine Path.join (m := 2615) (quiet o gf25) ?_
  refine Path.join (m := 2135) (quiet o gf26) ?_
  refine Path.join (m := 1655) (quiet o gf27) ?_
  refine Path.join (m := 1175) (quiet o gf28) ?_
  refine Path.join (m := 695) (quiet o gf29) ?_
  refine Path.join (m := 321) (quiet o gf30) ?_
  refine Path.join (m := 319) (cert o 2 f31 f509 rfl) ?_
  refine Path.join (m := 318) (quiet o gf509) ?_
  refine Path.join (m := 29) (quiet o gf510) ?_
  refine Path.join (m := 27) (quiet o gf511) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case1LQ1LN : Answer (some (true,false,16),some (true,false,13)) (some 3592) := by
  let o : Hole := (some (true,false,16),some (true,false,13))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3590) (cert o 2 f0 f667 rfl) ?_
  refine Path.join (m := 3589) (quiet o gf667) ?_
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
  refine Path.join (m := 647) (cert o 2 f31 f668 rfl) ?_
  refine Path.join (m := 646) (quiet o gf668) ?_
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

theorem case1LQ1LO : Answer (some (true,false,16),some (true,false,14)) (some 8150) := by
  let o : Hole := (some (true,false,16),some (true,false,14))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8148) (cert o 2 f0 f669 rfl) ?_
  refine Path.join (m := 8146) (quiet o gf669) ?_
  refine Path.join (m := 8142) (quiet o gf670) ?_
  refine Path.join (m := 8140) (quiet o gf671) ?_
  refine Path.join (m := 8138) (quiet o gf288) ?_
  refine Path.join (m := 8041) (quiet o gf289) ?_
  refine Path.join (m := 7561) (quiet o gf160) ?_
  refine Path.join (m := 7081) (quiet o gf161) ?_
  refine Path.join (m := 6744) (quiet o gf162) ?_
  refine Path.join (m := 6742) (cert o 2 f163 f672 rfl) ?_
  refine Path.join (m := 6740) (quiet o gf672) ?_
  refine Path.join (m := 6736) (quiet o gf673) ?_
  refine Path.join (m := 6734) (quiet o gf674) ?_
  refine Path.join (m := 6732) (quiet o gf290) ?_
  refine Path.join (m := 6461) (quiet o gf291) ?_
  refine Path.join (m := 6460) (quiet o gf168) ?_
  refine Path.join (m := 5980) (quiet o gf169) ?_
  refine Path.join (m := 5500) (quiet o gf170) ?_
  refine Path.join (m := 5020) (quiet o gf171) ?_
  refine Path.join (m := 4540) (quiet o gf172) ?_
  refine Path.join (m := 4060) (quiet o gf173) ?_
  refine Path.join (m := 3580) (quiet o gf174) ?_
  refine Path.join (m := 3100) (quiet o gf175) ?_
  refine Path.join (m := 2898) (quiet o gf176) ?_
  refine Path.join (m := 2896) (cert o 2 f177 f675 rfl) ?_
  refine Path.join (m := 2894) (quiet o gf675) ?_
  refine Path.join (m := 2890) (quiet o gf676) ?_
  refine Path.join (m := 2888) (quiet o gf677) ?_
  refine Path.join (m := 2886) (quiet o gf292) ?_
  refine Path.join (m := 2406) (quiet o gf293) ?_
  refine Path.join (m := 2369) (quiet o gf294) ?_
  refine Path.join (m := 2365) (quiet o gf184) ?_
  refine Path.join (m := 1885) (quiet o gf185) ?_
  refine Path.join (m := 1405) (quiet o gf186) ?_
  refine Path.join (m := 925) (quiet o gf187) ?_
  refine Path.join (m := 445) (quiet o gf188) ?_
  exact (quiet o gf189)

theorem case1LQ1LP : Answer (some (true,false,16),some (true,false,15)) (some 568) := by
  let o : Hole := (some (true,false,16),some (true,false,15))
  refine Path.close (b := f517) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 566) (cert o 2 f0 f515 rfl) ?_
  refine Path.join (m := 86) (quiet o gf515) ?_
  exact (quiet o gf516)

theorem case1LQ1LQ : Answer (some (true,false,16),some (true,false,16)) (some 7152) := by
  let o : Hole := (some (true,false,16),some (true,false,16))
  refine Path.close (b := f322) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 7149) (cert o 3 f0 f621 rfl) ?_
  refine Path.join (m := 7146) (quiet o gf621) ?_
  refine Path.join (m := 7145) (quiet o gf524) ?_
  refine Path.join (m := 7144) (quiet o gf300) ?_
  refine Path.join (m := 6983) (quiet o gf301) ?_
  refine Path.join (m := 6833) (quiet o gf302) ?_
  refine Path.join (m := 6830) (cert o 3 f303 f622 rfl) ?_
  refine Path.join (m := 6827) (quiet o gf622) ?_
  refine Path.join (m := 6826) (quiet o gf527) ?_
  refine Path.join (m := 6825) (quiet o gf304) ?_
  refine Path.join (m := 6345) (quiet o gf305) ?_
  refine Path.join (m := 5865) (quiet o gf306) ?_
  refine Path.join (m := 5385) (quiet o gf307) ?_
  refine Path.join (m := 4905) (quiet o gf308) ?_
  refine Path.join (m := 4425) (quiet o gf309) ?_
  refine Path.join (m := 3945) (quiet o gf310) ?_
  refine Path.join (m := 3465) (quiet o gf311) ?_
  refine Path.join (m := 2985) (quiet o gf312) ?_
  refine Path.join (m := 2505) (quiet o gf313) ?_
  refine Path.join (m := 2025) (quiet o gf314) ?_
  refine Path.join (m := 1545) (quiet o gf315) ?_
  refine Path.join (m := 1065) (quiet o gf316) ?_
  refine Path.join (m := 620) (quiet o gf317) ?_
  refine Path.join (m := 617) (cert o 3 f318 f623 rfl) ?_
  refine Path.join (m := 614) (quiet o gf623) ?_
  refine Path.join (m := 613) (quiet o gf530) ?_
  refine Path.join (m := 612) (quiet o gf319) ?_
  refine Path.join (m := 132) (quiet o gf320) ?_
  exact (quiet o gf321)

theorem case1LQ1RC : Answer (some (true,false,16),some (true,true,2)) (some 5) := by
  let o : Hole := (some (true,false,16),some (true,true,2))
  refine Path.close (b := f679) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3) (cert o 2 f0 f678 rfl) ?_
  exact (quiet o gf678)

theorem case1LQ1RD : Answer (some (true,false,16),some (true,true,3)) (some 570) := by
  let o : Hole := (some (true,false,16),some (true,true,3))
  refine Path.close (b := f517) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 568) (cert o 2 f0 f513 rfl) ?_
  refine Path.join (m := 567) (quiet o gf513) ?_
  refine Path.join (m := 566) (quiet o gf514) ?_
  refine Path.join (m := 86) (quiet o gf515) ?_
  exact (quiet o gf516)

theorem case1LQ1RE : Answer (some (true,false,16),some (true,true,4)) (some 2) := by
  refine Path.close (b := f266) ?_ rfl rfl rfl
  rw [←firstView]
  exact (cert (some (true,false,16),some (true,true,4)) 2 f0 f266 rfl)

theorem case1LQ1RJ : Answer (some (true,false,16),some (true,true,9)) (some 9) := by
  let o : Hole := (some (true,false,16),some (true,true,9))
  refine Path.close (b := f683) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 7) (cert o 2 f0 f680 rfl) ?_
  refine Path.join (m := 6) (quiet o gf680) ?_
  refine Path.join (m := 4) (cert o 2 f681 f682 rfl) ?_
  exact (quiet o gf682)

theorem case1LQ1RM : Answer (some (true,false,16),some (true,true,12)) (some 4) := by
  let o : Hole := (some (true,false,16),some (true,true,12))
  refine Path.close (b := f266) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2) (cert o 2 f0 f265 rfl) ?_
  exact (quiet o gf265)

theorem case1LQ1RN : Answer (some (true,false,16),some (true,true,13)) (some 8138) := by
  let o : Hole := (some (true,false,16),some (true,true,13))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8136) (cert o 2 f0 f684 rfl) ?_
  refine Path.join (m := 8134) (quiet o gf684) ?_
  refine Path.join (m := 8132) (quiet o gf671) ?_
  refine Path.join (m := 8130) (quiet o gf288) ?_
  refine Path.join (m := 8033) (quiet o gf289) ?_
  refine Path.join (m := 7553) (quiet o gf160) ?_
  refine Path.join (m := 7073) (quiet o gf161) ?_
  refine Path.join (m := 6736) (quiet o gf162) ?_
  refine Path.join (m := 6734) (cert o 2 f163 f685 rfl) ?_
  refine Path.join (m := 6732) (quiet o gf685) ?_
  refine Path.join (m := 6730) (quiet o gf674) ?_
  refine Path.join (m := 6728) (quiet o gf290) ?_
  refine Path.join (m := 6457) (quiet o gf291) ?_
  refine Path.join (m := 6456) (quiet o gf168) ?_
  refine Path.join (m := 5976) (quiet o gf169) ?_
  refine Path.join (m := 5496) (quiet o gf170) ?_
  refine Path.join (m := 5016) (quiet o gf171) ?_
  refine Path.join (m := 4536) (quiet o gf172) ?_
  refine Path.join (m := 4056) (quiet o gf173) ?_
  refine Path.join (m := 3576) (quiet o gf174) ?_
  refine Path.join (m := 3096) (quiet o gf175) ?_
  refine Path.join (m := 2894) (quiet o gf176) ?_
  refine Path.join (m := 2892) (cert o 2 f177 f686 rfl) ?_
  refine Path.join (m := 2890) (quiet o gf686) ?_
  refine Path.join (m := 2888) (quiet o gf677) ?_
  refine Path.join (m := 2886) (quiet o gf292) ?_
  refine Path.join (m := 2406) (quiet o gf293) ?_
  refine Path.join (m := 2369) (quiet o gf294) ?_
  refine Path.join (m := 2365) (quiet o gf184) ?_
  refine Path.join (m := 1885) (quiet o gf185) ?_
  refine Path.join (m := 1405) (quiet o gf186) ?_
  refine Path.join (m := 925) (quiet o gf187) ?_
  refine Path.join (m := 445) (quiet o gf188) ?_
  exact (quiet o gf189)

theorem case1LQ1RP : Answer (some (true,false,16),some (true,true,15)) (some 570) := by
  let o : Hole := (some (true,false,16),some (true,true,15))
  refine Path.close (b := f517) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 568) (cert o 2 f0 f687 rfl) ?_
  refine Path.join (m := 567) (quiet o gf687) ?_
  refine Path.join (m := 566) (quiet o gf514) ?_
  refine Path.join (m := 86) (quiet o gf515) ?_
  exact (quiet o gf516)

theorem case1LQ1RQ : Answer (some (true,false,16),some (true,true,16)) (some 8144) := by
  let o : Hole := (some (true,false,16),some (true,true,16))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8142) (cert o 2 f0 f670 rfl) ?_
  refine Path.join (m := 8138) (quiet o gf670) ?_
  refine Path.join (m := 8136) (quiet o gf671) ?_
  refine Path.join (m := 8134) (quiet o gf288) ?_
  refine Path.join (m := 8037) (quiet o gf289) ?_
  refine Path.join (m := 7557) (quiet o gf160) ?_
  refine Path.join (m := 7077) (quiet o gf161) ?_
  refine Path.join (m := 6740) (quiet o gf162) ?_
  refine Path.join (m := 6738) (cert o 2 f163 f673 rfl) ?_
  refine Path.join (m := 6734) (quiet o gf673) ?_
  refine Path.join (m := 6732) (quiet o gf674) ?_
  refine Path.join (m := 6730) (quiet o gf290) ?_
  refine Path.join (m := 6459) (quiet o gf291) ?_
  refine Path.join (m := 6458) (quiet o gf168) ?_
  refine Path.join (m := 5978) (quiet o gf169) ?_
  refine Path.join (m := 5498) (quiet o gf170) ?_
  refine Path.join (m := 5018) (quiet o gf171) ?_
  refine Path.join (m := 4538) (quiet o gf172) ?_
  refine Path.join (m := 4058) (quiet o gf173) ?_
  refine Path.join (m := 3578) (quiet o gf174) ?_
  refine Path.join (m := 3098) (quiet o gf175) ?_
  refine Path.join (m := 2896) (quiet o gf176) ?_
  refine Path.join (m := 2894) (cert o 2 f177 f676 rfl) ?_
  refine Path.join (m := 2890) (quiet o gf676) ?_
  refine Path.join (m := 2888) (quiet o gf677) ?_
  refine Path.join (m := 2886) (quiet o gf292) ?_
  refine Path.join (m := 2406) (quiet o gf293) ?_
  refine Path.join (m := 2369) (quiet o gf294) ?_
  refine Path.join (m := 2365) (quiet o gf184) ?_
  refine Path.join (m := 1885) (quiet o gf185) ?_
  refine Path.join (m := 1405) (quiet o gf186) ?_
  refine Path.join (m := 925) (quiet o gf187) ?_
  refine Path.join (m := 445) (quiet o gf188) ?_
  exact (quiet o gf189)

theorem case1RBX (q : Slot) : Answer (some (true,true,1),q) (some 2) := by
  let o : Hole := (some (true,true,1),q)
  refine Path.close (b := f531) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 1) (cert o 1 f0 f540 rfl) ?_
  exact (quiet o gf540)

theorem case1RCX (q : Slot) : Answer (some (true,true,2),q) (some 8872) := by
  let o : Hole := (some (true,true,2),q)
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8871) (cert o 1 f0 f545 rfl) ?_
  refine Path.join (m := 8870) (quiet o gf545) ?_
  refine Path.join (m := 8869) (quiet o gf546) ?_
  refine Path.join (m := 8868) (quiet o gf478) ?_
  refine Path.join (m := 8867) (quiet o gf348) ?_
  refine Path.join (m := 8866) (quiet o gf323) ?_
  refine Path.join (m := 8865) (quiet o gf210) ?_
  refine Path.join (m := 8864) (quiet o gf211) ?_
  refine Path.join (m := 8791) (quiet o gf212) ?_
  refine Path.join (m := 8788) (quiet o gf158) ?_
  refine Path.join (m := 8697) (quiet o gf159) ?_
  refine Path.join (m := 8217) (quiet o gf160) ?_
  refine Path.join (m := 7737) (quiet o gf161) ?_
  refine Path.join (m := 7400) (quiet o gf162) ?_
  refine Path.join (m := 7399) (cert o 1 f163 f548 rfl) ?_
  refine Path.join (m := 7398) (quiet o gf548) ?_
  refine Path.join (m := 7397) (quiet o gf549) ?_
  refine Path.join (m := 7396) (quiet o gf480) ?_
  refine Path.join (m := 7395) (quiet o gf350) ?_
  refine Path.join (m := 7394) (quiet o gf324) ?_
  refine Path.join (m := 7393) (quiet o gf213) ?_
  refine Path.join (m := 7392) (quiet o gf214) ?_
  refine Path.join (m := 7160) (quiet o gf215) ?_
  refine Path.join (m := 7158) (quiet o gf216) ?_
  refine Path.join (m := 6901) (quiet o gf167) ?_
  refine Path.join (m := 6900) (quiet o gf168) ?_
  refine Path.join (m := 6420) (quiet o gf169) ?_
  refine Path.join (m := 5940) (quiet o gf170) ?_
  refine Path.join (m := 5460) (quiet o gf171) ?_
  refine Path.join (m := 4980) (quiet o gf172) ?_
  refine Path.join (m := 4500) (quiet o gf173) ?_
  refine Path.join (m := 4020) (quiet o gf174) ?_
  refine Path.join (m := 3540) (quiet o gf175) ?_
  refine Path.join (m := 3338) (quiet o gf176) ?_
  refine Path.join (m := 3337) (cert o 1 f177 f551 rfl) ?_
  refine Path.join (m := 3336) (quiet o gf551) ?_
  refine Path.join (m := 3335) (quiet o gf552) ?_
  refine Path.join (m := 3334) (quiet o gf482) ?_
  refine Path.join (m := 3333) (quiet o gf352) ?_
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

theorem case1RGX (q : Slot) : Answer (some (true,true,6),q) (some 2986) := by
  let o : Hole := (some (true,true,6),q)
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2985) (cert o 1 f0 f361 rfl) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1RPH : Answer (some (true,true,15),none) (some 7) := by
  let o : Hole := (some (true,true,15),none)
  refine Path.close (b := f521) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 6) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 4) (quiet o gf688) ?_
  refine Path.join (m := 2) (quiet o gf577) ?_
  exact (quiet o gf520)

theorem case1RP0LB : Answer (some (true,true,15),some (false,false,1)) (some 3600) := by
  let o : Hole := (some (true,true,15),some (false,false,1))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3599) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 3597) (quiet o gf688) ?_
  refine Path.join (m := 3595) (quiet o gf577) ?_
  refine Path.join (m := 3593) (quiet o gf520) ?_
  refine Path.join (m := 3592) (cert o 1 f521 f284 rfl) ?_
  refine Path.join (m := 3591) (quiet o gf284) ?_
  refine Path.join (m := 3590) (quiet o gf223) ?_
  refine Path.join (m := 3589) (quiet o gf200) ?_
  refine Path.join (m := 3588) (quiet o gf18) ?_
  refine Path.join (m := 3518) (quiet o gf19) ?_
  refine Path.join (m := 3517) (quiet o gf20) ?_
  refine Path.join (m := 3515) (quiet o gf21) ?_
  refine Path.join (m := 3432) (quiet o gf22) ?_
  refine Path.join (m := 3428) (quiet o gf23) ?_
  refine Path.join (m := 3427) (quiet o gf24) ?_
  refine Path.join (m := 2947) (quiet o gf25) ?_
  refine Path.join (m := 2467) (quiet o gf26) ?_
  refine Path.join (m := 1987) (quiet o gf27) ?_
  refine Path.join (m := 1507) (quiet o gf28) ?_
  refine Path.join (m := 1027) (quiet o gf29) ?_
  refine Path.join (m := 653) (quiet o gf30) ?_
  refine Path.join (m := 652) (cert o 1 f31 f689 rfl) ?_
  refine Path.join (m := 650) (quiet o gf689) ?_
  refine Path.join (m := 648) (quiet o gf578) ?_
  refine Path.join (m := 646) (quiet o gf522) ?_
  refine Path.join (m := 645) (cert o 1 f523 f287 rfl) ?_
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

theorem case1RP0LC : Answer (some (true,true,15),some (false,false,2)) (some 7158) := by
  let o : Hole := (some (true,true,15),some (false,false,2))
  refine Path.close (b := f322) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 7157) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 7155) (quiet o gf688) ?_
  refine Path.join (m := 7153) (quiet o gf577) ?_
  refine Path.join (m := 7151) (quiet o gf520) ?_
  refine Path.join (m := 7150) (cert o 1 f521 f524 rfl) ?_
  refine Path.join (m := 7149) (quiet o gf524) ?_
  refine Path.join (m := 7148) (quiet o gf300) ?_
  refine Path.join (m := 6987) (quiet o gf301) ?_
  refine Path.join (m := 6837) (quiet o gf302) ?_
  refine Path.join (m := 6836) (cert o 1 f303 f690 rfl) ?_
  refine Path.join (m := 6834) (quiet o gf690) ?_
  refine Path.join (m := 6832) (quiet o gf579) ?_
  refine Path.join (m := 6830) (quiet o gf525) ?_
  refine Path.join (m := 6829) (cert o 1 f526 f527 rfl) ?_
  refine Path.join (m := 6828) (quiet o gf527) ?_
  refine Path.join (m := 6827) (quiet o gf304) ?_
  refine Path.join (m := 6347) (quiet o gf305) ?_
  refine Path.join (m := 5867) (quiet o gf306) ?_
  refine Path.join (m := 5387) (quiet o gf307) ?_
  refine Path.join (m := 4907) (quiet o gf308) ?_
  refine Path.join (m := 4427) (quiet o gf309) ?_
  refine Path.join (m := 3947) (quiet o gf310) ?_
  refine Path.join (m := 3467) (quiet o gf311) ?_
  refine Path.join (m := 2987) (quiet o gf312) ?_
  refine Path.join (m := 2507) (quiet o gf313) ?_
  refine Path.join (m := 2027) (quiet o gf314) ?_
  refine Path.join (m := 1547) (quiet o gf315) ?_
  refine Path.join (m := 1067) (quiet o gf316) ?_
  refine Path.join (m := 622) (quiet o gf317) ?_
  refine Path.join (m := 621) (cert o 1 f318 f691 rfl) ?_
  refine Path.join (m := 619) (quiet o gf691) ?_
  refine Path.join (m := 617) (quiet o gf580) ?_
  refine Path.join (m := 615) (quiet o gf528) ?_
  refine Path.join (m := 614) (cert o 1 f529 f530 rfl) ?_
  refine Path.join (m := 613) (quiet o gf530) ?_
  refine Path.join (m := 612) (quiet o gf319) ?_
  refine Path.join (m := 132) (quiet o gf320) ?_
  exact (quiet o gf321)

theorem case1RP0LE : Answer (some (true,true,15),some (false,false,4)) (some 8) := by
  let o : Hole := (some (true,true,15),some (false,false,4))
  refine Path.close (b := f531) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 7) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 5) (quiet o gf688) ?_
  refine Path.join (m := 3) (quiet o gf577) ?_
  refine Path.join (m := 1) (quiet o gf520) ?_
  exact (cert o 1 f521 f531 rfl)

theorem case1RP0LF : Answer (some (true,true,15),some (false,false,5)) (some 8620) := by
  let o : Hole := (some (true,true,15),some (false,false,5))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8619) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 8617) (quiet o gf688) ?_
  refine Path.join (m := 8615) (quiet o gf577) ?_
  refine Path.join (m := 8613) (quiet o gf520) ?_
  refine Path.join (m := 8612) (cert o 1 f521 f532 rfl) ?_
  refine Path.join (m := 8611) (quiet o gf532) ?_
  refine Path.join (m := 8610) (quiet o gf326) ?_
  refine Path.join (m := 8609) (quiet o gf327) ?_
  refine Path.join (m := 8533) (quiet o gf328) ?_
  refine Path.join (m := 8532) (quiet o gf229) ?_
  refine Path.join (m := 8441) (quiet o gf159) ?_
  refine Path.join (m := 7961) (quiet o gf160) ?_
  refine Path.join (m := 7481) (quiet o gf161) ?_
  refine Path.join (m := 7144) (quiet o gf162) ?_
  refine Path.join (m := 7143) (cert o 1 f163 f692 rfl) ?_
  refine Path.join (m := 7141) (quiet o gf692) ?_
  refine Path.join (m := 7139) (quiet o gf581) ?_
  refine Path.join (m := 7137) (quiet o gf533) ?_
  refine Path.join (m := 7136) (cert o 1 f534 f535 rfl) ?_
  refine Path.join (m := 7135) (quiet o gf535) ?_
  refine Path.join (m := 7134) (quiet o gf329) ?_
  refine Path.join (m := 7133) (quiet o gf330) ?_
  refine Path.join (m := 6904) (quiet o gf331) ?_
  refine Path.join (m := 6424) (quiet o gf169) ?_
  refine Path.join (m := 5944) (quiet o gf170) ?_
  refine Path.join (m := 5464) (quiet o gf171) ?_
  refine Path.join (m := 4984) (quiet o gf172) ?_
  refine Path.join (m := 4504) (quiet o gf173) ?_
  refine Path.join (m := 4024) (quiet o gf174) ?_
  refine Path.join (m := 3544) (quiet o gf175) ?_
  refine Path.join (m := 3342) (quiet o gf176) ?_
  refine Path.join (m := 3341) (cert o 1 f177 f693 rfl) ?_
  refine Path.join (m := 3339) (quiet o gf693) ?_
  refine Path.join (m := 3337) (quiet o gf582) ?_
  refine Path.join (m := 3335) (quiet o gf536) ?_
  refine Path.join (m := 3334) (cert o 1 f537 f538 rfl) ?_
  refine Path.join (m := 3333) (quiet o gf538) ?_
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

theorem case1RP0LM : Answer (some (true,true,15),some (false,false,12)) (some 10) := by
  let o : Hole := (some (true,true,15),some (false,false,12))
  refine Path.close (b := f531) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 9) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 7) (quiet o gf688) ?_
  refine Path.join (m := 5) (quiet o gf577) ?_
  refine Path.join (m := 3) (quiet o gf520) ?_
  refine Path.join (m := 2) (cert o 1 f521 f539 rfl) ?_
  refine Path.join (m := 1) (quiet o gf539) ?_
  exact (quiet o gf540)

theorem case1RP0LN : Answer (some (true,true,15),some (false,false,13)) (some 8890) := by
  let o : Hole := (some (true,true,15),some (false,false,13))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8889) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 8887) (quiet o gf688) ?_
  refine Path.join (m := 8885) (quiet o gf577) ?_
  refine Path.join (m := 8883) (quiet o gf520) ?_
  refine Path.join (m := 8882) (cert o 1 f521 f541 rfl) ?_
  refine Path.join (m := 8881) (quiet o gf541) ?_
  refine Path.join (m := 8880) (quiet o gf347) ?_
  refine Path.join (m := 8879) (quiet o gf348) ?_
  refine Path.join (m := 8878) (quiet o gf323) ?_
  refine Path.join (m := 8877) (quiet o gf210) ?_
  refine Path.join (m := 8876) (quiet o gf211) ?_
  refine Path.join (m := 8803) (quiet o gf212) ?_
  refine Path.join (m := 8800) (quiet o gf158) ?_
  refine Path.join (m := 8709) (quiet o gf159) ?_
  refine Path.join (m := 8229) (quiet o gf160) ?_
  refine Path.join (m := 7749) (quiet o gf161) ?_
  refine Path.join (m := 7412) (quiet o gf162) ?_
  refine Path.join (m := 7411) (cert o 1 f163 f692 rfl) ?_
  refine Path.join (m := 7409) (quiet o gf692) ?_
  refine Path.join (m := 7407) (quiet o gf581) ?_
  refine Path.join (m := 7405) (quiet o gf533) ?_
  refine Path.join (m := 7404) (cert o 1 f534 f542 rfl) ?_
  refine Path.join (m := 7403) (quiet o gf542) ?_
  refine Path.join (m := 7402) (quiet o gf349) ?_
  refine Path.join (m := 7401) (quiet o gf350) ?_
  refine Path.join (m := 7400) (quiet o gf324) ?_
  refine Path.join (m := 7399) (quiet o gf213) ?_
  refine Path.join (m := 7398) (quiet o gf214) ?_
  refine Path.join (m := 7166) (quiet o gf215) ?_
  refine Path.join (m := 7164) (quiet o gf216) ?_
  refine Path.join (m := 6907) (quiet o gf167) ?_
  refine Path.join (m := 6906) (quiet o gf168) ?_
  refine Path.join (m := 6426) (quiet o gf169) ?_
  refine Path.join (m := 5946) (quiet o gf170) ?_
  refine Path.join (m := 5466) (quiet o gf171) ?_
  refine Path.join (m := 4986) (quiet o gf172) ?_
  refine Path.join (m := 4506) (quiet o gf173) ?_
  refine Path.join (m := 4026) (quiet o gf174) ?_
  refine Path.join (m := 3546) (quiet o gf175) ?_
  refine Path.join (m := 3344) (quiet o gf176) ?_
  refine Path.join (m := 3343) (cert o 1 f177 f693 rfl) ?_
  refine Path.join (m := 3341) (quiet o gf693) ?_
  refine Path.join (m := 3339) (quiet o gf582) ?_
  refine Path.join (m := 3337) (quiet o gf536) ?_
  refine Path.join (m := 3336) (cert o 1 f537 f543 rfl) ?_
  refine Path.join (m := 3335) (quiet o gf543) ?_
  refine Path.join (m := 3334) (quiet o gf351) ?_
  refine Path.join (m := 3333) (quiet o gf352) ?_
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

theorem case1RP0LQ : Answer (some (true,true,15),some (false,false,16)) (some 8896) := by
  let o : Hole := (some (true,true,15),some (false,false,16))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8895) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 8893) (quiet o gf688) ?_
  refine Path.join (m := 8891) (quiet o gf577) ?_
  refine Path.join (m := 8889) (quiet o gf520) ?_
  refine Path.join (m := 8888) (cert o 1 f521 f544 rfl) ?_
  refine Path.join (m := 8887) (quiet o gf544) ?_
  refine Path.join (m := 8886) (quiet o gf545) ?_
  refine Path.join (m := 8885) (quiet o gf546) ?_
  refine Path.join (m := 8884) (quiet o gf478) ?_
  refine Path.join (m := 8883) (quiet o gf348) ?_
  refine Path.join (m := 8882) (quiet o gf323) ?_
  refine Path.join (m := 8881) (quiet o gf210) ?_
  refine Path.join (m := 8880) (quiet o gf211) ?_
  refine Path.join (m := 8807) (quiet o gf212) ?_
  refine Path.join (m := 8804) (quiet o gf158) ?_
  refine Path.join (m := 8713) (quiet o gf159) ?_
  refine Path.join (m := 8233) (quiet o gf160) ?_
  refine Path.join (m := 7753) (quiet o gf161) ?_
  refine Path.join (m := 7416) (quiet o gf162) ?_
  refine Path.join (m := 7415) (cert o 1 f163 f692 rfl) ?_
  refine Path.join (m := 7413) (quiet o gf692) ?_
  refine Path.join (m := 7411) (quiet o gf581) ?_
  refine Path.join (m := 7409) (quiet o gf533) ?_
  refine Path.join (m := 7408) (cert o 1 f534 f547 rfl) ?_
  refine Path.join (m := 7407) (quiet o gf547) ?_
  refine Path.join (m := 7406) (quiet o gf548) ?_
  refine Path.join (m := 7405) (quiet o gf549) ?_
  refine Path.join (m := 7404) (quiet o gf480) ?_
  refine Path.join (m := 7403) (quiet o gf350) ?_
  refine Path.join (m := 7402) (quiet o gf324) ?_
  refine Path.join (m := 7401) (quiet o gf213) ?_
  refine Path.join (m := 7400) (quiet o gf214) ?_
  refine Path.join (m := 7168) (quiet o gf215) ?_
  refine Path.join (m := 7166) (quiet o gf216) ?_
  refine Path.join (m := 6909) (quiet o gf167) ?_
  refine Path.join (m := 6908) (quiet o gf168) ?_
  refine Path.join (m := 6428) (quiet o gf169) ?_
  refine Path.join (m := 5948) (quiet o gf170) ?_
  refine Path.join (m := 5468) (quiet o gf171) ?_
  refine Path.join (m := 4988) (quiet o gf172) ?_
  refine Path.join (m := 4508) (quiet o gf173) ?_
  refine Path.join (m := 4028) (quiet o gf174) ?_
  refine Path.join (m := 3548) (quiet o gf175) ?_
  refine Path.join (m := 3346) (quiet o gf176) ?_
  refine Path.join (m := 3345) (cert o 1 f177 f693 rfl) ?_
  refine Path.join (m := 3343) (quiet o gf693) ?_
  refine Path.join (m := 3341) (quiet o gf582) ?_
  refine Path.join (m := 3339) (quiet o gf536) ?_
  refine Path.join (m := 3338) (cert o 1 f537 f550 rfl) ?_
  refine Path.join (m := 3337) (quiet o gf550) ?_
  refine Path.join (m := 3336) (quiet o gf551) ?_
  refine Path.join (m := 3335) (quiet o gf552) ?_
  refine Path.join (m := 3334) (quiet o gf482) ?_
  refine Path.join (m := 3333) (quiet o gf352) ?_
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

theorem case1RP0RC : Answer (some (true,true,15),some (false,true,2)) (some 10) := by
  let o : Hole := (some (true,true,15),some (false,true,2))
  refine Path.close (b := f554) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 9) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 7) (quiet o gf688) ?_
  refine Path.join (m := 5) (quiet o gf577) ?_
  refine Path.join (m := 3) (quiet o gf520) ?_
  refine Path.join (m := 2) (cert o 1 f521 f553 rfl) ?_
  exact (quiet o gf553)

theorem case1RP0RE : Answer (some (true,true,15),some (false,true,4)) (some 2994) := by
  let o : Hole := (some (true,true,15),some (false,true,4))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2993) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 2991) (quiet o gf688) ?_
  refine Path.join (m := 2989) (quiet o gf577) ?_
  refine Path.join (m := 2987) (quiet o gf520) ?_
  refine Path.join (m := 2986) (cert o 1 f521 f360 rfl) ?_
  refine Path.join (m := 2985) (quiet o gf360) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1RP0RF : Answer (some (true,true,15),some (false,true,5)) (some 38798) := by
  let o : Hole := (some (true,true,15),some (false,true,5))
  refine Path.close (b := f476) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 38797) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 38795) (quiet o gf688) ?_
  refine Path.join (m := 38793) (quiet o gf577) ?_
  refine Path.join (m := 38791) (quiet o gf520) ?_
  refine Path.join (m := 38790) (cert o 1 f521 f383 rfl) ?_
  refine Path.join (m := 38663) (quiet o gf383) ?_
  refine Path.join (m := 38513) (quiet o gf302) ?_
  refine Path.join (m := 38512) (cert o 1 f303 f690 rfl) ?_
  refine Path.join (m := 38510) (quiet o gf690) ?_
  refine Path.join (m := 38508) (quiet o gf579) ?_
  refine Path.join (m := 38506) (quiet o gf525) ?_
  refine Path.join (m := 38505) (cert o 1 f526 f385 rfl) ?_
  refine Path.join (m := 38025) (quiet o gf385) ?_
  refine Path.join (m := 37545) (quiet o gf386) ?_
  refine Path.join (m := 37065) (quiet o gf387) ?_
  refine Path.join (m := 36585) (quiet o gf388) ?_
  refine Path.join (m := 36105) (quiet o gf389) ?_
  refine Path.join (m := 35625) (quiet o gf390) ?_
  refine Path.join (m := 35145) (quiet o gf391) ?_
  refine Path.join (m := 34665) (quiet o gf392) ?_
  refine Path.join (m := 34530) (quiet o gf393) ?_
  refine Path.join (m := 34529) (cert o 1 f394 f694 rfl) ?_
  refine Path.join (m := 34527) (quiet o gf694) ?_
  refine Path.join (m := 34525) (quiet o gf583) ?_
  refine Path.join (m := 34523) (quiet o gf555) ?_
  refine Path.join (m := 34522) (cert o 1 f556 f396 rfl) ?_
  refine Path.join (m := 34042) (quiet o gf396) ?_
  refine Path.join (m := 33562) (quiet o gf397) ?_
  refine Path.join (m := 33333) (quiet o gf398) ?_
  refine Path.join (m := 33332) (cert o 1 f399 f695 rfl) ?_
  refine Path.join (m := 33330) (quiet o gf695) ?_
  refine Path.join (m := 33328) (quiet o gf584) ?_
  refine Path.join (m := 33326) (quiet o gf557) ?_
  refine Path.join (m := 33325) (cert o 1 f558 f401 rfl) ?_
  refine Path.join (m := 32845) (quiet o gf401) ?_
  refine Path.join (m := 32365) (quiet o gf402) ?_
  refine Path.join (m := 31885) (quiet o gf403) ?_
  refine Path.join (m := 31405) (quiet o gf404) ?_
  refine Path.join (m := 30925) (quiet o gf405) ?_
  refine Path.join (m := 30445) (quiet o gf406) ?_
  refine Path.join (m := 29965) (quiet o gf407) ?_
  refine Path.join (m := 29485) (quiet o gf408) ?_
  refine Path.join (m := 29005) (quiet o gf409) ?_
  refine Path.join (m := 28525) (quiet o gf410) ?_
  refine Path.join (m := 28045) (quiet o gf411) ?_
  refine Path.join (m := 27565) (quiet o gf412) ?_
  refine Path.join (m := 27085) (quiet o gf413) ?_
  refine Path.join (m := 26605) (quiet o gf414) ?_
  refine Path.join (m := 26125) (quiet o gf415) ?_
  refine Path.join (m := 25645) (quiet o gf416) ?_
  refine Path.join (m := 25165) (quiet o gf417) ?_
  refine Path.join (m := 24685) (quiet o gf418) ?_
  refine Path.join (m := 24205) (quiet o gf419) ?_
  refine Path.join (m := 23725) (quiet o gf420) ?_
  refine Path.join (m := 23245) (quiet o gf421) ?_
  refine Path.join (m := 22765) (quiet o gf422) ?_
  refine Path.join (m := 22285) (quiet o gf423) ?_
  refine Path.join (m := 21805) (quiet o gf424) ?_
  refine Path.join (m := 21325) (quiet o gf425) ?_
  refine Path.join (m := 20845) (quiet o gf426) ?_
  refine Path.join (m := 20365) (quiet o gf427) ?_
  refine Path.join (m := 19885) (quiet o gf428) ?_
  refine Path.join (m := 19405) (quiet o gf429) ?_
  refine Path.join (m := 18925) (quiet o gf430) ?_
  refine Path.join (m := 18445) (quiet o gf431) ?_
  refine Path.join (m := 17965) (quiet o gf432) ?_
  refine Path.join (m := 17485) (quiet o gf433) ?_
  refine Path.join (m := 17005) (quiet o gf434) ?_
  refine Path.join (m := 16810) (quiet o gf435) ?_
  refine Path.join (m := 16809) (cert o 1 f436 f696 rfl) ?_
  refine Path.join (m := 16807) (quiet o gf696) ?_
  refine Path.join (m := 16805) (quiet o gf585) ?_
  refine Path.join (m := 16803) (quiet o gf559) ?_
  refine Path.join (m := 16802) (cert o 1 f560 f438 rfl) ?_
  refine Path.join (m := 16322) (quiet o gf438) ?_
  refine Path.join (m := 15842) (quiet o gf439) ?_
  refine Path.join (m := 15362) (quiet o gf440) ?_
  refine Path.join (m := 14882) (quiet o gf441) ?_
  refine Path.join (m := 14402) (quiet o gf442) ?_
  refine Path.join (m := 14125) (quiet o gf443) ?_
  refine Path.join (m := 14124) (cert o 1 f444 f697 rfl) ?_
  refine Path.join (m := 14122) (quiet o gf697) ?_
  refine Path.join (m := 14120) (quiet o gf586) ?_
  refine Path.join (m := 14118) (quiet o gf561) ?_
  refine Path.join (m := 14117) (cert o 1 f562 f446 rfl) ?_
  refine Path.join (m := 13637) (quiet o gf446) ?_
  refine Path.join (m := 13157) (quiet o gf447) ?_
  refine Path.join (m := 12677) (quiet o gf448) ?_
  refine Path.join (m := 12197) (quiet o gf449) ?_
  refine Path.join (m := 11717) (quiet o gf450) ?_
  refine Path.join (m := 11237) (quiet o gf451) ?_
  refine Path.join (m := 10757) (quiet o gf452) ?_
  refine Path.join (m := 10277) (quiet o gf453) ?_
  refine Path.join (m := 9797) (quiet o gf454) ?_
  refine Path.join (m := 9317) (quiet o gf455) ?_
  refine Path.join (m := 8837) (quiet o gf456) ?_
  refine Path.join (m := 8357) (quiet o gf457) ?_
  refine Path.join (m := 7877) (quiet o gf458) ?_
  refine Path.join (m := 7397) (quiet o gf459) ?_
  refine Path.join (m := 6917) (quiet o gf460) ?_
  refine Path.join (m := 6437) (quiet o gf461) ?_
  refine Path.join (m := 5957) (quiet o gf462) ?_
  refine Path.join (m := 5477) (quiet o gf463) ?_
  refine Path.join (m := 4997) (quiet o gf464) ?_
  refine Path.join (m := 4517) (quiet o gf465) ?_
  refine Path.join (m := 4037) (quiet o gf466) ?_
  refine Path.join (m := 3557) (quiet o gf467) ?_
  refine Path.join (m := 3077) (quiet o gf468) ?_
  refine Path.join (m := 2597) (quiet o gf469) ?_
  refine Path.join (m := 2117) (quiet o gf470) ?_
  refine Path.join (m := 1637) (quiet o gf471) ?_
  refine Path.join (m := 1157) (quiet o gf472) ?_
  refine Path.join (m := 677) (quiet o gf473) ?_
  refine Path.join (m := 197) (quiet o gf474) ?_
  exact (quiet o gf475)
end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.case1RP0RF
