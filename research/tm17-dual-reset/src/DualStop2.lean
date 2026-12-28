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

theorem case1LO0RF : Answer (some (true,false,14),some (false,true,5)) (some 38774) := by
  let o : Hole := (some (true,false,14),some (false,true,5))
  refine Path.close (b := f476) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 38773) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 38771) (quiet o gf520) ?_
  refine Path.join (m := 38770) (cert o 1 f521 f383 rfl) ?_
  refine Path.join (m := 38643) (quiet o gf383) ?_
  refine Path.join (m := 38493) (quiet o gf302) ?_
  refine Path.join (m := 38492) (cert o 1 f303 f525 rfl) ?_
  refine Path.join (m := 38490) (quiet o gf525) ?_
  refine Path.join (m := 38489) (cert o 1 f526 f385 rfl) ?_
  refine Path.join (m := 38009) (quiet o gf385) ?_
  refine Path.join (m := 37529) (quiet o gf386) ?_
  refine Path.join (m := 37049) (quiet o gf387) ?_
  refine Path.join (m := 36569) (quiet o gf388) ?_
  refine Path.join (m := 36089) (quiet o gf389) ?_
  refine Path.join (m := 35609) (quiet o gf390) ?_
  refine Path.join (m := 35129) (quiet o gf391) ?_
  refine Path.join (m := 34649) (quiet o gf392) ?_
  refine Path.join (m := 34514) (quiet o gf393) ?_
  refine Path.join (m := 34513) (cert o 1 f394 f555 rfl) ?_
  refine Path.join (m := 34511) (quiet o gf555) ?_
  refine Path.join (m := 34510) (cert o 1 f556 f396 rfl) ?_
  refine Path.join (m := 34030) (quiet o gf396) ?_
  refine Path.join (m := 33550) (quiet o gf397) ?_
  refine Path.join (m := 33321) (quiet o gf398) ?_
  refine Path.join (m := 33320) (cert o 1 f399 f557 rfl) ?_
  refine Path.join (m := 33318) (quiet o gf557) ?_
  refine Path.join (m := 33317) (cert o 1 f558 f401 rfl) ?_
  refine Path.join (m := 32837) (quiet o gf401) ?_
  refine Path.join (m := 32357) (quiet o gf402) ?_
  refine Path.join (m := 31877) (quiet o gf403) ?_
  refine Path.join (m := 31397) (quiet o gf404) ?_
  refine Path.join (m := 30917) (quiet o gf405) ?_
  refine Path.join (m := 30437) (quiet o gf406) ?_
  refine Path.join (m := 29957) (quiet o gf407) ?_
  refine Path.join (m := 29477) (quiet o gf408) ?_
  refine Path.join (m := 28997) (quiet o gf409) ?_
  refine Path.join (m := 28517) (quiet o gf410) ?_
  refine Path.join (m := 28037) (quiet o gf411) ?_
  refine Path.join (m := 27557) (quiet o gf412) ?_
  refine Path.join (m := 27077) (quiet o gf413) ?_
  refine Path.join (m := 26597) (quiet o gf414) ?_
  refine Path.join (m := 26117) (quiet o gf415) ?_
  refine Path.join (m := 25637) (quiet o gf416) ?_
  refine Path.join (m := 25157) (quiet o gf417) ?_
  refine Path.join (m := 24677) (quiet o gf418) ?_
  refine Path.join (m := 24197) (quiet o gf419) ?_
  refine Path.join (m := 23717) (quiet o gf420) ?_
  refine Path.join (m := 23237) (quiet o gf421) ?_
  refine Path.join (m := 22757) (quiet o gf422) ?_
  refine Path.join (m := 22277) (quiet o gf423) ?_
  refine Path.join (m := 21797) (quiet o gf424) ?_
  refine Path.join (m := 21317) (quiet o gf425) ?_
  refine Path.join (m := 20837) (quiet o gf426) ?_
  refine Path.join (m := 20357) (quiet o gf427) ?_
  refine Path.join (m := 19877) (quiet o gf428) ?_
  refine Path.join (m := 19397) (quiet o gf429) ?_
  refine Path.join (m := 18917) (quiet o gf430) ?_
  refine Path.join (m := 18437) (quiet o gf431) ?_
  refine Path.join (m := 17957) (quiet o gf432) ?_
  refine Path.join (m := 17477) (quiet o gf433) ?_
  refine Path.join (m := 16997) (quiet o gf434) ?_
  refine Path.join (m := 16802) (quiet o gf435) ?_
  refine Path.join (m := 16801) (cert o 1 f436 f559 rfl) ?_
  refine Path.join (m := 16799) (quiet o gf559) ?_
  refine Path.join (m := 16798) (cert o 1 f560 f438 rfl) ?_
  refine Path.join (m := 16318) (quiet o gf438) ?_
  refine Path.join (m := 15838) (quiet o gf439) ?_
  refine Path.join (m := 15358) (quiet o gf440) ?_
  refine Path.join (m := 14878) (quiet o gf441) ?_
  refine Path.join (m := 14398) (quiet o gf442) ?_
  refine Path.join (m := 14121) (quiet o gf443) ?_
  refine Path.join (m := 14120) (cert o 1 f444 f561 rfl) ?_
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

theorem precase1LO0RG : Path (some (true,false,14),some (false,true,6)) 2020 (signal 7 5) (view f117) := by
  let o : Hole := (some (true,false,14),some (false,true,6))
  rw [←firstView]
  refine Path.join (m := 2019) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 2017) (quiet o gf520) ?_
  refine Path.join (m := 2016) (cert o 1 f521 f110 rfl) ?_
  refine Path.join (m := 1903) (quiet o gf110) ?_
  refine Path.join (m := 1423) (quiet o gf111) ?_
  refine Path.join (m := 943) (quiet o gf112) ?_
  refine Path.join (m := 673) (quiet o gf113) ?_
  refine Path.join (m := 670) (quiet o gf114) ?_
  refine Path.join (m := 190) (quiet o gf115) ?_
  exact (quiet o gf116)

theorem case1LO0RM : Answer (some (true,false,14),some (false,true,12)) (some 2990) := by
  let o : Hole := (some (true,false,14),some (false,true,12))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2989) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 2987) (quiet o gf520) ?_
  refine Path.join (m := 2986) (cert o 1 f521 f563 rfl) ?_
  refine Path.join (m := 2985) (quiet o gf563) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LO0RN : Answer (some (true,false,14),some (false,true,13)) (some 2992) := by
  let o : Hole := (some (true,false,14),some (false,true,13))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2991) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 2989) (quiet o gf520) ?_
  refine Path.join (m := 2988) (cert o 1 f521 f564 rfl) ?_
  refine Path.join (m := 2987) (quiet o gf564) ?_
  refine Path.join (m := 2986) (quiet o gf359) ?_
  refine Path.join (m := 2985) (quiet o gf360) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LO1LB : Answer (some (true,false,14),some (true,false,1)) (some 8878) := by
  let o : Hole := (some (true,false,14),some (true,false,1))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8877) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 8875) (quiet o gf520) ?_
  refine Path.join (m := 8874) (cert o 1 f521 f546 rfl) ?_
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
  refine Path.join (m := 7403) (cert o 1 f163 f533 rfl) ?_
  refine Path.join (m := 7401) (quiet o gf533) ?_
  refine Path.join (m := 7400) (cert o 1 f534 f549 rfl) ?_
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
  refine Path.join (m := 3339) (cert o 1 f177 f536 rfl) ?_
  refine Path.join (m := 3337) (quiet o gf536) ?_
  refine Path.join (m := 3336) (cert o 1 f537 f552 rfl) ?_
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

theorem precase1LO1LC : Path (some (true,false,14),some (true,false,2)) 3294 (signal 7 5) (view f277) := by
  let o : Hole := (some (true,false,14),some (true,false,2))
  rw [←firstView]
  refine Path.join (m := 3293) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 3291) (quiet o gf520) ?_
  refine Path.join (m := 3290) (cert o 1 f521 f493 rfl) ?_
  refine Path.join (m := 3288) (quiet o gf493) ?_
  refine Path.join (m := 2808) (quiet o gf354) ?_
  refine Path.join (m := 2588) (quiet o gf355) ?_
  refine Path.join (m := 2108) (quiet o gf271) ?_
  refine Path.join (m := 1628) (quiet o gf272) ?_
  refine Path.join (m := 1148) (quiet o gf273) ?_
  refine Path.join (m := 668) (quiet o gf274) ?_
  refine Path.join (m := 188) (quiet o gf275) ?_
  exact (quiet o gf276)

theorem case1LO1LD : Answer (some (true,false,14),some (true,false,3)) (some 3000) := by
  let o : Hole := (some (true,false,14),some (true,false,3))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2999) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 2997) (quiet o gf520) ?_
  refine Path.join (m := 2996) (cert o 1 f521 f565 rfl) ?_
  refine Path.join (m := 2995) (quiet o gf565) ?_
  refine Path.join (m := 2992) (quiet o gf379) ?_
  refine Path.join (m := 2990) (quiet o gf380) ?_
  refine Path.join (m := 2989) (quiet o gf381) ?_
  refine Path.join (m := 2987) (quiet o gf358) ?_
  refine Path.join (m := 2986) (quiet o gf359) ?_
  refine Path.join (m := 2985) (quiet o gf360) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LO1LE : Answer (some (true,false,14),some (true,false,4)) (some 4) := by
  let o : Hole := (some (true,false,14),some (true,false,4))
  refine Path.close (b := f566) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 1) (quiet o gf520) ?_
  exact (cert o 1 f521 f566 rfl)

theorem case1LO1LF : Answer (some (true,false,14),some (true,false,5)) (some 3318) := by
  let o : Hole := (some (true,false,14),some (true,false,5))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3317) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 3315) (quiet o gf520) ?_
  refine Path.join (m := 3314) (cert o 1 f521 f567 rfl) ?_
  refine Path.join (m := 3312) (quiet o gf567) ?_
  refine Path.join (m := 2989) (quiet o gf357) ?_
  refine Path.join (m := 2987) (quiet o gf358) ?_
  refine Path.join (m := 2986) (quiet o gf359) ?_
  refine Path.join (m := 2985) (quiet o gf360) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LO1LG : Answer (some (true,false,14),some (true,false,6)) (some 2988) := by
  let o : Hole := (some (true,false,14),some (true,false,6))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2987) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 2985) (quiet o gf520) ?_
  refine Path.join (m := 2984) (cert o 1 f521 f362 rfl) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LO1LJ : Answer (some (true,false,14),some (true,false,9)) (some 2996) := by
  let o : Hole := (some (true,false,14),some (true,false,9))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2995) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 2993) (quiet o gf520) ?_
  refine Path.join (m := 2992) (cert o 1 f521 f380 rfl) ?_
  refine Path.join (m := 2990) (quiet o gf380) ?_
  refine Path.join (m := 2989) (quiet o gf381) ?_
  refine Path.join (m := 2987) (quiet o gf358) ?_
  refine Path.join (m := 2986) (quiet o gf359) ?_
  refine Path.join (m := 2985) (quiet o gf360) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LO1LK : Answer (some (true,false,14),some (true,false,10)) (some 2994) := by
  let o : Hole := (some (true,false,14),some (true,false,10))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2993) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 2991) (quiet o gf520) ?_
  refine Path.join (m := 2990) (cert o 1 f521 f568 rfl) ?_
  refine Path.join (m := 2988) (quiet o gf568) ?_
  refine Path.join (m := 2987) (quiet o gf564) ?_
  refine Path.join (m := 2986) (quiet o gf359) ?_
  refine Path.join (m := 2985) (quiet o gf360) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LO1LN : Answer (some (true,false,14),some (true,false,13)) (some 2956) := by
  let o : Hole := (some (true,false,14),some (true,false,13))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2955) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 2953) (quiet o gf520) ?_
  refine Path.join (m := 2952) (cert o 1 f521 f569 rfl) ?_
  refine Path.join (m := 2950) (quiet o gf569) ?_
  refine Path.join (m := 2949) (quiet o gf364) ?_
  refine Path.join (m := 2948) (quiet o gf365) ?_
  refine Path.join (m := 2947) (quiet o gf356) ?_
  refine Path.join (m := 2946) (quiet o gf335) ?_
  refine Path.join (m := 2872) (quiet o gf336) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LO1LO : Answer (some (true,false,14),some (true,false,14)) (some 7) := by
  let o : Hole := (some (true,false,14),some (true,false,14))
  refine Path.close (b := f572) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 6) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 4) (quiet o gf520) ?_
  refine Path.join (m := 3) (cert o 1 f521 f570 rfl) ?_
  refine Path.join (m := 1) (quiet o gf570) ?_
  exact (quiet o gf571)

theorem case1LO1LP : Answer (some (true,false,14),some (true,false,15)) (some 3000) := by
  let o : Hole := (some (true,false,14),some (true,false,15))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2999) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 2997) (quiet o gf520) ?_
  refine Path.join (m := 2996) (cert o 1 f521 f378 rfl) ?_
  refine Path.join (m := 2995) (quiet o gf378) ?_
  refine Path.join (m := 2992) (quiet o gf379) ?_
  refine Path.join (m := 2990) (quiet o gf380) ?_
  refine Path.join (m := 2989) (quiet o gf381) ?_
  refine Path.join (m := 2987) (quiet o gf358) ?_
  refine Path.join (m := 2986) (quiet o gf359) ?_
  refine Path.join (m := 2985) (quiet o gf360) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LO1LQ : Answer (some (true,false,14),some (true,false,16)) (some 8) := by
  let o : Hole := (some (true,false,14),some (true,false,16))
  refine Path.close (b := f554) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 7) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 5) (quiet o gf520) ?_
  refine Path.join (m := 4) (cert o 1 f521 f573 rfl) ?_
  refine Path.join (m := 2) (quiet o gf573) ?_
  exact (quiet o gf553)

theorem case1LO1RB : Answer (some (true,false,14),some (true,true,1)) (some 5) := by
  let o : Hole := (some (true,false,14),some (true,true,1))
  refine Path.close (b := f572) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 4) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 2) (quiet o gf520) ?_
  refine Path.join (m := 1) (cert o 1 f521 f571 rfl) ?_
  exact (quiet o gf571)

theorem case1LO1RC : Answer (some (true,false,14),some (true,true,2)) (some 2994) := by
  let o : Hole := (some (true,false,14),some (true,true,2))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2993) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 2991) (quiet o gf520) ?_
  refine Path.join (m := 2990) (cert o 1 f521 f381 rfl) ?_
  refine Path.join (m := 2989) (quiet o gf381) ?_
  refine Path.join (m := 2987) (quiet o gf358) ?_
  refine Path.join (m := 2986) (quiet o gf359) ?_
  refine Path.join (m := 2985) (quiet o gf360) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LO1RJ : Answer (some (true,false,14),some (true,true,9)) (some 8) := by
  let o : Hole := (some (true,false,14),some (true,true,9))
  refine Path.close (b := f575) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 7) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 5) (quiet o gf520) ?_
  refine Path.join (m := 3) (cert o 2 f521 f574 rfl) ?_
  exact (quiet o gf574)

theorem case1LO1RP : Answer (some (true,false,14),some (true,true,15)) (some 3002) := by
  let o : Hole := (some (true,false,14),some (true,true,15))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3001) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 2999) (quiet o gf520) ?_
  refine Path.join (m := 2998) (cert o 1 f521 f576 rfl) ?_
  refine Path.join (m := 2997) (quiet o gf576) ?_
  refine Path.join (m := 2996) (quiet o gf377) ?_
  refine Path.join (m := 2995) (quiet o gf378) ?_
  refine Path.join (m := 2992) (quiet o gf379) ?_
  refine Path.join (m := 2990) (quiet o gf380) ?_
  refine Path.join (m := 2989) (quiet o gf381) ?_
  refine Path.join (m := 2987) (quiet o gf358) ?_
  refine Path.join (m := 2986) (quiet o gf359) ?_
  refine Path.join (m := 2985) (quiet o gf360) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LPH : Answer (some (true,false,15),none) (some 5) := by
  let o : Hole := (some (true,false,15),none)
  refine Path.close (b := f521) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 4) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 2) (quiet o gf577) ?_
  exact (quiet o gf520)

theorem case1LP0LB : Answer (some (true,false,15),some (false,false,1)) (some 3596) := by
  let o : Hole := (some (true,false,15),some (false,false,1))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3595) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 3593) (quiet o gf577) ?_
  refine Path.join (m := 3591) (quiet o gf520) ?_
  refine Path.join (m := 3590) (cert o 1 f521 f284 rfl) ?_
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
  refine Path.join (m := 650) (cert o 1 f31 f578 rfl) ?_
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

theorem case1LP0LC : Answer (some (true,false,15),some (false,false,2)) (some 7152) := by
  let o : Hole := (some (true,false,15),some (false,false,2))
  refine Path.close (b := f322) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 7151) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 7149) (quiet o gf577) ?_
  refine Path.join (m := 7147) (quiet o gf520) ?_
  refine Path.join (m := 7146) (cert o 1 f521 f524 rfl) ?_
  refine Path.join (m := 7145) (quiet o gf524) ?_
  refine Path.join (m := 7144) (quiet o gf300) ?_
  refine Path.join (m := 6983) (quiet o gf301) ?_
  refine Path.join (m := 6833) (quiet o gf302) ?_
  refine Path.join (m := 6832) (cert o 1 f303 f579 rfl) ?_
  refine Path.join (m := 6830) (quiet o gf579) ?_
  refine Path.join (m := 6828) (quiet o gf525) ?_
  refine Path.join (m := 6827) (cert o 1 f526 f527 rfl) ?_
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
  refine Path.join (m := 619) (cert o 1 f318 f580 rfl) ?_
  refine Path.join (m := 617) (quiet o gf580) ?_
  refine Path.join (m := 615) (quiet o gf528) ?_
  refine Path.join (m := 614) (cert o 1 f529 f530 rfl) ?_
  refine Path.join (m := 613) (quiet o gf530) ?_
  refine Path.join (m := 612) (quiet o gf319) ?_
  refine Path.join (m := 132) (quiet o gf320) ?_
  exact (quiet o gf321)

theorem case1LP0LE : Answer (some (true,false,15),some (false,false,4)) (some 6) := by
  let o : Hole := (some (true,false,15),some (false,false,4))
  refine Path.close (b := f531) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 5) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 3) (quiet o gf577) ?_
  refine Path.join (m := 1) (quiet o gf520) ?_
  exact (cert o 1 f521 f531 rfl)

theorem case1LP0LF : Answer (some (true,false,15),some (false,false,5)) (some 8614) := by
  let o : Hole := (some (true,false,15),some (false,false,5))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8613) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 8611) (quiet o gf577) ?_
  refine Path.join (m := 8609) (quiet o gf520) ?_
  refine Path.join (m := 8608) (cert o 1 f521 f532 rfl) ?_
  refine Path.join (m := 8607) (quiet o gf532) ?_
  refine Path.join (m := 8606) (quiet o gf326) ?_
  refine Path.join (m := 8605) (quiet o gf327) ?_
  refine Path.join (m := 8529) (quiet o gf328) ?_
  refine Path.join (m := 8528) (quiet o gf229) ?_
  refine Path.join (m := 8437) (quiet o gf159) ?_
  refine Path.join (m := 7957) (quiet o gf160) ?_
  refine Path.join (m := 7477) (quiet o gf161) ?_
  refine Path.join (m := 7140) (quiet o gf162) ?_
  refine Path.join (m := 7139) (cert o 1 f163 f581 rfl) ?_
  refine Path.join (m := 7137) (quiet o gf581) ?_
  refine Path.join (m := 7135) (quiet o gf533) ?_
  refine Path.join (m := 7134) (cert o 1 f534 f535 rfl) ?_
  refine Path.join (m := 7133) (quiet o gf535) ?_
  refine Path.join (m := 7132) (quiet o gf329) ?_
  refine Path.join (m := 7131) (quiet o gf330) ?_
  refine Path.join (m := 6902) (quiet o gf331) ?_
  refine Path.join (m := 6422) (quiet o gf169) ?_
  refine Path.join (m := 5942) (quiet o gf170) ?_
  refine Path.join (m := 5462) (quiet o gf171) ?_
  refine Path.join (m := 4982) (quiet o gf172) ?_
  refine Path.join (m := 4502) (quiet o gf173) ?_
  refine Path.join (m := 4022) (quiet o gf174) ?_
  refine Path.join (m := 3542) (quiet o gf175) ?_
  refine Path.join (m := 3340) (quiet o gf176) ?_
  refine Path.join (m := 3339) (cert o 1 f177 f582 rfl) ?_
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

theorem case1LP0LM : Answer (some (true,false,15),some (false,false,12)) (some 8) := by
  let o : Hole := (some (true,false,15),some (false,false,12))
  refine Path.close (b := f531) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 7) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 5) (quiet o gf577) ?_
  refine Path.join (m := 3) (quiet o gf520) ?_
  refine Path.join (m := 2) (cert o 1 f521 f539 rfl) ?_
  refine Path.join (m := 1) (quiet o gf539) ?_
  exact (quiet o gf540)

theorem case1LP0LN : Answer (some (true,false,15),some (false,false,13)) (some 8884) := by
  let o : Hole := (some (true,false,15),some (false,false,13))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8883) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 8881) (quiet o gf577) ?_
  refine Path.join (m := 8879) (quiet o gf520) ?_
  refine Path.join (m := 8878) (cert o 1 f521 f541 rfl) ?_
  refine Path.join (m := 8877) (quiet o gf541) ?_
  refine Path.join (m := 8876) (quiet o gf347) ?_
  refine Path.join (m := 8875) (quiet o gf348) ?_
  refine Path.join (m := 8874) (quiet o gf323) ?_
  refine Path.join (m := 8873) (quiet o gf210) ?_
  refine Path.join (m := 8872) (quiet o gf211) ?_
  refine Path.join (m := 8799) (quiet o gf212) ?_
  refine Path.join (m := 8796) (quiet o gf158) ?_
  refine Path.join (m := 8705) (quiet o gf159) ?_
  refine Path.join (m := 8225) (quiet o gf160) ?_
  refine Path.join (m := 7745) (quiet o gf161) ?_
  refine Path.join (m := 7408) (quiet o gf162) ?_
  refine Path.join (m := 7407) (cert o 1 f163 f581 rfl) ?_
  refine Path.join (m := 7405) (quiet o gf581) ?_
  refine Path.join (m := 7403) (quiet o gf533) ?_
  refine Path.join (m := 7402) (cert o 1 f534 f542 rfl) ?_
  refine Path.join (m := 7401) (quiet o gf542) ?_
  refine Path.join (m := 7400) (quiet o gf349) ?_
  refine Path.join (m := 7399) (quiet o gf350) ?_
  refine Path.join (m := 7398) (quiet o gf324) ?_
  refine Path.join (m := 7397) (quiet o gf213) ?_
  refine Path.join (m := 7396) (quiet o gf214) ?_
  refine Path.join (m := 7164) (quiet o gf215) ?_
  refine Path.join (m := 7162) (quiet o gf216) ?_
  refine Path.join (m := 6905) (quiet o gf167) ?_
  refine Path.join (m := 6904) (quiet o gf168) ?_
  refine Path.join (m := 6424) (quiet o gf169) ?_
  refine Path.join (m := 5944) (quiet o gf170) ?_
  refine Path.join (m := 5464) (quiet o gf171) ?_
  refine Path.join (m := 4984) (quiet o gf172) ?_
  refine Path.join (m := 4504) (quiet o gf173) ?_
  refine Path.join (m := 4024) (quiet o gf174) ?_
  refine Path.join (m := 3544) (quiet o gf175) ?_
  refine Path.join (m := 3342) (quiet o gf176) ?_
  refine Path.join (m := 3341) (cert o 1 f177 f582 rfl) ?_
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

theorem case1LP0LQ : Answer (some (true,false,15),some (false,false,16)) (some 8890) := by
  let o : Hole := (some (true,false,15),some (false,false,16))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8889) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 8887) (quiet o gf577) ?_
  refine Path.join (m := 8885) (quiet o gf520) ?_
  refine Path.join (m := 8884) (cert o 1 f521 f544 rfl) ?_
  refine Path.join (m := 8883) (quiet o gf544) ?_
  refine Path.join (m := 8882) (quiet o gf545) ?_
  refine Path.join (m := 8881) (quiet o gf546) ?_
  refine Path.join (m := 8880) (quiet o gf478) ?_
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
  refine Path.join (m := 7411) (cert o 1 f163 f581 rfl) ?_
  refine Path.join (m := 7409) (quiet o gf581) ?_
  refine Path.join (m := 7407) (quiet o gf533) ?_
  refine Path.join (m := 7406) (cert o 1 f534 f547 rfl) ?_
  refine Path.join (m := 7405) (quiet o gf547) ?_
  refine Path.join (m := 7404) (quiet o gf548) ?_
  refine Path.join (m := 7403) (quiet o gf549) ?_
  refine Path.join (m := 7402) (quiet o gf480) ?_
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
  refine Path.join (m := 3343) (cert o 1 f177 f582 rfl) ?_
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

theorem case1LP0RC : Answer (some (true,false,15),some (false,true,2)) (some 8) := by
  let o : Hole := (some (true,false,15),some (false,true,2))
  refine Path.close (b := f554) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 7) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 5) (quiet o gf577) ?_
  refine Path.join (m := 3) (quiet o gf520) ?_
  refine Path.join (m := 2) (cert o 1 f521 f553 rfl) ?_
  exact (quiet o gf553)

theorem case1LP0RE : Answer (some (true,false,15),some (false,true,4)) (some 2992) := by
  let o : Hole := (some (true,false,15),some (false,true,4))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2991) (cert o 1 f0 f577 rfl) ?_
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

theorem case1LP0RF : Answer (some (true,false,15),some (false,true,5)) (some 38786) := by
  let o : Hole := (some (true,false,15),some (false,true,5))
  refine Path.close (b := f476) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 38785) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 38783) (quiet o gf577) ?_
  refine Path.join (m := 38781) (quiet o gf520) ?_
  refine Path.join (m := 38780) (cert o 1 f521 f383 rfl) ?_
  refine Path.join (m := 38653) (quiet o gf383) ?_
  refine Path.join (m := 38503) (quiet o gf302) ?_
  refine Path.join (m := 38502) (cert o 1 f303 f579 rfl) ?_
  refine Path.join (m := 38500) (quiet o gf579) ?_
  refine Path.join (m := 38498) (quiet o gf525) ?_
  refine Path.join (m := 38497) (cert o 1 f526 f385 rfl) ?_
  refine Path.join (m := 38017) (quiet o gf385) ?_
  refine Path.join (m := 37537) (quiet o gf386) ?_
  refine Path.join (m := 37057) (quiet o gf387) ?_
  refine Path.join (m := 36577) (quiet o gf388) ?_
  refine Path.join (m := 36097) (quiet o gf389) ?_
  refine Path.join (m := 35617) (quiet o gf390) ?_
  refine Path.join (m := 35137) (quiet o gf391) ?_
  refine Path.join (m := 34657) (quiet o gf392) ?_
  refine Path.join (m := 34522) (quiet o gf393) ?_
  refine Path.join (m := 34521) (cert o 1 f394 f583 rfl) ?_
  refine Path.join (m := 34519) (quiet o gf583) ?_
  refine Path.join (m := 34517) (quiet o gf555) ?_
  refine Path.join (m := 34516) (cert o 1 f556 f396 rfl) ?_
  refine Path.join (m := 34036) (quiet o gf396) ?_
  refine Path.join (m := 33556) (quiet o gf397) ?_
  refine Path.join (m := 33327) (quiet o gf398) ?_
  refine Path.join (m := 33326) (cert o 1 f399 f584 rfl) ?_
  refine Path.join (m := 33324) (quiet o gf584) ?_
  refine Path.join (m := 33322) (quiet o gf557) ?_
  refine Path.join (m := 33321) (cert o 1 f558 f401 rfl) ?_
  refine Path.join (m := 32841) (quiet o gf401) ?_
  refine Path.join (m := 32361) (quiet o gf402) ?_
  refine Path.join (m := 31881) (quiet o gf403) ?_
  refine Path.join (m := 31401) (quiet o gf404) ?_
  refine Path.join (m := 30921) (quiet o gf405) ?_
  refine Path.join (m := 30441) (quiet o gf406) ?_
  refine Path.join (m := 29961) (quiet o gf407) ?_
  refine Path.join (m := 29481) (quiet o gf408) ?_
  refine Path.join (m := 29001) (quiet o gf409) ?_
  refine Path.join (m := 28521) (quiet o gf410) ?_
  refine Path.join (m := 28041) (quiet o gf411) ?_
  refine Path.join (m := 27561) (quiet o gf412) ?_
  refine Path.join (m := 27081) (quiet o gf413) ?_
  refine Path.join (m := 26601) (quiet o gf414) ?_
  refine Path.join (m := 26121) (quiet o gf415) ?_
  refine Path.join (m := 25641) (quiet o gf416) ?_
  refine Path.join (m := 25161) (quiet o gf417) ?_
  refine Path.join (m := 24681) (quiet o gf418) ?_
  refine Path.join (m := 24201) (quiet o gf419) ?_
  refine Path.join (m := 23721) (quiet o gf420) ?_
  refine Path.join (m := 23241) (quiet o gf421) ?_
  refine Path.join (m := 22761) (quiet o gf422) ?_
  refine Path.join (m := 22281) (quiet o gf423) ?_
  refine Path.join (m := 21801) (quiet o gf424) ?_
  refine Path.join (m := 21321) (quiet o gf425) ?_
  refine Path.join (m := 20841) (quiet o gf426) ?_
  refine Path.join (m := 20361) (quiet o gf427) ?_
  refine Path.join (m := 19881) (quiet o gf428) ?_
  refine Path.join (m := 19401) (quiet o gf429) ?_
  refine Path.join (m := 18921) (quiet o gf430) ?_
  refine Path.join (m := 18441) (quiet o gf431) ?_
  refine Path.join (m := 17961) (quiet o gf432) ?_
  refine Path.join (m := 17481) (quiet o gf433) ?_
  refine Path.join (m := 17001) (quiet o gf434) ?_
  refine Path.join (m := 16806) (quiet o gf435) ?_
  refine Path.join (m := 16805) (cert o 1 f436 f585 rfl) ?_
  refine Path.join (m := 16803) (quiet o gf585) ?_
  refine Path.join (m := 16801) (quiet o gf559) ?_
  refine Path.join (m := 16800) (cert o 1 f560 f438 rfl) ?_
  refine Path.join (m := 16320) (quiet o gf438) ?_
  refine Path.join (m := 15840) (quiet o gf439) ?_
  refine Path.join (m := 15360) (quiet o gf440) ?_
  refine Path.join (m := 14880) (quiet o gf441) ?_
  refine Path.join (m := 14400) (quiet o gf442) ?_
  refine Path.join (m := 14123) (quiet o gf443) ?_
  refine Path.join (m := 14122) (cert o 1 f444 f586 rfl) ?_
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

theorem precase1LP0RG : Path (some (true,false,15),some (false,true,6)) 2022 (signal 7 5) (view f117) := by
  let o : Hole := (some (true,false,15),some (false,true,6))
  rw [←firstView]
  refine Path.join (m := 2021) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 2019) (quiet o gf577) ?_
  refine Path.join (m := 2017) (quiet o gf520) ?_
  refine Path.join (m := 2016) (cert o 1 f521 f110 rfl) ?_
  refine Path.join (m := 1903) (quiet o gf110) ?_
  refine Path.join (m := 1423) (quiet o gf111) ?_
  refine Path.join (m := 943) (quiet o gf112) ?_
  refine Path.join (m := 673) (quiet o gf113) ?_
  refine Path.join (m := 670) (quiet o gf114) ?_
  refine Path.join (m := 190) (quiet o gf115) ?_
  exact (quiet o gf116)

theorem case1LP0RM : Answer (some (true,false,15),some (false,true,12)) (some 2992) := by
  let o : Hole := (some (true,false,15),some (false,true,12))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2991) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 2989) (quiet o gf577) ?_
  refine Path.join (m := 2987) (quiet o gf520) ?_
  refine Path.join (m := 2986) (cert o 1 f521 f563 rfl) ?_
  refine Path.join (m := 2985) (quiet o gf563) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LP0RN : Answer (some (true,false,15),some (false,true,13)) (some 2994) := by
  let o : Hole := (some (true,false,15),some (false,true,13))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2993) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 2991) (quiet o gf577) ?_
  refine Path.join (m := 2989) (quiet o gf520) ?_
  refine Path.join (m := 2988) (cert o 1 f521 f564 rfl) ?_
  refine Path.join (m := 2987) (quiet o gf564) ?_
  refine Path.join (m := 2986) (quiet o gf359) ?_
  refine Path.join (m := 2985) (quiet o gf360) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LP1LB : Answer (some (true,false,15),some (true,false,1)) (some 8884) := by
  let o : Hole := (some (true,false,15),some (true,false,1))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8883) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 8881) (quiet o gf577) ?_
  refine Path.join (m := 8879) (quiet o gf520) ?_
  refine Path.join (m := 8878) (cert o 1 f521 f546 rfl) ?_
  refine Path.join (m := 8877) (quiet o gf546) ?_
  refine Path.join (m := 8876) (quiet o gf478) ?_
  refine Path.join (m := 8875) (quiet o gf348) ?_
  refine Path.join (m := 8874) (quiet o gf323) ?_
  refine Path.join (m := 8873) (quiet o gf210) ?_
  refine Path.join (m := 8872) (quiet o gf211) ?_
  refine Path.join (m := 8799) (quiet o gf212) ?_
  refine Path.join (m := 8796) (quiet o gf158) ?_
  refine Path.join (m := 8705) (quiet o gf159) ?_
  refine Path.join (m := 8225) (quiet o gf160) ?_
  refine Path.join (m := 7745) (quiet o gf161) ?_
  refine Path.join (m := 7408) (quiet o gf162) ?_
  refine Path.join (m := 7407) (cert o 1 f163 f581 rfl) ?_
  refine Path.join (m := 7405) (quiet o gf581) ?_
  refine Path.join (m := 7403) (quiet o gf533) ?_
  refine Path.join (m := 7402) (cert o 1 f534 f549 rfl) ?_
  refine Path.join (m := 7401) (quiet o gf549) ?_
  refine Path.join (m := 7400) (quiet o gf480) ?_
  refine Path.join (m := 7399) (quiet o gf350) ?_
  refine Path.join (m := 7398) (quiet o gf324) ?_
  refine Path.join (m := 7397) (quiet o gf213) ?_
  refine Path.join (m := 7396) (quiet o gf214) ?_
  refine Path.join (m := 7164) (quiet o gf215) ?_
  refine Path.join (m := 7162) (quiet o gf216) ?_
  refine Path.join (m := 6905) (quiet o gf167) ?_
  refine Path.join (m := 6904) (quiet o gf168) ?_
  refine Path.join (m := 6424) (quiet o gf169) ?_
  refine Path.join (m := 5944) (quiet o gf170) ?_
  refine Path.join (m := 5464) (quiet o gf171) ?_
  refine Path.join (m := 4984) (quiet o gf172) ?_
  refine Path.join (m := 4504) (quiet o gf173) ?_
  refine Path.join (m := 4024) (quiet o gf174) ?_
  refine Path.join (m := 3544) (quiet o gf175) ?_
  refine Path.join (m := 3342) (quiet o gf176) ?_
  refine Path.join (m := 3341) (cert o 1 f177 f582 rfl) ?_
  refine Path.join (m := 3339) (quiet o gf582) ?_
  refine Path.join (m := 3337) (quiet o gf536) ?_
  refine Path.join (m := 3336) (cert o 1 f537 f552 rfl) ?_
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

theorem precase1LP1LC : Path (some (true,false,15),some (true,false,2)) 3296 (signal 7 5) (view f277) := by
  let o : Hole := (some (true,false,15),some (true,false,2))
  rw [←firstView]
  refine Path.join (m := 3295) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 3293) (quiet o gf577) ?_
  refine Path.join (m := 3291) (quiet o gf520) ?_
  refine Path.join (m := 3290) (cert o 1 f521 f493 rfl) ?_
  refine Path.join (m := 3288) (quiet o gf493) ?_
  refine Path.join (m := 2808) (quiet o gf354) ?_
  refine Path.join (m := 2588) (quiet o gf355) ?_
  refine Path.join (m := 2108) (quiet o gf271) ?_
  refine Path.join (m := 1628) (quiet o gf272) ?_
  refine Path.join (m := 1148) (quiet o gf273) ?_
  refine Path.join (m := 668) (quiet o gf274) ?_
  refine Path.join (m := 188) (quiet o gf275) ?_
  exact (quiet o gf276)

theorem case1LP1LD : Answer (some (true,false,15),some (true,false,3)) (some 3002) := by
  let o : Hole := (some (true,false,15),some (true,false,3))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3001) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 2999) (quiet o gf577) ?_
  refine Path.join (m := 2997) (quiet o gf520) ?_
  refine Path.join (m := 2996) (cert o 1 f521 f565 rfl) ?_
  refine Path.join (m := 2995) (quiet o gf565) ?_
  refine Path.join (m := 2992) (quiet o gf379) ?_
  refine Path.join (m := 2990) (quiet o gf380) ?_
  refine Path.join (m := 2989) (quiet o gf381) ?_
  refine Path.join (m := 2987) (quiet o gf358) ?_
  refine Path.join (m := 2986) (quiet o gf359) ?_
  refine Path.join (m := 2985) (quiet o gf360) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LP1LE : Answer (some (true,false,15),some (true,false,4)) (some 6) := by
  let o : Hole := (some (true,false,15),some (true,false,4))
  refine Path.close (b := f566) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 5) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 3) (quiet o gf577) ?_
  refine Path.join (m := 1) (quiet o gf520) ?_
  exact (cert o 1 f521 f566 rfl)

theorem case1LP1LF : Answer (some (true,false,15),some (true,false,5)) (some 3320) := by
  let o : Hole := (some (true,false,15),some (true,false,5))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3319) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 3317) (quiet o gf577) ?_
  refine Path.join (m := 3315) (quiet o gf520) ?_
  refine Path.join (m := 3314) (cert o 1 f521 f567 rfl) ?_
  refine Path.join (m := 3312) (quiet o gf567) ?_
  refine Path.join (m := 2989) (quiet o gf357) ?_
  refine Path.join (m := 2987) (quiet o gf358) ?_
  refine Path.join (m := 2986) (quiet o gf359) ?_
  refine Path.join (m := 2985) (quiet o gf360) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LP1LG : Answer (some (true,false,15),some (true,false,6)) (some 2990) := by
  let o : Hole := (some (true,false,15),some (true,false,6))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2989) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 2987) (quiet o gf577) ?_
  refine Path.join (m := 2985) (quiet o gf520) ?_
  refine Path.join (m := 2984) (cert o 1 f521 f362 rfl) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LP1LJ : Answer (some (true,false,15),some (true,false,9)) (some 2998) := by
  let o : Hole := (some (true,false,15),some (true,false,9))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2997) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 2995) (quiet o gf577) ?_
  refine Path.join (m := 2993) (quiet o gf520) ?_
  refine Path.join (m := 2992) (cert o 1 f521 f380 rfl) ?_
  refine Path.join (m := 2990) (quiet o gf380) ?_
  refine Path.join (m := 2989) (quiet o gf381) ?_
  refine Path.join (m := 2987) (quiet o gf358) ?_
  refine Path.join (m := 2986) (quiet o gf359) ?_
  refine Path.join (m := 2985) (quiet o gf360) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LP1LK : Answer (some (true,false,15),some (true,false,10)) (some 2996) := by
  let o : Hole := (some (true,false,15),some (true,false,10))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2995) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 2993) (quiet o gf577) ?_
  refine Path.join (m := 2991) (quiet o gf520) ?_
  refine Path.join (m := 2990) (cert o 1 f521 f568 rfl) ?_
  refine Path.join (m := 2988) (quiet o gf568) ?_
  refine Path.join (m := 2987) (quiet o gf564) ?_
  refine Path.join (m := 2986) (quiet o gf359) ?_
  refine Path.join (m := 2985) (quiet o gf360) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LP1LN : Answer (some (true,false,15),some (true,false,13)) (some 2958) := by
  let o : Hole := (some (true,false,15),some (true,false,13))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2957) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 2955) (quiet o gf577) ?_
  refine Path.join (m := 2953) (quiet o gf520) ?_
  refine Path.join (m := 2952) (cert o 1 f521 f569 rfl) ?_
  refine Path.join (m := 2950) (quiet o gf569) ?_
  refine Path.join (m := 2949) (quiet o gf364) ?_
  refine Path.join (m := 2948) (quiet o gf365) ?_
  refine Path.join (m := 2947) (quiet o gf356) ?_
  refine Path.join (m := 2946) (quiet o gf335) ?_
  refine Path.join (m := 2872) (quiet o gf336) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LP1LO : Answer (some (true,false,15),some (true,false,14)) (some 9) := by
  let o : Hole := (some (true,false,15),some (true,false,14))
  refine Path.close (b := f572) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 6) (quiet o gf577) ?_
  refine Path.join (m := 4) (quiet o gf520) ?_
  refine Path.join (m := 3) (cert o 1 f521 f570 rfl) ?_
  refine Path.join (m := 1) (quiet o gf570) ?_
  exact (quiet o gf571)

theorem case1LP1LP : Answer (some (true,false,15),some (true,false,15)) (some 3002) := by
  let o : Hole := (some (true,false,15),some (true,false,15))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3001) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 2999) (quiet o gf577) ?_
  refine Path.join (m := 2997) (quiet o gf520) ?_
  refine Path.join (m := 2996) (cert o 1 f521 f378 rfl) ?_
  refine Path.join (m := 2995) (quiet o gf378) ?_
  refine Path.join (m := 2992) (quiet o gf379) ?_
  refine Path.join (m := 2990) (quiet o gf380) ?_
  refine Path.join (m := 2989) (quiet o gf381) ?_
  refine Path.join (m := 2987) (quiet o gf358) ?_
  refine Path.join (m := 2986) (quiet o gf359) ?_
  refine Path.join (m := 2985) (quiet o gf360) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LP1LQ : Answer (some (true,false,15),some (true,false,16)) (some 10) := by
  let o : Hole := (some (true,false,15),some (true,false,16))
  refine Path.close (b := f554) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 9) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 7) (quiet o gf577) ?_
  refine Path.join (m := 5) (quiet o gf520) ?_
  refine Path.join (m := 4) (cert o 1 f521 f573 rfl) ?_
  refine Path.join (m := 2) (quiet o gf573) ?_
  exact (quiet o gf553)

theorem case1LP1RB : Answer (some (true,false,15),some (true,true,1)) (some 7) := by
  let o : Hole := (some (true,false,15),some (true,true,1))
  refine Path.close (b := f572) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 6) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 4) (quiet o gf577) ?_
  refine Path.join (m := 2) (quiet o gf520) ?_
  refine Path.join (m := 1) (cert o 1 f521 f571 rfl) ?_
  exact (quiet o gf571)

theorem case1LP1RC : Answer (some (true,false,15),some (true,true,2)) (some 2996) := by
  let o : Hole := (some (true,false,15),some (true,true,2))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2995) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 2993) (quiet o gf577) ?_
  refine Path.join (m := 2991) (quiet o gf520) ?_
  refine Path.join (m := 2990) (cert o 1 f521 f381 rfl) ?_
  refine Path.join (m := 2989) (quiet o gf381) ?_
  refine Path.join (m := 2987) (quiet o gf358) ?_
  refine Path.join (m := 2986) (quiet o gf359) ?_
  refine Path.join (m := 2985) (quiet o gf360) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LP1RJ : Answer (some (true,false,15),some (true,true,9)) (some 17) := by
  let o : Hole := (some (true,false,15),some (true,true,9))
  refine Path.close (b := f588) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 16) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 14) (quiet o gf577) ?_
  refine Path.join (m := 12) (quiet o gf520) ?_
  refine Path.join (m := 10) (cert o 2 f521 f587 rfl) ?_
  exact (quiet o gf587)

theorem precase1LP1RO : Path (some (true,false,15),some (true,true,14)) 2038 (signal 7 5) (view f117) := by
  let o : Hole := (some (true,false,15),some (true,true,14))
  rw [←firstView]
  refine Path.join (m := 2037) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 2035) (quiet o gf577) ?_
  refine Path.join (m := 2033) (quiet o gf520) ?_
  refine Path.join (m := 2032) (cert o 1 f521 f589 rfl) ?_
  refine Path.join (m := 2031) (quiet o gf589) ?_
  refine Path.join (m := 2030) (cert o 1 f590 f591 rfl) ?_
  refine Path.join (m := 2021) (quiet o gf591) ?_
  refine Path.join (m := 2016) (quiet o gf109) ?_
  refine Path.join (m := 1903) (quiet o gf110) ?_
  refine Path.join (m := 1423) (quiet o gf111) ?_
  refine Path.join (m := 943) (quiet o gf112) ?_
  refine Path.join (m := 673) (quiet o gf113) ?_
  refine Path.join (m := 670) (quiet o gf114) ?_
  refine Path.join (m := 190) (quiet o gf115) ?_
  exact (quiet o gf116)

theorem case1LP1RP : Answer (some (true,false,15),some (true,true,15)) (some 3004) := by
  let o : Hole := (some (true,false,15),some (true,true,15))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3003) (cert o 1 f0 f577 rfl) ?_
  refine Path.join (m := 3001) (quiet o gf577) ?_
  refine Path.join (m := 2999) (quiet o gf520) ?_
  refine Path.join (m := 2998) (cert o 1 f521 f576 rfl) ?_
  refine Path.join (m := 2997) (quiet o gf576) ?_
  refine Path.join (m := 2996) (quiet o gf377) ?_
  refine Path.join (m := 2995) (quiet o gf378) ?_
  refine Path.join (m := 2992) (quiet o gf379) ?_
  refine Path.join (m := 2990) (quiet o gf380) ?_
  refine Path.join (m := 2989) (quiet o gf381) ?_
  refine Path.join (m := 2987) (quiet o gf358) ?_
  refine Path.join (m := 2986) (quiet o gf359) ?_
  refine Path.join (m := 2985) (quiet o gf360) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1LQH : Answer (some (true,false,16),none) (some 1) := by
  refine Path.close (b := f592) ?_ rfl rfl rfl
  rw [←firstView]
  exact (cert (some (true,false,16),none) 1 f0 f592 rfl)

theorem case1LQ0LA : Answer (some (true,false,16),some (false,false,0)) (some 2814) := by
  let o : Hole := (some (true,false,16),some (false,false,0))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2812) (cert o 2 f0 f23 rfl) ?_
  refine Path.join (m := 2808) (quiet o gf23) ?_
  refine Path.join (m := 2807) (quiet o gf24) ?_
  refine Path.join (m := 2327) (quiet o gf25) ?_
  refine Path.join (m := 1847) (quiet o gf26) ?_
  refine Path.join (m := 1367) (quiet o gf27) ?_
  refine Path.join (m := 887) (quiet o gf28) ?_
  refine Path.join (m := 407) (quiet o gf29) ?_
  refine Path.join (m := 33) (quiet o gf30) ?_
  refine Path.join (m := 31) (cert o 2 f31 f36 rfl) ?_
  refine Path.join (m := 27) (quiet o gf36) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case1LQ0LB : Answer (some (true,false,16),some (false,false,1)) (some 3) := by
  let o : Hole := (some (true,false,16),some (false,false,1))
  refine Path.close (b := f594) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 1) (cert o 2 f0 f593 rfl) ?_
  exact (quiet o gf593)
end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.case1LQ0LB
