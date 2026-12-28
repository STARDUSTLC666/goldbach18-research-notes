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

theorem precase1RP0RG : Path (some (true,true,15),some (false,true,6)) 2024 (signal 7 5) (view f117) := by
  let o : Hole := (some (true,true,15),some (false,true,6))
  rw [←firstView]
  refine Path.join (m := 2023) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 2021) (quiet o gf688) ?_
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

theorem case1RP0RM : Answer (some (true,true,15),some (false,true,12)) (some 2994) := by
  let o : Hole := (some (true,true,15),some (false,true,12))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2993) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 2991) (quiet o gf688) ?_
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

theorem case1RP0RN : Answer (some (true,true,15),some (false,true,13)) (some 2996) := by
  let o : Hole := (some (true,true,15),some (false,true,13))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2995) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 2993) (quiet o gf688) ?_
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

theorem case1RP1LB : Answer (some (true,true,15),some (true,false,1)) (some 8890) := by
  let o : Hole := (some (true,true,15),some (true,false,1))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8889) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 8887) (quiet o gf688) ?_
  refine Path.join (m := 8885) (quiet o gf577) ?_
  refine Path.join (m := 8883) (quiet o gf520) ?_
  refine Path.join (m := 8882) (cert o 1 f521 f546 rfl) ?_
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
  refine Path.join (m := 7411) (cert o 1 f163 f692 rfl) ?_
  refine Path.join (m := 7409) (quiet o gf692) ?_
  refine Path.join (m := 7407) (quiet o gf581) ?_
  refine Path.join (m := 7405) (quiet o gf533) ?_
  refine Path.join (m := 7404) (cert o 1 f534 f549 rfl) ?_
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
  refine Path.join (m := 3343) (cert o 1 f177 f693 rfl) ?_
  refine Path.join (m := 3341) (quiet o gf693) ?_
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

theorem precase1RP1LC : Path (some (true,true,15),some (true,false,2)) 3298 (signal 7 5) (view f277) := by
  let o : Hole := (some (true,true,15),some (true,false,2))
  rw [←firstView]
  refine Path.join (m := 3297) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 3295) (quiet o gf688) ?_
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

theorem case1RP1LD : Answer (some (true,true,15),some (true,false,3)) (some 3004) := by
  let o : Hole := (some (true,true,15),some (true,false,3))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3003) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 3001) (quiet o gf688) ?_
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

theorem case1RP1LE : Answer (some (true,true,15),some (true,false,4)) (some 8) := by
  let o : Hole := (some (true,true,15),some (true,false,4))
  refine Path.close (b := f566) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 7) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 5) (quiet o gf688) ?_
  refine Path.join (m := 3) (quiet o gf577) ?_
  refine Path.join (m := 1) (quiet o gf520) ?_
  exact (cert o 1 f521 f566 rfl)

theorem case1RP1LF : Answer (some (true,true,15),some (true,false,5)) (some 3322) := by
  let o : Hole := (some (true,true,15),some (true,false,5))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3321) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 3319) (quiet o gf688) ?_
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

theorem case1RP1LG : Answer (some (true,true,15),some (true,false,6)) (some 2992) := by
  let o : Hole := (some (true,true,15),some (true,false,6))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2991) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 2989) (quiet o gf688) ?_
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

theorem case1RP1LJ : Answer (some (true,true,15),some (true,false,9)) (some 3000) := by
  let o : Hole := (some (true,true,15),some (true,false,9))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2999) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 2997) (quiet o gf688) ?_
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

theorem case1RP1LK : Answer (some (true,true,15),some (true,false,10)) (some 2998) := by
  let o : Hole := (some (true,true,15),some (true,false,10))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2997) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 2995) (quiet o gf688) ?_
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

theorem case1RP1LN : Answer (some (true,true,15),some (true,false,13)) (some 2960) := by
  let o : Hole := (some (true,true,15),some (true,false,13))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2959) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 2957) (quiet o gf688) ?_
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

theorem case1RP1LO : Answer (some (true,true,15),some (true,false,14)) (some 11) := by
  let o : Hole := (some (true,true,15),some (true,false,14))
  refine Path.close (b := f572) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 10) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 8) (quiet o gf688) ?_
  refine Path.join (m := 6) (quiet o gf577) ?_
  refine Path.join (m := 4) (quiet o gf520) ?_
  refine Path.join (m := 3) (cert o 1 f521 f570 rfl) ?_
  refine Path.join (m := 1) (quiet o gf570) ?_
  exact (quiet o gf571)

theorem case1RP1LP : Answer (some (true,true,15),some (true,false,15)) (some 3004) := by
  let o : Hole := (some (true,true,15),some (true,false,15))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3003) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 3001) (quiet o gf688) ?_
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

theorem case1RP1LQ : Answer (some (true,true,15),some (true,false,16)) (some 12) := by
  let o : Hole := (some (true,true,15),some (true,false,16))
  refine Path.close (b := f554) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 11) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 9) (quiet o gf688) ?_
  refine Path.join (m := 7) (quiet o gf577) ?_
  refine Path.join (m := 5) (quiet o gf520) ?_
  refine Path.join (m := 4) (cert o 1 f521 f573 rfl) ?_
  refine Path.join (m := 2) (quiet o gf573) ?_
  exact (quiet o gf553)

theorem case1RP1RB : Answer (some (true,true,15),some (true,true,1)) (some 9) := by
  let o : Hole := (some (true,true,15),some (true,true,1))
  refine Path.close (b := f572) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 6) (quiet o gf688) ?_
  refine Path.join (m := 4) (quiet o gf577) ?_
  refine Path.join (m := 2) (quiet o gf520) ?_
  refine Path.join (m := 1) (cert o 1 f521 f571 rfl) ?_
  exact (quiet o gf571)

theorem case1RP1RC : Answer (some (true,true,15),some (true,true,2)) (some 2998) := by
  let o : Hole := (some (true,true,15),some (true,true,2))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2997) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 2995) (quiet o gf688) ?_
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

theorem case1RP1RJ : Answer (some (true,true,15),some (true,true,9)) (some 21) := by
  let o : Hole := (some (true,true,15),some (true,true,9))
  refine Path.close (b := f588) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 20) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 18) (quiet o gf688) ?_
  refine Path.join (m := 16) (quiet o gf577) ?_
  refine Path.join (m := 14) (quiet o gf520) ?_
  refine Path.join (m := 12) (cert o 2 f521 f698 rfl) ?_
  refine Path.join (m := 10) (quiet o gf698) ?_
  exact (quiet o gf587)

theorem precase1RP1RO : Path (some (true,true,15),some (true,true,14)) 2042 (signal 7 5) (view f117) := by
  let o : Hole := (some (true,true,15),some (true,true,14))
  rw [←firstView]
  refine Path.join (m := 2041) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 2039) (quiet o gf688) ?_
  refine Path.join (m := 2037) (quiet o gf577) ?_
  refine Path.join (m := 2035) (quiet o gf520) ?_
  refine Path.join (m := 2034) (cert o 1 f521 f589 rfl) ?_
  refine Path.join (m := 2033) (quiet o gf589) ?_
  refine Path.join (m := 2032) (cert o 1 f590 f699 rfl) ?_
  refine Path.join (m := 2030) (quiet o gf699) ?_
  refine Path.join (m := 2021) (quiet o gf591) ?_
  refine Path.join (m := 2016) (quiet o gf109) ?_
  refine Path.join (m := 1903) (quiet o gf110) ?_
  refine Path.join (m := 1423) (quiet o gf111) ?_
  refine Path.join (m := 943) (quiet o gf112) ?_
  refine Path.join (m := 673) (quiet o gf113) ?_
  refine Path.join (m := 670) (quiet o gf114) ?_
  refine Path.join (m := 190) (quiet o gf115) ?_
  exact (quiet o gf116)

theorem case1RP1RP : Answer (some (true,true,15),some (true,true,15)) (some 3006) := by
  let o : Hole := (some (true,true,15),some (true,true,15))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3005) (cert o 1 f0 f688 rfl) ?_
  refine Path.join (m := 3003) (quiet o gf688) ?_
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

theorem case1RQH : Answer (some (true,true,16),none) (some 1) := by
  refine Path.close (b := f521) ?_ rfl rfl rfl
  rw [←firstView]
  exact (cert (some (true,true,16),none) 1 f0 f521 rfl)

theorem case1RQ0LB : Answer (some (true,true,16),some (false,false,1)) (some 3588) := by
  let o : Hole := (some (true,true,16),some (false,false,1))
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

theorem case1RQ0LC : Answer (some (true,true,16),some (false,false,2)) (some 7140) := by
  let o : Hole := (some (true,true,16),some (false,false,2))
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

theorem case1RQ0LE : Answer (some (true,true,16),some (false,false,4)) (some 2) := by
  refine Path.close (b := f531) ?_ rfl rfl rfl
  rw [←firstView]
  exact (cert (some (true,true,16),some (false,false,4)) 2 f0 f531 rfl)

theorem case1RQ0LF : Answer (some (true,true,16),some (false,false,5)) (some 8602) := by
  let o : Hole := (some (true,true,16),some (false,false,5))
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

theorem case1RQ0LM : Answer (some (true,true,16),some (false,false,12)) (some 4) := by
  let o : Hole := (some (true,true,16),some (false,false,12))
  refine Path.close (b := f531) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2) (cert o 2 f0 f539 rfl) ?_
  refine Path.join (m := 1) (quiet o gf539) ?_
  exact (quiet o gf540)

theorem case1RQ0LN : Answer (some (true,true,16),some (false,false,13)) (some 8872) := by
  let o : Hole := (some (true,true,16),some (false,false,13))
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

theorem case1RQ0LQ : Answer (some (true,true,16),some (false,false,16)) (some 8878) := by
  let o : Hole := (some (true,true,16),some (false,false,16))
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

theorem case1RQ0RC : Answer (some (true,true,16),some (false,true,2)) (some 4) := by
  let o : Hole := (some (true,true,16),some (false,true,2))
  refine Path.close (b := f554) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2) (cert o 2 f0 f553 rfl) ?_
  exact (quiet o gf553)

theorem case1RQ0RE : Answer (some (true,true,16),some (false,true,4)) (some 2988) := by
  let o : Hole := (some (true,true,16),some (false,true,4))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2986) (cert o 2 f0 f360 rfl) ?_
  refine Path.join (m := 2985) (quiet o gf360) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1RQ0RF : Answer (some (true,true,16),some (false,true,5)) (some 38762) := by
  let o : Hole := (some (true,true,16),some (false,true,5))
  refine Path.close (b := f476) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 38760) (cert o 2 f0 f383 rfl) ?_
  refine Path.join (m := 38633) (quiet o gf383) ?_
  refine Path.join (m := 38483) (quiet o gf302) ?_
  refine Path.join (m := 38481) (cert o 2 f303 f385 rfl) ?_
  refine Path.join (m := 38001) (quiet o gf385) ?_
  refine Path.join (m := 37521) (quiet o gf386) ?_
  refine Path.join (m := 37041) (quiet o gf387) ?_
  refine Path.join (m := 36561) (quiet o gf388) ?_
  refine Path.join (m := 36081) (quiet o gf389) ?_
  refine Path.join (m := 35601) (quiet o gf390) ?_
  refine Path.join (m := 35121) (quiet o gf391) ?_
  refine Path.join (m := 34641) (quiet o gf392) ?_
  refine Path.join (m := 34506) (quiet o gf393) ?_
  refine Path.join (m := 34504) (cert o 2 f394 f396 rfl) ?_
  refine Path.join (m := 34024) (quiet o gf396) ?_
  refine Path.join (m := 33544) (quiet o gf397) ?_
  refine Path.join (m := 33315) (quiet o gf398) ?_
  refine Path.join (m := 33313) (cert o 2 f399 f401 rfl) ?_
  refine Path.join (m := 32833) (quiet o gf401) ?_
  refine Path.join (m := 32353) (quiet o gf402) ?_
  refine Path.join (m := 31873) (quiet o gf403) ?_
  refine Path.join (m := 31393) (quiet o gf404) ?_
  refine Path.join (m := 30913) (quiet o gf405) ?_
  refine Path.join (m := 30433) (quiet o gf406) ?_
  refine Path.join (m := 29953) (quiet o gf407) ?_
  refine Path.join (m := 29473) (quiet o gf408) ?_
  refine Path.join (m := 28993) (quiet o gf409) ?_
  refine Path.join (m := 28513) (quiet o gf410) ?_
  refine Path.join (m := 28033) (quiet o gf411) ?_
  refine Path.join (m := 27553) (quiet o gf412) ?_
  refine Path.join (m := 27073) (quiet o gf413) ?_
  refine Path.join (m := 26593) (quiet o gf414) ?_
  refine Path.join (m := 26113) (quiet o gf415) ?_
  refine Path.join (m := 25633) (quiet o gf416) ?_
  refine Path.join (m := 25153) (quiet o gf417) ?_
  refine Path.join (m := 24673) (quiet o gf418) ?_
  refine Path.join (m := 24193) (quiet o gf419) ?_
  refine Path.join (m := 23713) (quiet o gf420) ?_
  refine Path.join (m := 23233) (quiet o gf421) ?_
  refine Path.join (m := 22753) (quiet o gf422) ?_
  refine Path.join (m := 22273) (quiet o gf423) ?_
  refine Path.join (m := 21793) (quiet o gf424) ?_
  refine Path.join (m := 21313) (quiet o gf425) ?_
  refine Path.join (m := 20833) (quiet o gf426) ?_
  refine Path.join (m := 20353) (quiet o gf427) ?_
  refine Path.join (m := 19873) (quiet o gf428) ?_
  refine Path.join (m := 19393) (quiet o gf429) ?_
  refine Path.join (m := 18913) (quiet o gf430) ?_
  refine Path.join (m := 18433) (quiet o gf431) ?_
  refine Path.join (m := 17953) (quiet o gf432) ?_
  refine Path.join (m := 17473) (quiet o gf433) ?_
  refine Path.join (m := 16993) (quiet o gf434) ?_
  refine Path.join (m := 16798) (quiet o gf435) ?_
  refine Path.join (m := 16796) (cert o 2 f436 f438 rfl) ?_
  refine Path.join (m := 16316) (quiet o gf438) ?_
  refine Path.join (m := 15836) (quiet o gf439) ?_
  refine Path.join (m := 15356) (quiet o gf440) ?_
  refine Path.join (m := 14876) (quiet o gf441) ?_
  refine Path.join (m := 14396) (quiet o gf442) ?_
  refine Path.join (m := 14119) (quiet o gf443) ?_
  refine Path.join (m := 14117) (cert o 2 f444 f446 rfl) ?_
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

theorem precase1RQ0RG : Path (some (true,true,16),some (false,true,6)) 2018 (signal 7 5) (view f117) := by
  let o : Hole := (some (true,true,16),some (false,true,6))
  rw [←firstView]
  refine Path.join (m := 2016) (cert o 2 f0 f110 rfl) ?_
  refine Path.join (m := 1903) (quiet o gf110) ?_
  refine Path.join (m := 1423) (quiet o gf111) ?_
  refine Path.join (m := 943) (quiet o gf112) ?_
  refine Path.join (m := 673) (quiet o gf113) ?_
  refine Path.join (m := 670) (quiet o gf114) ?_
  refine Path.join (m := 190) (quiet o gf115) ?_
  exact (quiet o gf116)

theorem case1RQ0RM : Answer (some (true,true,16),some (false,true,12)) (some 2988) := by
  let o : Hole := (some (true,true,16),some (false,true,12))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2986) (cert o 2 f0 f563 rfl) ?_
  refine Path.join (m := 2985) (quiet o gf563) ?_
  refine Path.join (m := 2984) (quiet o gf361) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1RQ0RN : Answer (some (true,true,16),some (false,true,13)) (some 2990) := by
  let o : Hole := (some (true,true,16),some (false,true,13))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2988) (cert o 2 f0 f564 rfl) ?_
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

theorem case1RQ1LB : Answer (some (true,true,16),some (true,false,1)) (some 8872) := by
  let o : Hole := (some (true,true,16),some (true,false,1))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8870) (cert o 2 f0 f546 rfl) ?_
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
  refine Path.join (m := 7398) (cert o 2 f163 f549 rfl) ?_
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
  refine Path.join (m := 3336) (cert o 2 f177 f552 rfl) ?_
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

theorem precase1RQ1LC : Path (some (true,true,16),some (true,false,2)) 3292 (signal 7 5) (view f277) := by
  let o : Hole := (some (true,true,16),some (true,false,2))
  rw [←firstView]
  refine Path.join (m := 3290) (cert o 2 f0 f493 rfl) ?_
  refine Path.join (m := 3288) (quiet o gf493) ?_
  refine Path.join (m := 2808) (quiet o gf354) ?_
  refine Path.join (m := 2588) (quiet o gf355) ?_
  refine Path.join (m := 2108) (quiet o gf271) ?_
  refine Path.join (m := 1628) (quiet o gf272) ?_
  refine Path.join (m := 1148) (quiet o gf273) ?_
  refine Path.join (m := 668) (quiet o gf274) ?_
  refine Path.join (m := 188) (quiet o gf275) ?_
  exact (quiet o gf276)

theorem case1RQ1LD : Answer (some (true,true,16),some (true,false,3)) (some 2998) := by
  let o : Hole := (some (true,true,16),some (true,false,3))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2996) (cert o 2 f0 f565 rfl) ?_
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

theorem case1RQ1LE : Answer (some (true,true,16),some (true,false,4)) (some 2) := by
  refine Path.close (b := f566) ?_ rfl rfl rfl
  rw [←firstView]
  exact (cert (some (true,true,16),some (true,false,4)) 2 f0 f566 rfl)

theorem case1RQ1LF : Answer (some (true,true,16),some (true,false,5)) (some 3316) := by
  let o : Hole := (some (true,true,16),some (true,false,5))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3314) (cert o 2 f0 f567 rfl) ?_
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

theorem case1RQ1LG : Answer (some (true,true,16),some (true,false,6)) (some 2986) := by
  let o : Hole := (some (true,true,16),some (true,false,6))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2984) (cert o 2 f0 f362 rfl) ?_
  refine Path.join (m := 2872) (quiet o gf362) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case1RQ1LJ : Answer (some (true,true,16),some (true,false,9)) (some 2994) := by
  let o : Hole := (some (true,true,16),some (true,false,9))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2992) (cert o 2 f0 f380 rfl) ?_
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

theorem case1RQ1LK : Answer (some (true,true,16),some (true,false,10)) (some 2992) := by
  let o : Hole := (some (true,true,16),some (true,false,10))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2990) (cert o 2 f0 f568 rfl) ?_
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

theorem case1RQ1LN : Answer (some (true,true,16),some (true,false,13)) (some 2954) := by
  let o : Hole := (some (true,true,16),some (true,false,13))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2952) (cert o 2 f0 f569 rfl) ?_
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

theorem case1RQ1LO : Answer (some (true,true,16),some (true,false,14)) (some 5) := by
  let o : Hole := (some (true,true,16),some (true,false,14))
  refine Path.close (b := f572) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3) (cert o 2 f0 f570 rfl) ?_
  refine Path.join (m := 1) (quiet o gf570) ?_
  exact (quiet o gf571)

theorem case1RQ1LP : Answer (some (true,true,16),some (true,false,15)) (some 2998) := by
  let o : Hole := (some (true,true,16),some (true,false,15))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2996) (cert o 2 f0 f378 rfl) ?_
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

theorem case1RQ1LQ : Answer (some (true,true,16),some (true,false,16)) (some 6) := by
  let o : Hole := (some (true,true,16),some (true,false,16))
  refine Path.close (b := f554) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 4) (cert o 2 f0 f573 rfl) ?_
  refine Path.join (m := 2) (quiet o gf573) ?_
  exact (quiet o gf553)

theorem case1RQ1RB : Answer (some (true,true,16),some (true,true,1)) (some 3) := by
  let o : Hole := (some (true,true,16),some (true,true,1))
  refine Path.close (b := f572) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 1) (cert o 2 f0 f571 rfl) ?_
  exact (quiet o gf571)

theorem case1RQ1RC : Answer (some (true,true,16),some (true,true,2)) (some 2992) := by
  let o : Hole := (some (true,true,16),some (true,true,2))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2990) (cert o 2 f0 f381 rfl) ?_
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

theorem case1RQ1RP : Answer (some (true,true,16),some (true,true,15)) (some 3000) := by
  let o : Hole := (some (true,true,16),some (true,true,15))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2998) (cert o 2 f0 f576 rfl) ?_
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
end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.case1RQ1RP
