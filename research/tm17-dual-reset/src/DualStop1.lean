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

theorem case0RNX (q : Slot) : Answer (some (false,true,13),q) (some 8866) := by
  let o : Hole := (some (false,true,13),q)
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8865) (cert o 1 f0 f347 rfl) ?_
  refine Path.join (m := 8864) (quiet o gf347) ?_
  refine Path.join (m := 8863) (quiet o gf348) ?_
  refine Path.join (m := 8862) (quiet o gf323) ?_
  refine Path.join (m := 8861) (quiet o gf210) ?_
  refine Path.join (m := 8860) (quiet o gf211) ?_
  refine Path.join (m := 8787) (quiet o gf212) ?_
  refine Path.join (m := 8784) (quiet o gf158) ?_
  refine Path.join (m := 8693) (quiet o gf159) ?_
  refine Path.join (m := 8213) (quiet o gf160) ?_
  refine Path.join (m := 7733) (quiet o gf161) ?_
  refine Path.join (m := 7396) (quiet o gf162) ?_
  refine Path.join (m := 7395) (cert o 1 f163 f349 rfl) ?_
  refine Path.join (m := 7394) (quiet o gf349) ?_
  refine Path.join (m := 7393) (quiet o gf350) ?_
  refine Path.join (m := 7392) (quiet o gf324) ?_
  refine Path.join (m := 7391) (quiet o gf213) ?_
  refine Path.join (m := 7390) (quiet o gf214) ?_
  refine Path.join (m := 7158) (quiet o gf215) ?_
  refine Path.join (m := 7156) (quiet o gf216) ?_
  refine Path.join (m := 6899) (quiet o gf167) ?_
  refine Path.join (m := 6898) (quiet o gf168) ?_
  refine Path.join (m := 6418) (quiet o gf169) ?_
  refine Path.join (m := 5938) (quiet o gf170) ?_
  refine Path.join (m := 5458) (quiet o gf171) ?_
  refine Path.join (m := 4978) (quiet o gf172) ?_
  refine Path.join (m := 4498) (quiet o gf173) ?_
  refine Path.join (m := 4018) (quiet o gf174) ?_
  refine Path.join (m := 3538) (quiet o gf175) ?_
  refine Path.join (m := 3336) (quiet o gf176) ?_
  refine Path.join (m := 3335) (cert o 1 f177 f351 rfl) ?_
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

theorem case0RQH : Answer (some (false,true,16),none) (some 1) := by
  refine Path.close (b := f353) ?_ rfl rfl rfl
  rw [←firstView]
  exact (cert (some (false,true,16),none) 1 f0 f353 rfl)

theorem case0RQ0LE : Answer (some (false,true,16),some (false,false,4)) (some 3584) := by
  let o : Hole := (some (false,true,16),some (false,false,4))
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

theorem case0RQ0LF : Answer (some (false,true,16),some (false,false,5)) (some 3492) := by
  let o : Hole := (some (false,true,16),some (false,false,5))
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

theorem case0RQ0LG : Answer (some (false,true,16),some (false,false,6)) (some 8860) := by
  let o : Hole := (some (false,true,16),some (false,false,6))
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

theorem case0RQ0LM : Answer (some (false,true,16),some (false,false,12)) (some 3584) := by
  let o : Hole := (some (false,true,16),some (false,false,12))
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

theorem case0RQ0LN : Answer (some (false,true,16),some (false,false,13)) (some 3588) := by
  let o : Hole := (some (false,true,16),some (false,false,13))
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

theorem case0RQ0LQ : Answer (some (false,true,16),some (false,false,16)) (some 2158) := by
  let o : Hole := (some (false,true,16),some (false,false,16))
  refine Path.close (b := f85) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2153) (cert o 5 f0 f88 rfl) ?_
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
  refine Path.join (m := 216) (cert o 5 f77 f91 rfl) ?_
  refine Path.join (m := 215) (quiet o gf91) ?_
  refine Path.join (m := 214) (quiet o gf92) ?_
  refine Path.join (m := 212) (quiet o gf93) ?_
  refine Path.join (m := 25) (quiet o gf81) ?_
  refine Path.join (m := 24) (quiet o gf82) ?_
  refine Path.join (m := 23) (quiet o gf83) ?_
  exact (quiet o gf84)

theorem case0RQ0RB : Answer (some (false,true,16),some (false,true,1)) (some 8866) := by
  let o : Hole := (some (false,true,16),some (false,true,1))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8864) (cert o 2 f0 f348 rfl) ?_
  refine Path.join (m := 8863) (quiet o gf348) ?_
  refine Path.join (m := 8862) (quiet o gf323) ?_
  refine Path.join (m := 8861) (quiet o gf210) ?_
  refine Path.join (m := 8860) (quiet o gf211) ?_
  refine Path.join (m := 8787) (quiet o gf212) ?_
  refine Path.join (m := 8784) (quiet o gf158) ?_
  refine Path.join (m := 8693) (quiet o gf159) ?_
  refine Path.join (m := 8213) (quiet o gf160) ?_
  refine Path.join (m := 7733) (quiet o gf161) ?_
  refine Path.join (m := 7396) (quiet o gf162) ?_
  refine Path.join (m := 7394) (cert o 2 f163 f350 rfl) ?_
  refine Path.join (m := 7393) (quiet o gf350) ?_
  refine Path.join (m := 7392) (quiet o gf324) ?_
  refine Path.join (m := 7391) (quiet o gf213) ?_
  refine Path.join (m := 7390) (quiet o gf214) ?_
  refine Path.join (m := 7158) (quiet o gf215) ?_
  refine Path.join (m := 7156) (quiet o gf216) ?_
  refine Path.join (m := 6899) (quiet o gf167) ?_
  refine Path.join (m := 6898) (quiet o gf168) ?_
  refine Path.join (m := 6418) (quiet o gf169) ?_
  refine Path.join (m := 5938) (quiet o gf170) ?_
  refine Path.join (m := 5458) (quiet o gf171) ?_
  refine Path.join (m := 4978) (quiet o gf172) ?_
  refine Path.join (m := 4498) (quiet o gf173) ?_
  refine Path.join (m := 4018) (quiet o gf174) ?_
  refine Path.join (m := 3538) (quiet o gf175) ?_
  refine Path.join (m := 3336) (quiet o gf176) ?_
  refine Path.join (m := 3334) (cert o 2 f177 f352 rfl) ?_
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

theorem precase0RQ0RC : Path (some (false,true,16),some (false,true,2)) 3290 (signal 7 5) (view f277) := by
  let o : Hole := (some (false,true,16),some (false,true,2))
  rw [←firstView]
  refine Path.join (m := 3288) (cert o 2 f0 f354 rfl) ?_
  refine Path.join (m := 2808) (quiet o gf354) ?_
  refine Path.join (m := 2588) (quiet o gf355) ?_
  refine Path.join (m := 2108) (quiet o gf271) ?_
  refine Path.join (m := 1628) (quiet o gf272) ?_
  refine Path.join (m := 1148) (quiet o gf273) ?_
  refine Path.join (m := 668) (quiet o gf274) ?_
  refine Path.join (m := 188) (quiet o gf275) ?_
  exact (quiet o gf276)

theorem case0RQ0RE : Answer (some (false,true,16),some (false,true,4)) (some 2950) := by
  let o : Hole := (some (false,true,16),some (false,true,4))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2948) (cert o 2 f0 f356 rfl) ?_
  refine Path.join (m := 2947) (quiet o gf356) ?_
  refine Path.join (m := 2946) (quiet o gf335) ?_
  refine Path.join (m := 2872) (quiet o gf336) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case0RQ0RF : Answer (some (false,true,16),some (false,true,5)) (some 3314) := by
  let o : Hole := (some (false,true,16),some (false,true,5))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3312) (cert o 2 f0 f357 rfl) ?_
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

theorem case0RQ0RM : Answer (some (false,true,16),some (false,true,12)) (some 2950) := by
  let o : Hole := (some (false,true,16),some (false,true,12))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2948) (cert o 2 f0 f363 rfl) ?_
  refine Path.join (m := 2947) (quiet o gf363) ?_
  refine Path.join (m := 2946) (quiet o gf335) ?_
  refine Path.join (m := 2872) (quiet o gf336) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case0RQ0RN : Answer (some (false,true,16),some (false,true,13)) (some 2952) := by
  let o : Hole := (some (false,true,16),some (false,true,13))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2950) (cert o 2 f0 f364 rfl) ?_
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

theorem case0RQ1LB : Answer (some (false,true,16),some (true,false,1)) (some 7134) := by
  let o : Hole := (some (false,true,16),some (true,false,1))
  refine Path.close (b := f322) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 7132) (cert o 2 f0 f301 rfl) ?_
  refine Path.join (m := 6971) (quiet o gf301) ?_
  refine Path.join (m := 6821) (quiet o gf302) ?_
  refine Path.join (m := 6819) (cert o 2 f303 f305 rfl) ?_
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
  refine Path.join (m := 612) (cert o 2 f318 f320 rfl) ?_
  refine Path.join (m := 132) (quiet o gf320) ?_
  exact (quiet o gf321)

theorem case0RQ1LC : Answer (some (false,true,16),some (true,false,2)) (some 75) := by
  let o : Hole := (some (false,true,16),some (true,false,2))
  refine Path.close (b := f367) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 73) (cert o 2 f0 f366 rfl) ?_
  exact (quiet o gf366)

theorem case0RQ1LE : Answer (some (false,true,16),some (true,false,4)) (some 8596) := by
  let o : Hole := (some (false,true,16),some (true,false,4))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8594) (cert o 2 f0 f368 rfl) ?_
  refine Path.join (m := 8593) (quiet o gf368) ?_
  refine Path.join (m := 8517) (quiet o gf328) ?_
  refine Path.join (m := 8516) (quiet o gf229) ?_
  refine Path.join (m := 8425) (quiet o gf159) ?_
  refine Path.join (m := 7945) (quiet o gf160) ?_
  refine Path.join (m := 7465) (quiet o gf161) ?_
  refine Path.join (m := 7128) (quiet o gf162) ?_
  refine Path.join (m := 7126) (cert o 2 f163 f369 rfl) ?_
  refine Path.join (m := 7125) (quiet o gf369) ?_
  refine Path.join (m := 6896) (quiet o gf331) ?_
  refine Path.join (m := 6416) (quiet o gf169) ?_
  refine Path.join (m := 5936) (quiet o gf170) ?_
  refine Path.join (m := 5456) (quiet o gf171) ?_
  refine Path.join (m := 4976) (quiet o gf172) ?_
  refine Path.join (m := 4496) (quiet o gf173) ?_
  refine Path.join (m := 4016) (quiet o gf174) ?_
  refine Path.join (m := 3536) (quiet o gf175) ?_
  refine Path.join (m := 3334) (quiet o gf176) ?_
  refine Path.join (m := 3332) (cert o 2 f177 f370 rfl) ?_
  refine Path.join (m := 3331) (quiet o gf370) ?_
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

theorem case0RQ1LF : Answer (some (false,true,16),some (true,false,5)) (some 8862) := by
  let o : Hole := (some (false,true,16),some (true,false,5))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8860) (cert o 2 f0 f371 rfl) ?_
  refine Path.join (m := 8784) (quiet o gf371) ?_
  refine Path.join (m := 8783) (quiet o gf228) ?_
  refine Path.join (m := 8782) (quiet o gf229) ?_
  refine Path.join (m := 8691) (quiet o gf159) ?_
  refine Path.join (m := 8211) (quiet o gf160) ?_
  refine Path.join (m := 7731) (quiet o gf161) ?_
  refine Path.join (m := 7394) (quiet o gf162) ?_
  refine Path.join (m := 7392) (cert o 2 f163 f372 rfl) ?_
  refine Path.join (m := 7157) (quiet o gf372) ?_
  refine Path.join (m := 7154) (quiet o gf166) ?_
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
  refine Path.join (m := 3332) (cert o 2 f177 f373 rfl) ?_
  refine Path.join (m := 2866) (quiet o gf373) ?_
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

theorem case0RQ1LG : Answer (some (false,true,16),some (true,false,6)) (some 2948) := by
  let o : Hole := (some (false,true,16),some (true,false,6))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2946) (cert o 2 f0 f336 rfl) ?_
  refine Path.join (m := 2872) (quiet o gf336) ?_
  refine Path.join (m := 2392) (quiet o gf337) ?_
  refine Path.join (m := 1912) (quiet o gf338) ?_
  refine Path.join (m := 1432) (quiet o gf339) ?_
  refine Path.join (m := 952) (quiet o gf340) ?_
  refine Path.join (m := 472) (quiet o gf341) ?_
  exact (quiet o gf342)

theorem case0RQ1LJ : Answer (some (false,true,16),some (true,false,9)) (some 2956) := by
  let o : Hole := (some (false,true,16),some (true,false,9))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2953) (cert o 3 f0 f374 rfl) ?_
  refine Path.join (m := 2952) (quiet o gf374) ?_
  refine Path.join (m := 2949) (quiet o gf375) ?_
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

theorem case0RQ1LK : Answer (some (false,true,16),some (true,false,10)) (some 3000) := by
  let o : Hole := (some (false,true,16),some (true,false,10))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2998) (cert o 2 f0 f376 rfl) ?_
  refine Path.join (m := 2997) (quiet o gf376) ?_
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

theorem case0RQ1LL : Answer (some (false,true,16),some (true,false,11)) (some 38774) := by
  let o : Hole := (some (false,true,16),some (true,false,11))
  refine Path.close (b := f476) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 38772) (cert o 2 f0 f382 rfl) ?_
  refine Path.join (m := 38770) (quiet o gf382) ?_
  refine Path.join (m := 38643) (quiet o gf383) ?_
  refine Path.join (m := 38493) (quiet o gf302) ?_
  refine Path.join (m := 38491) (cert o 2 f303 f384 rfl) ?_
  refine Path.join (m := 38489) (quiet o gf384) ?_
  refine Path.join (m := 38009) (quiet o gf385) ?_
  refine Path.join (m := 37529) (quiet o gf386) ?_
  refine Path.join (m := 37049) (quiet o gf387) ?_
  refine Path.join (m := 36569) (quiet o gf388) ?_
  refine Path.join (m := 36089) (quiet o gf389) ?_
  refine Path.join (m := 35609) (quiet o gf390) ?_
  refine Path.join (m := 35129) (quiet o gf391) ?_
  refine Path.join (m := 34649) (quiet o gf392) ?_
  refine Path.join (m := 34514) (quiet o gf393) ?_
  refine Path.join (m := 34512) (cert o 2 f394 f395 rfl) ?_
  refine Path.join (m := 34510) (quiet o gf395) ?_
  refine Path.join (m := 34030) (quiet o gf396) ?_
  refine Path.join (m := 33550) (quiet o gf397) ?_
  refine Path.join (m := 33321) (quiet o gf398) ?_
  refine Path.join (m := 33319) (cert o 2 f399 f400 rfl) ?_
  refine Path.join (m := 33317) (quiet o gf400) ?_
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
  refine Path.join (m := 16800) (cert o 2 f436 f437 rfl) ?_
  refine Path.join (m := 16798) (quiet o gf437) ?_
  refine Path.join (m := 16318) (quiet o gf438) ?_
  refine Path.join (m := 15838) (quiet o gf439) ?_
  refine Path.join (m := 15358) (quiet o gf440) ?_
  refine Path.join (m := 14878) (quiet o gf441) ?_
  refine Path.join (m := 14398) (quiet o gf442) ?_
  refine Path.join (m := 14121) (quiet o gf443) ?_
  refine Path.join (m := 14119) (cert o 2 f444 f445 rfl) ?_
  refine Path.join (m := 14117) (quiet o gf445) ?_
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

theorem case0RQ1LM : Answer (some (false,true,16),some (true,false,12)) (some 8596) := by
  let o : Hole := (some (false,true,16),some (true,false,12))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8594) (cert o 2 f0 f327 rfl) ?_
  refine Path.join (m := 8593) (quiet o gf327) ?_
  refine Path.join (m := 8517) (quiet o gf328) ?_
  refine Path.join (m := 8516) (quiet o gf229) ?_
  refine Path.join (m := 8425) (quiet o gf159) ?_
  refine Path.join (m := 7945) (quiet o gf160) ?_
  refine Path.join (m := 7465) (quiet o gf161) ?_
  refine Path.join (m := 7128) (quiet o gf162) ?_
  refine Path.join (m := 7126) (cert o 2 f163 f330 rfl) ?_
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
  refine Path.join (m := 3332) (cert o 2 f177 f333 rfl) ?_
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

theorem case0RQ1LN : Answer (some (false,true,16),some (true,false,13)) (some 8872) := by
  let o : Hole := (some (false,true,16),some (true,false,13))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8870) (cert o 2 f0 f477 rfl) ?_
  refine Path.join (m := 8869) (quiet o gf477) ?_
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
  refine Path.join (m := 7398) (cert o 2 f163 f479 rfl) ?_
  refine Path.join (m := 7397) (quiet o gf479) ?_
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
  refine Path.join (m := 3336) (cert o 2 f177 f481 rfl) ?_
  refine Path.join (m := 3335) (quiet o gf481) ?_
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

theorem case0RQ1LO : Answer (some (false,true,16),some (true,false,14)) (some 8) := by
  let o : Hole := (some (false,true,16),some (true,false,14))
  refine Path.close (b := f486) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 6) (cert o 2 f0 f483 rfl) ?_
  refine Path.join (m := 4) (quiet o gf483) ?_
  refine Path.join (m := 3) (cert o 1 f484 f485 rfl) ?_
  exact (quiet o gf485)

theorem case0RQ1LP : Answer (some (false,true,16),some (true,false,15)) (some 8228) := by
  let o : Hole := (some (false,true,16),some (true,false,15))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8226) (cert o 2 f0 f487 rfl) ?_
  refine Path.join (m := 8224) (quiet o gf487) ?_
  refine Path.join (m := 8222) (quiet o gf483) ?_
  refine Path.join (m := 8221) (cert o 1 f484 f488 rfl) ?_
  refine Path.join (m := 8214) (quiet o gf488) ?_
  refine Path.join (m := 8210) (quiet o gf247) ?_
  refine Path.join (m := 8087) (quiet o gf248) ?_
  refine Path.join (m := 7607) (quiet o gf111) ?_
  refine Path.join (m := 7127) (quiet o gf112) ?_
  refine Path.join (m := 6857) (quiet o gf113) ?_
  refine Path.join (m := 6854) (quiet o gf114) ?_
  refine Path.join (m := 6374) (quiet o gf115) ?_
  refine Path.join (m := 6184) (quiet o gf116) ?_
  refine Path.join (m := 6182) (cert o 2 f117 f489 rfl) ?_
  refine Path.join (m := 6178) (quiet o gf489) ?_
  refine Path.join (m := 6177) (cert o 1 f490 f491 rfl) ?_
  refine Path.join (m := 6170) (quiet o gf491) ?_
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

theorem precase0RQ1LQ : Path (some (false,true,16),some (true,false,16)) 3298 (signal 7 5) (view f277) := by
  let o : Hole := (some (false,true,16),some (true,false,16))
  rw [←firstView]
  refine Path.join (m := 3293) (cert o 5 f0 f492 rfl) ?_
  refine Path.join (m := 3290) (quiet o gf492) ?_
  refine Path.join (m := 3288) (quiet o gf493) ?_
  refine Path.join (m := 2808) (quiet o gf354) ?_
  refine Path.join (m := 2588) (quiet o gf355) ?_
  refine Path.join (m := 2108) (quiet o gf271) ?_
  refine Path.join (m := 1628) (quiet o gf272) ?_
  refine Path.join (m := 1148) (quiet o gf273) ?_
  refine Path.join (m := 668) (quiet o gf274) ?_
  refine Path.join (m := 188) (quiet o gf275) ?_
  exact (quiet o gf276)

theorem case0RQ1RB : Answer (some (false,true,16),some (true,true,1)) (some 3) := by
  let o : Hole := (some (false,true,16),some (true,true,1))
  refine Path.close (b := f495) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 1) (cert o 2 f0 f494 rfl) ?_
  exact (quiet o gf494)

theorem case0RQ1RC : Answer (some (false,true,16),some (true,true,2)) (some 2954) := by
  let o : Hole := (some (false,true,16),some (true,true,2))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2952) (cert o 2 f0 f375 rfl) ?_
  refine Path.join (m := 2949) (quiet o gf375) ?_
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

theorem case0RQ1RG : Answer (some (false,true,16),some (true,true,6)) (some 8196) := by
  let o : Hole := (some (false,true,16),some (true,true,6))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8194) (cert o 2 f0 f248 rfl) ?_
  refine Path.join (m := 8071) (quiet o gf248) ?_
  refine Path.join (m := 7591) (quiet o gf111) ?_
  refine Path.join (m := 7111) (quiet o gf112) ?_
  refine Path.join (m := 6841) (quiet o gf113) ?_
  refine Path.join (m := 6838) (quiet o gf114) ?_
  refine Path.join (m := 6358) (quiet o gf115) ?_
  refine Path.join (m := 6168) (quiet o gf116) ?_
  refine Path.join (m := 6166) (cert o 2 f117 f254 rfl) ?_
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

theorem case0RQ1RP : Answer (some (false,true,16),some (true,true,15)) (some 8236) := by
  let o : Hole := (some (false,true,16),some (true,true,15))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8234) (cert o 2 f0 f496 rfl) ?_
  refine Path.join (m := 8232) (quiet o gf496) ?_
  refine Path.join (m := 8230) (quiet o gf487) ?_
  refine Path.join (m := 8228) (quiet o gf483) ?_
  refine Path.join (m := 8227) (cert o 1 f484 f497 rfl) ?_
  refine Path.join (m := 8225) (quiet o gf497) ?_
  refine Path.join (m := 8218) (quiet o gf488) ?_
  refine Path.join (m := 8214) (quiet o gf247) ?_
  refine Path.join (m := 8091) (quiet o gf248) ?_
  refine Path.join (m := 7611) (quiet o gf111) ?_
  refine Path.join (m := 7131) (quiet o gf112) ?_
  refine Path.join (m := 6861) (quiet o gf113) ?_
  refine Path.join (m := 6858) (quiet o gf114) ?_
  refine Path.join (m := 6378) (quiet o gf115) ?_
  refine Path.join (m := 6188) (quiet o gf116) ?_
  refine Path.join (m := 6186) (cert o 2 f117 f498 rfl) ?_
  refine Path.join (m := 6184) (quiet o gf498) ?_
  refine Path.join (m := 6180) (quiet o gf489) ?_
  refine Path.join (m := 6179) (cert o 1 f490 f499 rfl) ?_
  refine Path.join (m := 6177) (quiet o gf499) ?_
  refine Path.join (m := 6170) (quiet o gf491) ?_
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

theorem case1LCX (q : Slot) : Answer (some (true,false,2),q) (some 3) := by
  let o : Hole := (some (true,false,2),q)
  refine Path.close (b := f502) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2) (cert o 1 f0 f500 rfl) ?_
  refine Path.join (m := 1) (quiet o gf500) ?_
  exact (quiet o gf501)

theorem case1LEX (q : Slot) : Answer (some (true,false,4),q) (some 3488) := by
  let o : Hole := (some (true,false,4),q)
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3487) (cert o 1 f0 f503 rfl) ?_
  refine Path.join (m := 3486) (quiet o gf503) ?_
  refine Path.join (m := 3420) (quiet o gf204) ?_
  refine Path.join (m := 3418) (quiet o gf205) ?_
  refine Path.join (m := 3417) (quiet o gf24) ?_
  refine Path.join (m := 2937) (quiet o gf25) ?_
  refine Path.join (m := 2457) (quiet o gf26) ?_
  refine Path.join (m := 1977) (quiet o gf27) ?_
  refine Path.join (m := 1497) (quiet o gf28) ?_
  refine Path.join (m := 1017) (quiet o gf29) ?_
  refine Path.join (m := 643) (quiet o gf30) ?_
  refine Path.join (m := 642) (cert o 1 f31 f504 rfl) ?_
  refine Path.join (m := 641) (quiet o gf504) ?_
  refine Path.join (m := 349) (quiet o gf208) ?_
  refine Path.join (m := 348) (quiet o gf209) ?_
  refine Path.join (m := 346) (quiet o gf34) ?_
  refine Path.join (m := 31) (quiet o gf35) ?_
  refine Path.join (m := 27) (quiet o gf36) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case1LFX (q : Slot) : Answer (some (true,false,5),q) (some 3262) := by
  let o : Hole := (some (true,false,5),q)
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3261) (cert o 1 f0 f505 rfl) ?_
  refine Path.join (m := 3260) (quiet o gf505) ?_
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
  refine Path.join (m := 320) (cert o 1 f31 f508 rfl) ?_
  refine Path.join (m := 319) (quiet o gf508) ?_
  refine Path.join (m := 318) (quiet o gf509) ?_
  refine Path.join (m := 29) (quiet o gf510) ?_
  refine Path.join (m := 27) (quiet o gf511) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case1LGX (q : Slot) : Answer (some (true,false,6),q) (some 8854) := by
  let o : Hole := (some (true,false,6),q)
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8853) (cert o 1 f0 f211 rfl) ?_
  refine Path.join (m := 8852) (quiet o gf211) ?_
  refine Path.join (m := 8779) (quiet o gf212) ?_
  refine Path.join (m := 8776) (quiet o gf158) ?_
  refine Path.join (m := 8685) (quiet o gf159) ?_
  refine Path.join (m := 8205) (quiet o gf160) ?_
  refine Path.join (m := 7725) (quiet o gf161) ?_
  refine Path.join (m := 7388) (quiet o gf162) ?_
  refine Path.join (m := 7387) (cert o 1 f163 f214 rfl) ?_
  refine Path.join (m := 7386) (quiet o gf214) ?_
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
  refine Path.join (m := 3331) (cert o 1 f177 f218 rfl) ?_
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

theorem case1LKX (q : Slot) : Answer (some (true,false,10),q) (some 570) := by
  let o : Hole := (some (true,false,10),q)
  refine Path.close (b := f517) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 569) (cert o 1 f0 f512 rfl) ?_
  refine Path.join (m := 568) (quiet o gf512) ?_
  refine Path.join (m := 567) (quiet o gf513) ?_
  refine Path.join (m := 566) (quiet o gf514) ?_
  refine Path.join (m := 86) (quiet o gf515) ?_
  exact (quiet o gf516)

theorem case1LMX (q : Slot) : Answer (some (true,false,12),q) (some 3488) := by
  let o : Hole := (some (true,false,12),q)
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3487) (cert o 1 f0 f203 rfl) ?_
  refine Path.join (m := 3486) (quiet o gf203) ?_
  refine Path.join (m := 3420) (quiet o gf204) ?_
  refine Path.join (m := 3418) (quiet o gf205) ?_
  refine Path.join (m := 3417) (quiet o gf24) ?_
  refine Path.join (m := 2937) (quiet o gf25) ?_
  refine Path.join (m := 2457) (quiet o gf26) ?_
  refine Path.join (m := 1977) (quiet o gf27) ?_
  refine Path.join (m := 1497) (quiet o gf28) ?_
  refine Path.join (m := 1017) (quiet o gf29) ?_
  refine Path.join (m := 643) (quiet o gf30) ?_
  refine Path.join (m := 642) (cert o 1 f31 f207 rfl) ?_
  refine Path.join (m := 641) (quiet o gf207) ?_
  refine Path.join (m := 349) (quiet o gf208) ?_
  refine Path.join (m := 348) (quiet o gf209) ?_
  refine Path.join (m := 346) (quiet o gf34) ?_
  refine Path.join (m := 31) (quiet o gf35) ?_
  refine Path.join (m := 27) (quiet o gf36) ?_
  refine Path.join (m := 26) (quiet o gf37) ?_
  exact (quiet o gf38)

theorem case1LNX (q : Slot) : Answer (some (true,false,13),q) (some 3588) := by
  let o : Hole := (some (true,false,13),q)
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3587) (cert o 1 f0 f518 rfl) ?_
  refine Path.join (m := 3586) (quiet o gf518) ?_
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
  refine Path.join (m := 646) (cert o 1 f31 f519 rfl) ?_
  refine Path.join (m := 645) (quiet o gf519) ?_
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

theorem case1LOH : Answer (some (true,false,14),none) (some 3) := by
  let o : Hole := (some (true,false,14),none)
  refine Path.close (b := f521) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2) (cert o 1 f0 f520 rfl) ?_
  exact (quiet o gf520)

theorem case1LO0LB : Answer (some (true,false,14),some (false,false,1)) (some 3592) := by
  let o : Hole := (some (true,false,14),some (false,false,1))
  refine Path.close (b := f39) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3591) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 3589) (quiet o gf520) ?_
  refine Path.join (m := 3588) (cert o 1 f521 f284 rfl) ?_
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
  refine Path.join (m := 648) (cert o 1 f31 f522 rfl) ?_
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

theorem case1LO0LC : Answer (some (true,false,14),some (false,false,2)) (some 7146) := by
  let o : Hole := (some (true,false,14),some (false,false,2))
  refine Path.close (b := f322) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 7145) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 7143) (quiet o gf520) ?_
  refine Path.join (m := 7142) (cert o 1 f521 f524 rfl) ?_
  refine Path.join (m := 7141) (quiet o gf524) ?_
  refine Path.join (m := 7140) (quiet o gf300) ?_
  refine Path.join (m := 6979) (quiet o gf301) ?_
  refine Path.join (m := 6829) (quiet o gf302) ?_
  refine Path.join (m := 6828) (cert o 1 f303 f525 rfl) ?_
  refine Path.join (m := 6826) (quiet o gf525) ?_
  refine Path.join (m := 6825) (cert o 1 f526 f527 rfl) ?_
  refine Path.join (m := 6824) (quiet o gf527) ?_
  refine Path.join (m := 6823) (quiet o gf304) ?_
  refine Path.join (m := 6343) (quiet o gf305) ?_
  refine Path.join (m := 5863) (quiet o gf306) ?_
  refine Path.join (m := 5383) (quiet o gf307) ?_
  refine Path.join (m := 4903) (quiet o gf308) ?_
  refine Path.join (m := 4423) (quiet o gf309) ?_
  refine Path.join (m := 3943) (quiet o gf310) ?_
  refine Path.join (m := 3463) (quiet o gf311) ?_
  refine Path.join (m := 2983) (quiet o gf312) ?_
  refine Path.join (m := 2503) (quiet o gf313) ?_
  refine Path.join (m := 2023) (quiet o gf314) ?_
  refine Path.join (m := 1543) (quiet o gf315) ?_
  refine Path.join (m := 1063) (quiet o gf316) ?_
  refine Path.join (m := 618) (quiet o gf317) ?_
  refine Path.join (m := 617) (cert o 1 f318 f528 rfl) ?_
  refine Path.join (m := 615) (quiet o gf528) ?_
  refine Path.join (m := 614) (cert o 1 f529 f530 rfl) ?_
  refine Path.join (m := 613) (quiet o gf530) ?_
  refine Path.join (m := 612) (quiet o gf319) ?_
  refine Path.join (m := 132) (quiet o gf320) ?_
  exact (quiet o gf321)

theorem case1LO0LE : Answer (some (true,false,14),some (false,false,4)) (some 4) := by
  let o : Hole := (some (true,false,14),some (false,false,4))
  refine Path.close (b := f531) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 3) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 1) (quiet o gf520) ?_
  exact (cert o 1 f521 f531 rfl)

theorem case1LO0LF : Answer (some (true,false,14),some (false,false,5)) (some 8608) := by
  let o : Hole := (some (true,false,14),some (false,false,5))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8607) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 8605) (quiet o gf520) ?_
  refine Path.join (m := 8604) (cert o 1 f521 f532 rfl) ?_
  refine Path.join (m := 8603) (quiet o gf532) ?_
  refine Path.join (m := 8602) (quiet o gf326) ?_
  refine Path.join (m := 8601) (quiet o gf327) ?_
  refine Path.join (m := 8525) (quiet o gf328) ?_
  refine Path.join (m := 8524) (quiet o gf229) ?_
  refine Path.join (m := 8433) (quiet o gf159) ?_
  refine Path.join (m := 7953) (quiet o gf160) ?_
  refine Path.join (m := 7473) (quiet o gf161) ?_
  refine Path.join (m := 7136) (quiet o gf162) ?_
  refine Path.join (m := 7135) (cert o 1 f163 f533 rfl) ?_
  refine Path.join (m := 7133) (quiet o gf533) ?_
  refine Path.join (m := 7132) (cert o 1 f534 f535 rfl) ?_
  refine Path.join (m := 7131) (quiet o gf535) ?_
  refine Path.join (m := 7130) (quiet o gf329) ?_
  refine Path.join (m := 7129) (quiet o gf330) ?_
  refine Path.join (m := 6900) (quiet o gf331) ?_
  refine Path.join (m := 6420) (quiet o gf169) ?_
  refine Path.join (m := 5940) (quiet o gf170) ?_
  refine Path.join (m := 5460) (quiet o gf171) ?_
  refine Path.join (m := 4980) (quiet o gf172) ?_
  refine Path.join (m := 4500) (quiet o gf173) ?_
  refine Path.join (m := 4020) (quiet o gf174) ?_
  refine Path.join (m := 3540) (quiet o gf175) ?_
  refine Path.join (m := 3338) (quiet o gf176) ?_
  refine Path.join (m := 3337) (cert o 1 f177 f536 rfl) ?_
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

theorem case1LO0LM : Answer (some (true,false,14),some (false,false,12)) (some 6) := by
  let o : Hole := (some (true,false,14),some (false,false,12))
  refine Path.close (b := f531) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 5) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 3) (quiet o gf520) ?_
  refine Path.join (m := 2) (cert o 1 f521 f539 rfl) ?_
  refine Path.join (m := 1) (quiet o gf539) ?_
  exact (quiet o gf540)

theorem case1LO0LN : Answer (some (true,false,14),some (false,false,13)) (some 8878) := by
  let o : Hole := (some (true,false,14),some (false,false,13))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8877) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 8875) (quiet o gf520) ?_
  refine Path.join (m := 8874) (cert o 1 f521 f541 rfl) ?_
  refine Path.join (m := 8873) (quiet o gf541) ?_
  refine Path.join (m := 8872) (quiet o gf347) ?_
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
  refine Path.join (m := 7400) (cert o 1 f534 f542 rfl) ?_
  refine Path.join (m := 7399) (quiet o gf542) ?_
  refine Path.join (m := 7398) (quiet o gf349) ?_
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

theorem case1LO0LQ : Answer (some (true,false,14),some (false,false,16)) (some 8884) := by
  let o : Hole := (some (true,false,14),some (false,false,16))
  refine Path.close (b := f190) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 8883) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 8881) (quiet o gf520) ?_
  refine Path.join (m := 8880) (cert o 1 f521 f544 rfl) ?_
  refine Path.join (m := 8879) (quiet o gf544) ?_
  refine Path.join (m := 8878) (quiet o gf545) ?_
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
  refine Path.join (m := 7407) (cert o 1 f163 f533 rfl) ?_
  refine Path.join (m := 7405) (quiet o gf533) ?_
  refine Path.join (m := 7404) (cert o 1 f534 f547 rfl) ?_
  refine Path.join (m := 7403) (quiet o gf547) ?_
  refine Path.join (m := 7402) (quiet o gf548) ?_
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
  refine Path.join (m := 3341) (cert o 1 f177 f536 rfl) ?_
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

theorem case1LO0RC : Answer (some (true,false,14),some (false,true,2)) (some 6) := by
  let o : Hole := (some (true,false,14),some (false,true,2))
  refine Path.close (b := f554) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 5) (cert o 1 f0 f520 rfl) ?_
  refine Path.join (m := 3) (quiet o gf520) ?_
  refine Path.join (m := 2) (cert o 1 f521 f553 rfl) ?_
  exact (quiet o gf553)

theorem case1LO0RE : Answer (some (true,false,14),some (false,true,4)) (some 2990) := by
  let o : Hole := (some (true,false,14),some (false,true,4))
  refine Path.close (b := f343) ?_ rfl rfl rfl
  rw [←firstView]
  refine Path.join (m := 2989) (cert o 1 f0 f520 rfl) ?_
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
end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.case1LO0RE
