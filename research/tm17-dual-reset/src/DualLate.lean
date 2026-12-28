import DualHalt
import DualPath
-- Generated certificates. All transitions are checked by the kernel.
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 12000000
namespace TM17.Dual.Reset

theorem counted (e t n : ℕ) (l r : Bits) (h : sweepCost e t=n) :
    Go (table idle) n (counter 0 e 1 t l r)
      (counter (t%(e+1)) (e-t%(e+1)) (t+1) 0 l r) := by
  have a := count idle e t 0 l r
  rwa [Nat.zero_add,h] at a

private def x0 : Tape 17 := R 9 (zero 2 (one 6 (zero 1 (one 8 (zero 8 []))))) (zero 53 [])
private def x2 : Tape 17 := R 6 (zero 4 (one 6 (zero 1 (one 8 (zero 8 []))))) (zero 51 [])
private def x205 : Tape 17 := R 8 (one 5 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 3 (zero 50 []))))
private theorem g2 : Go (table idle) 203 x2 x205 := by
  unfold Go
  decide +kernel
private def x309 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 7 (zero 1 (one 1 (zero 1 (one 2 (zero 49 [])))))))
private theorem g205 : Go (table idle) 104 x205 x309 :=
  counted 3 6 104 (one 8 (zero 8 [])) (zero 48 []) (by decide +kernel)
private def x328 : Tape 17 := R 8 (one 6 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 2 (zero 50 []))))
private theorem g309 : Go (table idle) 19 x309 x328 := by
  unfold Go
  decide +kernel
private def x451 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 8 (zero 1 (one 1 (zero 1 (one 1 (zero 49 [])))))))
private theorem g328 : Go (table idle) 123 x328 x451 :=
  counted 2 7 123 (one 8 (zero 8 [])) (zero 48 []) (by decide +kernel)
private def x469 : Tape 17 := R 8 (one 7 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 1 (zero 50 []))))
private theorem g451 : Go (table idle) 18 x451 x469 := by
  unfold Go
  decide +kernel
private def x613 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 9 (zero 1 (one 1 (zero 50 [])))))
private theorem g469 : Go (table idle) 144 x469 x613 :=
  counted 1 8 144 (one 8 (zero 8 [])) (zero 48 []) (by decide +kernel)
private def x630 : Tape 17 := R 8 (one 8 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 51 []))
private theorem g613 : Go (table idle) 17 x613 x630 := by
  unfold Go
  decide +kernel
private def x801 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 10 (zero 51 [])))
private theorem g630 : Go (table idle) 171 x630 x801 :=
  counted 0 9 171 (one 8 (zero 8 [])) (zero 48 []) (by decide +kernel)
private def x816 : Tape 17 := R 9 (zero 2 (one 12 (zero 1 (one 8 (zero 8 []))))) (zero 47 [])
private theorem g801 : Go (table idle) 15 x801 x816 := by
  unfold Go
  decide +kernel
private def x818 : Tape 17 := R 6 (zero 4 (one 12 (zero 1 (one 8 (zero 8 []))))) (zero 45 [])
private def x825 : Tape 17 := R 8 (one 9 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 5 (zero 44 []))))
private theorem g818 : Go (table idle) 7 x818 x825 := by
  unfold Go
  decide +kernel
private def x1057 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 11 (zero 1 (one 1 (zero 1 (one 4 (zero 43 [])))))))
private theorem g825 : Go (table idle) 232 x825 x1057 :=
  counted 5 10 232 (one 8 (zero 8 [])) (zero 42 []) (by decide +kernel)
private def x1084 : Tape 17 := R 8 (one 10 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 4 (zero 44 []))))
private theorem g1057 : Go (table idle) 27 x1057 x1084 := by
  unfold Go
  decide +kernel
private def x1343 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 12 (zero 1 (one 3 (zero 1 (one 1 (zero 43 [])))))))
private theorem g1084 : Go (table idle) 259 x1084 x1343 :=
  counted 4 11 259 (one 8 (zero 8 [])) (zero 42 []) (by decide +kernel)
private def x1369 : Tape 17 := R 8 (one 11 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 3 (zero 44 []))))
private theorem g1343 : Go (table idle) 26 x1343 x1369 := by
  unfold Go
  decide +kernel
private def x1651 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 13 (zero 1 (one 3 (zero 44 [])))))
private theorem g1369 : Go (table idle) 282 x1369 x1651 :=
  counted 3 12 282 (one 8 (zero 8 [])) (zero 42 []) (by decide +kernel)
private def x1676 : Tape 17 := R 8 (one 12 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 2 (zero 44 []))))
private theorem g1651 : Go (table idle) 25 x1651 x1676 := by
  unfold Go
  decide +kernel
private def x1983 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 14 (zero 1 (one 1 (zero 1 (one 1 (zero 43 [])))))))
private theorem g1676 : Go (table idle) 307 x1676 x1983 :=
  counted 2 13 307 (one 8 (zero 8 [])) (zero 42 []) (by decide +kernel)
private def x2007 : Tape 17 := R 8 (one 13 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 1 (zero 44 []))))
private theorem g1983 : Go (table idle) 24 x1983 x2007 := by
  unfold Go
  decide +kernel
private def x2343 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 15 (zero 1 (one 1 (zero 44 [])))))
private theorem g2007 : Go (table idle) 336 x2007 x2343 :=
  counted 1 14 336 (one 8 (zero 8 [])) (zero 42 []) (by decide +kernel)
private def x2366 : Tape 17 := R 8 (one 14 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 45 []))
private theorem g2343 : Go (table idle) 23 x2343 x2366 := by
  unfold Go
  decide +kernel
private def x2741 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 16 (zero 45 [])))
private theorem g2366 : Go (table idle) 375 x2366 x2741 :=
  counted 0 15 375 (one 8 (zero 8 [])) (zero 42 []) (by decide +kernel)
private def x2762 : Tape 17 := R 9 (zero 2 (one 18 (zero 1 (one 8 (zero 8 []))))) (zero 41 [])
private theorem g2741 : Go (table idle) 21 x2741 x2762 := by
  unfold Go
  decide +kernel
private def x2764 : Tape 17 := R 6 (zero 4 (one 18 (zero 1 (one 8 (zero 8 []))))) (zero 39 [])
private def x2771 : Tape 17 := R 8 (one 15 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 5 (zero 38 []))))
private theorem g2764 : Go (table idle) 7 x2764 x2771 := by
  unfold Go
  decide +kernel
private def x3239 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 17 (zero 1 (one 1 (zero 1 (one 4 (zero 37 [])))))))
private theorem g2771 : Go (table idle) 468 x2771 x3239 :=
  counted 5 16 468 (one 8 (zero 8 [])) (zero 36 []) (by decide +kernel)
private def x3272 : Tape 17 := R 8 (one 16 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 4 (zero 38 []))))
private theorem g3239 : Go (table idle) 33 x3239 x3272 := by
  unfold Go
  decide +kernel
private def x3773 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 18 (zero 1 (one 2 (zero 1 (one 2 (zero 37 [])))))))
private theorem g3272 : Go (table idle) 501 x3272 x3773 :=
  counted 4 17 501 (one 8 (zero 8 [])) (zero 36 []) (by decide +kernel)
private def x3805 : Tape 17 := R 8 (one 17 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 3 (zero 38 []))))
private theorem g3773 : Go (table idle) 32 x3773 x3805 := by
  unfold Go
  decide +kernel
private def x4335 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 19 (zero 1 (one 1 (zero 1 (one 2 (zero 37 [])))))))
private theorem g3805 : Go (table idle) 530 x3805 x4335 :=
  counted 3 18 530 (one 8 (zero 8 [])) (zero 36 []) (by decide +kernel)
private def x4366 : Tape 17 := R 8 (one 18 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 2 (zero 38 []))))
private theorem g4335 : Go (table idle) 31 x4335 x4366 := by
  unfold Go
  decide +kernel
private def x4929 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 20 (zero 1 (one 1 (zero 1 (one 1 (zero 37 [])))))))
private theorem g4366 : Go (table idle) 563 x4366 x4929 :=
  counted 2 19 563 (one 8 (zero 8 [])) (zero 36 []) (by decide +kernel)
private def x4959 : Tape 17 := R 8 (one 19 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 1 (zero 38 []))))
private theorem g4929 : Go (table idle) 30 x4929 x4959 := by
  unfold Go
  decide +kernel
private def x5559 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 21 (zero 1 (one 1 (zero 38 [])))))
private theorem g4959 : Go (table idle) 600 x4959 x5559 :=
  counted 1 20 600 (one 8 (zero 8 [])) (zero 36 []) (by decide +kernel)

private theorem h0 : Path (some (false,true,16),some (false,true,6)) 5559 (view x0) (view x5559) := by
  let o : Hole := (some (false,true,16),some (false,true,6))
  refine Path.join (m := 5557) (cert o 2 x0 x2 rfl) ?_
  refine Path.join (m := 5354) (quiet o g2) ?_
  refine Path.join (m := 5250) (quiet o g205) ?_
  refine Path.join (m := 5231) (quiet o g309) ?_
  refine Path.join (m := 5108) (quiet o g328) ?_
  refine Path.join (m := 5090) (quiet o g451) ?_
  refine Path.join (m := 4946) (quiet o g469) ?_
  refine Path.join (m := 4929) (quiet o g613) ?_
  refine Path.join (m := 4758) (quiet o g630) ?_
  refine Path.join (m := 4743) (quiet o g801) ?_
  refine Path.join (m := 4741) (cert o 2 x816 x818 rfl) ?_
  refine Path.join (m := 4734) (quiet o g818) ?_
  refine Path.join (m := 4502) (quiet o g825) ?_
  refine Path.join (m := 4475) (quiet o g1057) ?_
  refine Path.join (m := 4216) (quiet o g1084) ?_
  refine Path.join (m := 4190) (quiet o g1343) ?_
  refine Path.join (m := 3908) (quiet o g1369) ?_
  refine Path.join (m := 3883) (quiet o g1651) ?_
  refine Path.join (m := 3576) (quiet o g1676) ?_
  refine Path.join (m := 3552) (quiet o g1983) ?_
  refine Path.join (m := 3216) (quiet o g2007) ?_
  refine Path.join (m := 3193) (quiet o g2343) ?_
  refine Path.join (m := 2818) (quiet o g2366) ?_
  refine Path.join (m := 2797) (quiet o g2741) ?_
  refine Path.join (m := 2795) (cert o 2 x2762 x2764 rfl) ?_
  refine Path.join (m := 2788) (quiet o g2764) ?_
  refine Path.join (m := 2320) (quiet o g2771) ?_
  refine Path.join (m := 2287) (quiet o g3239) ?_
  refine Path.join (m := 1786) (quiet o g3272) ?_
  refine Path.join (m := 1754) (quiet o g3773) ?_
  refine Path.join (m := 1224) (quiet o g3805) ?_
  refine Path.join (m := 1193) (quiet o g4335) ?_
  refine Path.join (m := 630) (quiet o g4366) ?_
  refine Path.join (m := 600) (quiet o g4929) ?_
  exact (quiet o g4959)

private def x5588 : Tape 17 := R 8 (one 20 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 39 []))
private theorem g5559 : Go (table idle) 29 x5559 x5588 := by
  unfold Go
  decide +kernel
private def x6239 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 22 (zero 39 [])))
private theorem g5588 : Go (table idle) 651 x5588 x6239 :=
  counted 0 21 651 (one 8 (zero 8 [])) (zero 36 []) (by decide +kernel)
private def x6266 : Tape 17 := R 9 (zero 2 (one 24 (zero 1 (one 8 (zero 8 []))))) (zero 35 [])
private theorem g6239 : Go (table idle) 27 x6239 x6266 := by
  unfold Go
  decide +kernel
private def x6268 : Tape 17 := R 6 (zero 4 (one 24 (zero 1 (one 8 (zero 8 []))))) (zero 33 [])
private def x6275 : Tape 17 := R 8 (one 21 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 5 (zero 32 []))))
private theorem g6268 : Go (table idle) 7 x6268 x6275 := by
  unfold Go
  decide +kernel
private def x7051 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 23 (zero 1 (one 1 (zero 1 (one 4 (zero 31 [])))))))
private theorem g6275 : Go (table idle) 776 x6275 x7051 :=
  counted 5 22 776 (one 8 (zero 8 [])) (zero 30 []) (by decide +kernel)
private def x7090 : Tape 17 := R 8 (one 22 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 4 (zero 32 []))))
private theorem g7051 : Go (table idle) 39 x7051 x7090 := by
  unfold Go
  decide +kernel
private def x7903 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 24 (zero 1 (one 1 (zero 1 (one 3 (zero 31 [])))))))
private theorem g7090 : Go (table idle) 813 x7090 x7903 :=
  counted 4 23 813 (one 8 (zero 8 [])) (zero 30 []) (by decide +kernel)
private def x7941 : Tape 17 := R 8 (one 23 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 3 (zero 32 []))))
private theorem g7903 : Go (table idle) 38 x7903 x7941 := by
  unfold Go
  decide +kernel
private def x8793 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 25 (zero 1 (one 3 (zero 32 [])))))
private theorem g7941 : Go (table idle) 852 x7941 x8793 :=
  counted 3 24 852 (one 8 (zero 8 [])) (zero 30 []) (by decide +kernel)
private def x8830 : Tape 17 := R 8 (one 24 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 2 (zero 32 []))))
private theorem g8793 : Go (table idle) 37 x8793 x8830 := by
  unfold Go
  decide +kernel
private def x9721 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 26 (zero 1 (one 1 (zero 1 (one 1 (zero 31 [])))))))
private theorem g8830 : Go (table idle) 891 x8830 x9721 :=
  counted 2 25 891 (one 8 (zero 8 [])) (zero 30 []) (by decide +kernel)
private def x9757 : Tape 17 := R 8 (one 25 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 1 (zero 32 []))))
private theorem g9721 : Go (table idle) 36 x9721 x9757 := by
  unfold Go
  decide +kernel
private def x10693 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 27 (zero 1 (one 1 (zero 32 [])))))
private theorem g9757 : Go (table idle) 936 x9757 x10693 :=
  counted 1 26 936 (one 8 (zero 8 [])) (zero 30 []) (by decide +kernel)
private def x10728 : Tape 17 := R 8 (one 26 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 33 []))
private theorem g10693 : Go (table idle) 35 x10693 x10728 := by
  unfold Go
  decide +kernel
private def x11727 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 28 (zero 33 [])))
private theorem g10728 : Go (table idle) 999 x10728 x11727 :=
  counted 0 27 999 (one 8 (zero 8 [])) (zero 30 []) (by decide +kernel)
private def x11760 : Tape 17 := R 9 (zero 2 (one 30 (zero 1 (one 8 (zero 8 []))))) (zero 29 [])
private theorem g11727 : Go (table idle) 33 x11727 x11760 := by
  unfold Go
  decide +kernel
private def x11762 : Tape 17 := R 6 (zero 4 (one 30 (zero 1 (one 8 (zero 8 []))))) (zero 27 [])
private def x11769 : Tape 17 := R 8 (one 27 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 5 (zero 26 []))))
private theorem g11762 : Go (table idle) 7 x11762 x11769 := by
  unfold Go
  decide +kernel
private def x12925 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 29 (zero 1 (one 1 (zero 1 (one 4 (zero 25 [])))))))
private theorem g11769 : Go (table idle) 1156 x11769 x12925 :=
  counted 5 28 1156 (one 8 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x12970 : Tape 17 := R 8 (one 28 (zero 1 (one 8 (zero 8 [])))) (one 2 (zero 1 (one 4 (zero 26 []))))
private theorem g12925 : Go (table idle) 45 x12925 x12970 := by
  unfold Go
  decide +kernel
private def x14165 : Tape 17 := R 8 (one 8 (zero 8 [])) (zero 1 (one 30 (zero 2 (one 4 (zero 25 [])))))
private theorem g12970 : Go (table idle) 1195 x12970 x14165 :=
  counted 4 29 1195 (one 8 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x14485 : Tape 17 := R 1 (zero 11 (one 2 (zero 1 (one 6 (zero 8 []))))) (one 25 (zero 25 []))
private theorem g14165 : Go (table idle) 320 x14165 x14485 := by
  unfold Go
  decide +kernel
private def x14777 : Tape 17 := R 8 (one 1 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 33 (zero 26 []))))
private theorem g14485 : Go (table idle) 292 x14485 x14777 := by
  unfold Go
  decide +kernel
private def x14923 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 3 (zero 1 (one 31 (zero 1 (one 2 (zero 25 [])))))))
private theorem g14777 : Go (table idle) 146 x14777 x14923 :=
  counted 33 2 146 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x14998 : Tape 17 := R 8 (one 2 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 32 (zero 26 []))))
private theorem g14923 : Go (table idle) 75 x14923 x14998 := by
  unfold Go
  decide +kernel
private def x15211 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 4 (zero 1 (one 29 (zero 1 (one 3 (zero 25 [])))))))
private theorem g14998 : Go (table idle) 213 x14998 x15211 :=
  counted 32 3 213 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x15285 : Tape 17 := R 8 (one 3 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 31 (zero 26 []))))
private theorem g15211 : Go (table idle) 74 x15211 x15285 := by
  unfold Go
  decide +kernel
private def x15561 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 5 (zero 1 (one 27 (zero 1 (one 4 (zero 25 [])))))))
private theorem g15285 : Go (table idle) 276 x15285 x15561 :=
  counted 31 4 276 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x15634 : Tape 17 := R 8 (one 4 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 30 (zero 26 []))))
private theorem g15561 : Go (table idle) 73 x15561 x15634 := by
  unfold Go
  decide +kernel
private def x15969 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 6 (zero 1 (one 25 (zero 1 (one 5 (zero 25 [])))))))
private theorem g15634 : Go (table idle) 335 x15634 x15969 :=
  counted 30 5 335 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x16041 : Tape 17 := R 8 (one 5 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 29 (zero 26 []))))
private theorem g15969 : Go (table idle) 72 x15969 x16041 := by
  unfold Go
  decide +kernel
private def x16431 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 7 (zero 1 (one 23 (zero 1 (one 6 (zero 25 [])))))))
private theorem g16041 : Go (table idle) 390 x16041 x16431 :=
  counted 29 6 390 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x16502 : Tape 17 := R 8 (one 6 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 28 (zero 26 []))))
private theorem g16431 : Go (table idle) 71 x16431 x16502 := by
  unfold Go
  decide +kernel
private def x16943 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 8 (zero 1 (one 21 (zero 1 (one 7 (zero 25 [])))))))
private theorem g16502 : Go (table idle) 441 x16502 x16943 :=
  counted 28 7 441 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)

private theorem h5559 : Path (some (false,true,16),some (false,true,6)) 11384 (view x5559) (view x16943) := by
  let o : Hole := (some (false,true,16),some (false,true,6))
  refine Path.join (m := 11355) (quiet o g5559) ?_
  refine Path.join (m := 10704) (quiet o g5588) ?_
  refine Path.join (m := 10677) (quiet o g6239) ?_
  refine Path.join (m := 10675) (cert o 2 x6266 x6268 rfl) ?_
  refine Path.join (m := 10668) (quiet o g6268) ?_
  refine Path.join (m := 9892) (quiet o g6275) ?_
  refine Path.join (m := 9853) (quiet o g7051) ?_
  refine Path.join (m := 9040) (quiet o g7090) ?_
  refine Path.join (m := 9002) (quiet o g7903) ?_
  refine Path.join (m := 8150) (quiet o g7941) ?_
  refine Path.join (m := 8113) (quiet o g8793) ?_
  refine Path.join (m := 7222) (quiet o g8830) ?_
  refine Path.join (m := 7186) (quiet o g9721) ?_
  refine Path.join (m := 6250) (quiet o g9757) ?_
  refine Path.join (m := 6215) (quiet o g10693) ?_
  refine Path.join (m := 5216) (quiet o g10728) ?_
  refine Path.join (m := 5183) (quiet o g11727) ?_
  refine Path.join (m := 5181) (cert o 2 x11760 x11762 rfl) ?_
  refine Path.join (m := 5174) (quiet o g11762) ?_
  refine Path.join (m := 4018) (quiet o g11769) ?_
  refine Path.join (m := 3973) (quiet o g12925) ?_
  refine Path.join (m := 2778) (quiet o g12970) ?_
  refine Path.join (m := 2458) (quiet o g14165) ?_
  refine Path.join (m := 2166) (quiet o g14485) ?_
  refine Path.join (m := 2020) (quiet o g14777) ?_
  refine Path.join (m := 1945) (quiet o g14923) ?_
  refine Path.join (m := 1732) (quiet o g14998) ?_
  refine Path.join (m := 1658) (quiet o g15211) ?_
  refine Path.join (m := 1382) (quiet o g15285) ?_
  refine Path.join (m := 1309) (quiet o g15561) ?_
  refine Path.join (m := 974) (quiet o g15634) ?_
  refine Path.join (m := 902) (quiet o g15969) ?_
  refine Path.join (m := 512) (quiet o g16041) ?_
  refine Path.join (m := 441) (quiet o g16431) ?_
  exact (quiet o g16502)

private def x17013 : Tape 17 := R 8 (one 7 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 27 (zero 26 []))))
private theorem g16943 : Go (table idle) 70 x16943 x17013 := by
  unfold Go
  decide +kernel
private def x17501 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 9 (zero 1 (one 19 (zero 1 (one 8 (zero 25 [])))))))
private theorem g17013 : Go (table idle) 488 x17013 x17501 :=
  counted 27 8 488 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x17570 : Tape 17 := R 8 (one 8 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 26 (zero 26 []))))
private theorem g17501 : Go (table idle) 69 x17501 x17570 := by
  unfold Go
  decide +kernel
private def x18101 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 10 (zero 1 (one 17 (zero 1 (one 9 (zero 25 [])))))))
private theorem g17570 : Go (table idle) 531 x17570 x18101 :=
  counted 26 9 531 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x18169 : Tape 17 := R 8 (one 9 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 25 (zero 26 []))))
private theorem g18101 : Go (table idle) 68 x18101 x18169 := by
  unfold Go
  decide +kernel
private def x18739 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 11 (zero 1 (one 15 (zero 1 (one 10 (zero 25 [])))))))
private theorem g18169 : Go (table idle) 570 x18169 x18739 :=
  counted 25 10 570 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x18806 : Tape 17 := R 8 (one 10 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 24 (zero 26 []))))
private theorem g18739 : Go (table idle) 67 x18739 x18806 := by
  unfold Go
  decide +kernel
private def x19411 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 12 (zero 1 (one 13 (zero 1 (one 11 (zero 25 [])))))))
private theorem g18806 : Go (table idle) 605 x18806 x19411 :=
  counted 24 11 605 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x19477 : Tape 17 := R 8 (one 11 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 23 (zero 26 []))))
private theorem g19411 : Go (table idle) 66 x19411 x19477 := by
  unfold Go
  decide +kernel
private def x20113 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 13 (zero 1 (one 11 (zero 1 (one 12 (zero 25 [])))))))
private theorem g19477 : Go (table idle) 636 x19477 x20113 :=
  counted 23 12 636 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x20178 : Tape 17 := R 8 (one 12 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 22 (zero 26 []))))
private theorem g20113 : Go (table idle) 65 x20113 x20178 := by
  unfold Go
  decide +kernel
private def x20841 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 14 (zero 1 (one 9 (zero 1 (one 13 (zero 25 [])))))))
private theorem g20178 : Go (table idle) 663 x20178 x20841 :=
  counted 22 13 663 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x20905 : Tape 17 := R 8 (one 13 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 21 (zero 26 []))))
private theorem g20841 : Go (table idle) 64 x20841 x20905 := by
  unfold Go
  decide +kernel
private def x21591 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 15 (zero 1 (one 7 (zero 1 (one 14 (zero 25 [])))))))
private theorem g20905 : Go (table idle) 686 x20905 x21591 :=
  counted 21 14 686 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x21654 : Tape 17 := R 8 (one 14 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 20 (zero 26 []))))
private theorem g21591 : Go (table idle) 63 x21591 x21654 := by
  unfold Go
  decide +kernel
private def x22359 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 16 (zero 1 (one 5 (zero 1 (one 15 (zero 25 [])))))))
private theorem g21654 : Go (table idle) 705 x21654 x22359 :=
  counted 20 15 705 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x22421 : Tape 17 := R 8 (one 15 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 19 (zero 26 []))))
private theorem g22359 : Go (table idle) 62 x22359 x22421 := by
  unfold Go
  decide +kernel
private def x23141 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 17 (zero 1 (one 3 (zero 1 (one 16 (zero 25 [])))))))
private theorem g22421 : Go (table idle) 720 x22421 x23141 :=
  counted 19 16 720 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x23202 : Tape 17 := R 8 (one 16 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 18 (zero 26 []))))
private theorem g23141 : Go (table idle) 61 x23141 x23202 := by
  unfold Go
  decide +kernel
private def x23933 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 18 (zero 1 (one 1 (zero 1 (one 17 (zero 25 [])))))))
private theorem g23202 : Go (table idle) 731 x23202 x23933 :=
  counted 18 17 731 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x23993 : Tape 17 := R 8 (one 17 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 17 (zero 26 []))))
private theorem g23933 : Go (table idle) 60 x23933 x23993 := by
  unfold Go
  decide +kernel
private def x24769 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 19 (zero 1 (one 17 (zero 26 [])))))
private theorem g23993 : Go (table idle) 776 x23993 x24769 :=
  counted 17 18 776 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x24828 : Tape 17 := R 8 (one 18 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 16 (zero 26 []))))
private theorem g24769 : Go (table idle) 59 x24769 x24828 := by
  unfold Go
  decide +kernel
private def x25673 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 20 (zero 1 (one 14 (zero 1 (one 2 (zero 25 [])))))))
private theorem g24828 : Go (table idle) 845 x24828 x25673 :=
  counted 16 19 845 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x25731 : Tape 17 := R 8 (one 19 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 15 (zero 26 []))))
private theorem g25673 : Go (table idle) 58 x25673 x25731 := by
  unfold Go
  decide +kernel
private def x26633 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 21 (zero 1 (one 11 (zero 1 (one 4 (zero 25 [])))))))
private theorem g25731 : Go (table idle) 902 x25731 x26633 :=
  counted 15 20 902 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x26690 : Tape 17 := R 8 (one 20 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 14 (zero 26 []))))
private theorem g26633 : Go (table idle) 57 x26633 x26690 := by
  unfold Go
  decide +kernel
private def x27637 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 22 (zero 1 (one 8 (zero 1 (one 6 (zero 25 [])))))))
private theorem g26690 : Go (table idle) 947 x26690 x27637 :=
  counted 14 21 947 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x27693 : Tape 17 := R 8 (one 21 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 13 (zero 26 []))))
private theorem g27637 : Go (table idle) 56 x27637 x27693 := by
  unfold Go
  decide +kernel
private def x28673 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 23 (zero 1 (one 5 (zero 1 (one 8 (zero 25 [])))))))
private theorem g27693 : Go (table idle) 980 x27693 x28673 :=
  counted 13 22 980 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x28728 : Tape 17 := R 8 (one 22 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 12 (zero 26 []))))
private theorem g28673 : Go (table idle) 55 x28673 x28728 := by
  unfold Go
  decide +kernel
private def x29729 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 24 (zero 1 (one 2 (zero 1 (one 10 (zero 25 [])))))))
private theorem g28728 : Go (table idle) 1001 x28728 x29729 :=
  counted 12 23 1001 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x29783 : Tape 17 := R 8 (one 23 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 11 (zero 26 []))))
private theorem g29729 : Go (table idle) 54 x29729 x29783 := by
  unfold Go
  decide +kernel
private def x30819 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 25 (zero 1 (one 11 (zero 26 [])))))
private theorem g29783 : Go (table idle) 1036 x29783 x30819 :=
  counted 11 24 1036 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x30872 : Tape 17 := R 8 (one 24 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 10 (zero 26 []))))
private theorem g30819 : Go (table idle) 53 x30819 x30872 := by
  unfold Go
  decide +kernel

private theorem h16943 : Path (some (false,true,16),some (false,true,6)) 13929 (view x16943) (view x30872) := by
  let o : Hole := (some (false,true,16),some (false,true,6))
  refine Path.join (m := 13859) (quiet o g16943) ?_
  refine Path.join (m := 13371) (quiet o g17013) ?_
  refine Path.join (m := 13302) (quiet o g17501) ?_
  refine Path.join (m := 12771) (quiet o g17570) ?_
  refine Path.join (m := 12703) (quiet o g18101) ?_
  refine Path.join (m := 12133) (quiet o g18169) ?_
  refine Path.join (m := 12066) (quiet o g18739) ?_
  refine Path.join (m := 11461) (quiet o g18806) ?_
  refine Path.join (m := 11395) (quiet o g19411) ?_
  refine Path.join (m := 10759) (quiet o g19477) ?_
  refine Path.join (m := 10694) (quiet o g20113) ?_
  refine Path.join (m := 10031) (quiet o g20178) ?_
  refine Path.join (m := 9967) (quiet o g20841) ?_
  refine Path.join (m := 9281) (quiet o g20905) ?_
  refine Path.join (m := 9218) (quiet o g21591) ?_
  refine Path.join (m := 8513) (quiet o g21654) ?_
  refine Path.join (m := 8451) (quiet o g22359) ?_
  refine Path.join (m := 7731) (quiet o g22421) ?_
  refine Path.join (m := 7670) (quiet o g23141) ?_
  refine Path.join (m := 6939) (quiet o g23202) ?_
  refine Path.join (m := 6879) (quiet o g23933) ?_
  refine Path.join (m := 6103) (quiet o g23993) ?_
  refine Path.join (m := 6044) (quiet o g24769) ?_
  refine Path.join (m := 5199) (quiet o g24828) ?_
  refine Path.join (m := 5141) (quiet o g25673) ?_
  refine Path.join (m := 4239) (quiet o g25731) ?_
  refine Path.join (m := 4182) (quiet o g26633) ?_
  refine Path.join (m := 3235) (quiet o g26690) ?_
  refine Path.join (m := 3179) (quiet o g27637) ?_
  refine Path.join (m := 2199) (quiet o g27693) ?_
  refine Path.join (m := 2144) (quiet o g28673) ?_
  refine Path.join (m := 1143) (quiet o g28728) ?_
  refine Path.join (m := 1089) (quiet o g29729) ?_
  refine Path.join (m := 53) (quiet o g29783) ?_
  exact (quiet o g30819)

private def x31969 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 26 (zero 1 (one 7 (zero 1 (one 3 (zero 25 [])))))))
private theorem g30872 : Go (table idle) 1097 x30872 x31969 :=
  counted 10 25 1097 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x32021 : Tape 17 := R 8 (one 25 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 9 (zero 26 []))))
private theorem g31969 : Go (table idle) 52 x31969 x32021 := by
  unfold Go
  decide +kernel
private def x33155 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 27 (zero 1 (one 3 (zero 1 (one 6 (zero 25 [])))))))
private theorem g32021 : Go (table idle) 1134 x32021 x33155 :=
  counted 9 26 1134 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x33206 : Tape 17 := R 8 (one 26 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 8 (zero 26 []))))
private theorem g33155 : Go (table idle) 51 x33155 x33206 := by
  unfold Go
  decide +kernel
private def x34373 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 28 (zero 1 (one 8 (zero 26 [])))))
private theorem g33206 : Go (table idle) 1167 x33206 x34373 :=
  counted 8 27 1167 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x34423 : Tape 17 := R 8 (one 27 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 7 (zero 26 []))))
private theorem g34373 : Go (table idle) 50 x34373 x34423 := by
  unfold Go
  decide +kernel
private def x35641 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 29 (zero 1 (one 3 (zero 1 (one 4 (zero 25 [])))))))
private theorem g34423 : Go (table idle) 1218 x34423 x35641 :=
  counted 7 28 1218 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x35690 : Tape 17 := R 8 (one 28 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 6 (zero 26 []))))
private theorem g35641 : Go (table idle) 49 x35641 x35690 := by
  unfold Go
  decide +kernel
private def x36949 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 30 (zero 1 (one 5 (zero 1 (one 1 (zero 25 [])))))))
private theorem g35690 : Go (table idle) 1259 x35690 x36949 :=
  counted 6 29 1259 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x36997 : Tape 17 := R 8 (one 29 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 5 (zero 26 []))))
private theorem g36949 : Go (table idle) 48 x36949 x36997 := by
  unfold Go
  decide +kernel
private def x38297 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 31 (zero 1 (one 5 (zero 26 [])))))
private theorem g36997 : Go (table idle) 1300 x36997 x38297 :=
  counted 5 30 1300 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x38344 : Tape 17 := R 8 (one 30 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 4 (zero 26 []))))
private theorem g38297 : Go (table idle) 47 x38297 x38344 := by
  unfold Go
  decide +kernel
private def x39691 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 32 (zero 1 (one 3 (zero 1 (one 1 (zero 25 [])))))))
private theorem g38344 : Go (table idle) 1347 x38344 x39691 :=
  counted 4 31 1347 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x39737 : Tape 17 := R 8 (one 31 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 3 (zero 26 []))))
private theorem g39691 : Go (table idle) 46 x39691 x39737 := by
  unfold Go
  decide +kernel
private def x41129 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 33 (zero 1 (one 3 (zero 26 [])))))
private theorem g39737 : Go (table idle) 1392 x39737 x41129 :=
  counted 3 32 1392 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x41174 : Tape 17 := R 8 (one 32 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 2 (zero 26 []))))
private theorem g41129 : Go (table idle) 45 x41129 x41174 := by
  unfold Go
  decide +kernel
private def x42615 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 34 (zero 1 (one 2 (zero 26 [])))))
private theorem g41174 : Go (table idle) 1441 x41174 x42615 :=
  counted 2 33 1441 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x42659 : Tape 17 := R 8 (one 33 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 1 (zero 26 []))))
private theorem g42615 : Go (table idle) 44 x42615 x42659 := by
  unfold Go
  decide +kernel
private def x44155 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 35 (zero 1 (one 1 (zero 26 [])))))
private theorem g42659 : Go (table idle) 1496 x42659 x44155 :=
  counted 1 34 1496 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x44198 : Tape 17 := R 8 (one 34 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 27 []))
private theorem g44155 : Go (table idle) 43 x44155 x44198 := by
  unfold Go
  decide +kernel
private def x45773 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 36 (zero 27 [])))
private theorem g44198 : Go (table idle) 1575 x44198 x45773 :=
  counted 0 35 1575 (one 6 (zero 8 [])) (zero 24 []) (by decide +kernel)
private def x45814 : Tape 17 := R 9 (zero 2 (one 38 (zero 1 (one 6 (zero 8 []))))) (zero 23 [])
private theorem g45773 : Go (table idle) 41 x45773 x45814 := by
  unfold Go
  decide +kernel
private def x45816 : Tape 17 := R 6 (zero 4 (one 38 (zero 1 (one 6 (zero 8 []))))) (zero 21 [])
private def x45823 : Tape 17 := R 8 (one 35 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 5 (zero 20 []))))
private theorem g45816 : Go (table idle) 7 x45816 x45823 := by
  unfold Go
  decide +kernel
private def x47599 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 37 (zero 1 (one 5 (zero 20 [])))))
private theorem g45823 : Go (table idle) 1776 x45823 x47599 :=
  counted 5 36 1776 (one 6 (zero 8 [])) (zero 18 []) (by decide +kernel)
private def x47652 : Tape 17 := R 8 (one 36 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 4 (zero 20 []))))
private theorem g47599 : Go (table idle) 53 x47599 x47652 := by
  unfold Go
  decide +kernel
private def x49481 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 38 (zero 1 (one 2 (zero 1 (one 2 (zero 19 [])))))))
private theorem g47652 : Go (table idle) 1829 x47652 x49481 :=
  counted 4 37 1829 (one 6 (zero 8 [])) (zero 18 []) (by decide +kernel)
private def x49533 : Tape 17 := R 8 (one 37 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 3 (zero 20 []))))
private theorem g49481 : Go (table idle) 52 x49481 x49533 := by
  unfold Go
  decide +kernel
private def x51413 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 39 (zero 1 (one 1 (zero 1 (one 2 (zero 19 [])))))))
private theorem g49533 : Go (table idle) 1880 x49533 x51413 :=
  counted 3 38 1880 (one 6 (zero 8 [])) (zero 18 []) (by decide +kernel)
private def x51464 : Tape 17 := R 8 (one 38 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 2 (zero 20 []))))
private theorem g51413 : Go (table idle) 51 x51413 x51464 := by
  unfold Go
  decide +kernel
private def x53401 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 40 (zero 1 (one 2 (zero 20 [])))))
private theorem g51464 : Go (table idle) 1937 x51464 x53401 :=
  counted 2 39 1937 (one 6 (zero 8 [])) (zero 18 []) (by decide +kernel)
private def x53451 : Tape 17 := R 8 (one 39 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 1 (zero 20 []))))
private theorem g53401 : Go (table idle) 50 x53401 x53451 := by
  unfold Go
  decide +kernel
private def x55451 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 41 (zero 1 (one 1 (zero 20 [])))))
private theorem g53451 : Go (table idle) 2000 x53451 x55451 :=
  counted 1 40 2000 (one 6 (zero 8 [])) (zero 18 []) (by decide +kernel)
private def x55500 : Tape 17 := R 8 (one 40 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 21 []))
private theorem g55451 : Go (table idle) 49 x55451 x55500 := by
  unfold Go
  decide +kernel
private def x57591 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 42 (zero 21 [])))
private theorem g55500 : Go (table idle) 2091 x55500 x57591 :=
  counted 0 41 2091 (one 6 (zero 8 [])) (zero 18 []) (by decide +kernel)

private theorem h30872 : Path (some (false,true,16),some (false,true,6)) 26719 (view x30872) (view x57591) := by
  let o : Hole := (some (false,true,16),some (false,true,6))
  refine Path.join (m := 25622) (quiet o g30872) ?_
  refine Path.join (m := 25570) (quiet o g31969) ?_
  refine Path.join (m := 24436) (quiet o g32021) ?_
  refine Path.join (m := 24385) (quiet o g33155) ?_
  refine Path.join (m := 23218) (quiet o g33206) ?_
  refine Path.join (m := 23168) (quiet o g34373) ?_
  refine Path.join (m := 21950) (quiet o g34423) ?_
  refine Path.join (m := 21901) (quiet o g35641) ?_
  refine Path.join (m := 20642) (quiet o g35690) ?_
  refine Path.join (m := 20594) (quiet o g36949) ?_
  refine Path.join (m := 19294) (quiet o g36997) ?_
  refine Path.join (m := 19247) (quiet o g38297) ?_
  refine Path.join (m := 17900) (quiet o g38344) ?_
  refine Path.join (m := 17854) (quiet o g39691) ?_
  refine Path.join (m := 16462) (quiet o g39737) ?_
  refine Path.join (m := 16417) (quiet o g41129) ?_
  refine Path.join (m := 14976) (quiet o g41174) ?_
  refine Path.join (m := 14932) (quiet o g42615) ?_
  refine Path.join (m := 13436) (quiet o g42659) ?_
  refine Path.join (m := 13393) (quiet o g44155) ?_
  refine Path.join (m := 11818) (quiet o g44198) ?_
  refine Path.join (m := 11777) (quiet o g45773) ?_
  refine Path.join (m := 11775) (cert o 2 x45814 x45816 rfl) ?_
  refine Path.join (m := 11768) (quiet o g45816) ?_
  refine Path.join (m := 9992) (quiet o g45823) ?_
  refine Path.join (m := 9939) (quiet o g47599) ?_
  refine Path.join (m := 8110) (quiet o g47652) ?_
  refine Path.join (m := 8058) (quiet o g49481) ?_
  refine Path.join (m := 6178) (quiet o g49533) ?_
  refine Path.join (m := 6127) (quiet o g51413) ?_
  refine Path.join (m := 4190) (quiet o g51464) ?_
  refine Path.join (m := 4140) (quiet o g53401) ?_
  refine Path.join (m := 2140) (quiet o g53451) ?_
  refine Path.join (m := 2091) (quiet o g55451) ?_
  exact (quiet o g55500)

private def x57638 : Tape 17 := R 9 (zero 2 (one 44 (zero 1 (one 6 (zero 8 []))))) (zero 17 [])
private theorem g57591 : Go (table idle) 47 x57591 x57638 := by
  unfold Go
  decide +kernel
private def x57640 : Tape 17 := R 6 (zero 4 (one 44 (zero 1 (one 6 (zero 8 []))))) (zero 15 [])
private def x57647 : Tape 17 := R 8 (one 41 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 5 (zero 14 []))))
private theorem g57640 : Go (table idle) 7 x57640 x57647 := by
  unfold Go
  decide +kernel
private def x59971 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 43 (zero 1 (one 5 (zero 14 [])))))
private theorem g57647 : Go (table idle) 2324 x57647 x59971 :=
  counted 5 42 2324 (one 6 (zero 8 [])) (zero 12 []) (by decide +kernel)
private def x60030 : Tape 17 := R 8 (one 42 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 4 (zero 14 []))))
private theorem g59971 : Go (table idle) 59 x59971 x60030 := by
  unfold Go
  decide +kernel
private def x62411 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 44 (zero 1 (one 1 (zero 1 (one 3 (zero 13 [])))))))
private theorem g60030 : Go (table idle) 2381 x60030 x62411 :=
  counted 4 43 2381 (one 6 (zero 8 [])) (zero 12 []) (by decide +kernel)
private def x62469 : Tape 17 := R 8 (one 43 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 3 (zero 14 []))))
private theorem g62411 : Go (table idle) 58 x62411 x62469 := by
  unfold Go
  decide +kernel
private def x64911 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 45 (zero 1 (one 3 (zero 14 [])))))
private theorem g62469 : Go (table idle) 2442 x62469 x64911 :=
  counted 3 44 2442 (one 6 (zero 8 [])) (zero 12 []) (by decide +kernel)
private def x64968 : Tape 17 := R 8 (one 44 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 2 (zero 14 []))))
private theorem g64911 : Go (table idle) 57 x64911 x64968 := by
  unfold Go
  decide +kernel
private def x67473 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 46 (zero 1 (one 2 (zero 14 [])))))
private theorem g64968 : Go (table idle) 2505 x64968 x67473 :=
  counted 2 45 2505 (one 6 (zero 8 [])) (zero 12 []) (by decide +kernel)
private def x67529 : Tape 17 := R 8 (one 45 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 1 (zero 14 []))))
private theorem g67473 : Go (table idle) 56 x67473 x67529 := by
  unfold Go
  decide +kernel
private def x70105 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 47 (zero 1 (one 1 (zero 14 [])))))
private theorem g67529 : Go (table idle) 2576 x67529 x70105 :=
  counted 1 46 2576 (one 6 (zero 8 [])) (zero 12 []) (by decide +kernel)
private def x70160 : Tape 17 := R 8 (one 46 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 15 []))
private theorem g70105 : Go (table idle) 55 x70105 x70160 := by
  unfold Go
  decide +kernel
private def x72839 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 48 (zero 15 [])))
private theorem g70160 : Go (table idle) 2679 x70160 x72839 :=
  counted 0 47 2679 (one 6 (zero 8 [])) (zero 12 []) (by decide +kernel)
private def x72892 : Tape 17 := R 9 (zero 2 (one 50 (zero 1 (one 6 (zero 8 []))))) (zero 11 [])
private theorem g72839 : Go (table idle) 53 x72839 x72892 := by
  unfold Go
  decide +kernel
private def x72894 : Tape 17 := R 6 (zero 4 (one 50 (zero 1 (one 6 (zero 8 []))))) (zero 9 [])
private def x72901 : Tape 17 := R 8 (one 47 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 5 (zero 8 []))))
private theorem g72894 : Go (table idle) 7 x72894 x72901 := by
  unfold Go
  decide +kernel
private def x75845 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 49 (zero 1 (one 5 (zero 8 [])))))
private theorem g72901 : Go (table idle) 2944 x72901 x75845 :=
  counted 5 48 2944 (one 6 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x75910 : Tape 17 := R 8 (one 48 (zero 1 (one 6 (zero 8 [])))) (one 2 (zero 1 (one 4 (zero 8 []))))
private theorem g75845 : Go (table idle) 65 x75845 x75910 := by
  unfold Go
  decide +kernel
private def x78913 : Tape 17 := R 8 (one 6 (zero 8 [])) (zero 1 (one 50 (zero 2 (one 4 (zero 7 [])))))
private theorem g75910 : Go (table idle) 3003 x75910 x78913 :=
  counted 4 49 3003 (one 6 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x79233 : Tape 17 := R 13 (one 3 (zero 1 (one 4 (zero 8 [])))) (one 54 (zero 8 []))
private theorem g78913 : Go (table idle) 320 x78913 x79233 := by
  unfold Go
  decide +kernel
private def x79346 : Tape 17 := R 8 (zero 1 (one 4 (zero 8 []))) (one 2 (zero 1 (one 54 (zero 8 []))))
private theorem g79233 : Go (table idle) 113 x79233 x79346 := by
  unfold Go
  decide +kernel
private def x79461 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 2 (zero 1 (one 53 (zero 1 (one 1 (zero 7 [])))))))
private theorem g79346 : Go (table idle) 115 x79346 x79461 :=
  counted 54 1 115 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x79577 : Tape 17 := R 8 (one 1 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 53 (zero 8 []))))
private theorem g79461 : Go (table idle) 116 x79461 x79577 := by
  unfold Go
  decide +kernel
private def x79803 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 3 (zero 1 (one 51 (zero 1 (one 2 (zero 7 [])))))))
private theorem g79577 : Go (table idle) 226 x79577 x79803 :=
  counted 53 2 226 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x79918 : Tape 17 := R 8 (one 2 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 52 (zero 8 []))))
private theorem g79803 : Go (table idle) 115 x79803 x79918 := by
  unfold Go
  decide +kernel
private def x80251 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 4 (zero 1 (one 49 (zero 1 (one 3 (zero 7 [])))))))
private theorem g79918 : Go (table idle) 333 x79918 x80251 :=
  counted 52 3 333 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x80365 : Tape 17 := R 8 (one 3 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 51 (zero 8 []))))
private theorem g80251 : Go (table idle) 114 x80251 x80365 := by
  unfold Go
  decide +kernel
private def x80801 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 5 (zero 1 (one 47 (zero 1 (one 4 (zero 7 [])))))))
private theorem g80365 : Go (table idle) 436 x80365 x80801 :=
  counted 51 4 436 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x80914 : Tape 17 := R 8 (one 4 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 50 (zero 8 []))))
private theorem g80801 : Go (table idle) 113 x80801 x80914 := by
  unfold Go
  decide +kernel
private def x81449 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 6 (zero 1 (one 45 (zero 1 (one 5 (zero 7 [])))))))
private theorem g80914 : Go (table idle) 535 x80914 x81449 :=
  counted 50 5 535 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x81561 : Tape 17 := R 8 (one 5 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 49 (zero 8 []))))
private theorem g81449 : Go (table idle) 112 x81449 x81561 := by
  unfold Go
  decide +kernel
private def x82191 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 7 (zero 1 (one 43 (zero 1 (one 6 (zero 7 [])))))))
private theorem g81561 : Go (table idle) 630 x81561 x82191 :=
  counted 49 6 630 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x82302 : Tape 17 := R 8 (one 6 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 48 (zero 8 []))))
private theorem g82191 : Go (table idle) 111 x82191 x82302 := by
  unfold Go
  decide +kernel
private def x83023 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 8 (zero 1 (one 41 (zero 1 (one 7 (zero 7 [])))))))
private theorem g82302 : Go (table idle) 721 x82302 x83023 :=
  counted 48 7 721 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)

private theorem h57591 : Path (some (false,true,16),some (false,true,6)) 25432 (view x57591) (view x83023) := by
  let o : Hole := (some (false,true,16),some (false,true,6))
  refine Path.join (m := 25385) (quiet o g57591) ?_
  refine Path.join (m := 25383) (cert o 2 x57638 x57640 rfl) ?_
  refine Path.join (m := 25376) (quiet o g57640) ?_
  refine Path.join (m := 23052) (quiet o g57647) ?_
  refine Path.join (m := 22993) (quiet o g59971) ?_
  refine Path.join (m := 20612) (quiet o g60030) ?_
  refine Path.join (m := 20554) (quiet o g62411) ?_
  refine Path.join (m := 18112) (quiet o g62469) ?_
  refine Path.join (m := 18055) (quiet o g64911) ?_
  refine Path.join (m := 15550) (quiet o g64968) ?_
  refine Path.join (m := 15494) (quiet o g67473) ?_
  refine Path.join (m := 12918) (quiet o g67529) ?_
  refine Path.join (m := 12863) (quiet o g70105) ?_
  refine Path.join (m := 10184) (quiet o g70160) ?_
  refine Path.join (m := 10131) (quiet o g72839) ?_
  refine Path.join (m := 10129) (cert o 2 x72892 x72894 rfl) ?_
  refine Path.join (m := 10122) (quiet o g72894) ?_
  refine Path.join (m := 7178) (quiet o g72901) ?_
  refine Path.join (m := 7113) (quiet o g75845) ?_
  refine Path.join (m := 4110) (quiet o g75910) ?_
  refine Path.join (m := 3790) (quiet o g78913) ?_
  refine Path.join (m := 3677) (quiet o g79233) ?_
  refine Path.join (m := 3562) (quiet o g79346) ?_
  refine Path.join (m := 3446) (quiet o g79461) ?_
  refine Path.join (m := 3220) (quiet o g79577) ?_
  refine Path.join (m := 3105) (quiet o g79803) ?_
  refine Path.join (m := 2772) (quiet o g79918) ?_
  refine Path.join (m := 2658) (quiet o g80251) ?_
  refine Path.join (m := 2222) (quiet o g80365) ?_
  refine Path.join (m := 2109) (quiet o g80801) ?_
  refine Path.join (m := 1574) (quiet o g80914) ?_
  refine Path.join (m := 1462) (quiet o g81449) ?_
  refine Path.join (m := 832) (quiet o g81561) ?_
  refine Path.join (m := 721) (quiet o g82191) ?_
  exact (quiet o g82302)

private def x83133 : Tape 17 := R 8 (one 7 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 47 (zero 8 []))))
private theorem g83023 : Go (table idle) 110 x83023 x83133 := by
  unfold Go
  decide +kernel
private def x83941 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 9 (zero 1 (one 39 (zero 1 (one 8 (zero 7 [])))))))
private theorem g83133 : Go (table idle) 808 x83133 x83941 :=
  counted 47 8 808 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x84050 : Tape 17 := R 8 (one 8 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 46 (zero 8 []))))
private theorem g83941 : Go (table idle) 109 x83941 x84050 := by
  unfold Go
  decide +kernel
private def x84941 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 10 (zero 1 (one 37 (zero 1 (one 9 (zero 7 [])))))))
private theorem g84050 : Go (table idle) 891 x84050 x84941 :=
  counted 46 9 891 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x85049 : Tape 17 := R 8 (one 9 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 45 (zero 8 []))))
private theorem g84941 : Go (table idle) 108 x84941 x85049 := by
  unfold Go
  decide +kernel
private def x86019 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 11 (zero 1 (one 35 (zero 1 (one 10 (zero 7 [])))))))
private theorem g85049 : Go (table idle) 970 x85049 x86019 :=
  counted 45 10 970 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x86126 : Tape 17 := R 8 (one 10 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 44 (zero 8 []))))
private theorem g86019 : Go (table idle) 107 x86019 x86126 := by
  unfold Go
  decide +kernel
private def x87171 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 12 (zero 1 (one 33 (zero 1 (one 11 (zero 7 [])))))))
private theorem g86126 : Go (table idle) 1045 x86126 x87171 :=
  counted 44 11 1045 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x87277 : Tape 17 := R 8 (one 11 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 43 (zero 8 []))))
private theorem g87171 : Go (table idle) 106 x87171 x87277 := by
  unfold Go
  decide +kernel
private def x88393 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 13 (zero 1 (one 31 (zero 1 (one 12 (zero 7 [])))))))
private theorem g87277 : Go (table idle) 1116 x87277 x88393 :=
  counted 43 12 1116 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x88498 : Tape 17 := R 8 (one 12 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 42 (zero 8 []))))
private theorem g88393 : Go (table idle) 105 x88393 x88498 := by
  unfold Go
  decide +kernel
private def x89681 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 14 (zero 1 (one 29 (zero 1 (one 13 (zero 7 [])))))))
private theorem g88498 : Go (table idle) 1183 x88498 x89681 :=
  counted 42 13 1183 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x89785 : Tape 17 := R 8 (one 13 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 41 (zero 8 []))))
private theorem g89681 : Go (table idle) 104 x89681 x89785 := by
  unfold Go
  decide +kernel
private def x91031 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 15 (zero 1 (one 27 (zero 1 (one 14 (zero 7 [])))))))
private theorem g89785 : Go (table idle) 1246 x89785 x91031 :=
  counted 41 14 1246 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x91134 : Tape 17 := R 8 (one 14 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 40 (zero 8 []))))
private theorem g91031 : Go (table idle) 103 x91031 x91134 := by
  unfold Go
  decide +kernel
private def x92439 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 16 (zero 1 (one 25 (zero 1 (one 15 (zero 7 [])))))))
private theorem g91134 : Go (table idle) 1305 x91134 x92439 :=
  counted 40 15 1305 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x92541 : Tape 17 := R 8 (one 15 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 39 (zero 8 []))))
private theorem g92439 : Go (table idle) 102 x92439 x92541 := by
  unfold Go
  decide +kernel
private def x93901 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 17 (zero 1 (one 23 (zero 1 (one 16 (zero 7 [])))))))
private theorem g92541 : Go (table idle) 1360 x92541 x93901 :=
  counted 39 16 1360 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x94002 : Tape 17 := R 8 (one 16 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 38 (zero 8 []))))
private theorem g93901 : Go (table idle) 101 x93901 x94002 := by
  unfold Go
  decide +kernel
private def x95413 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 18 (zero 1 (one 21 (zero 1 (one 17 (zero 7 [])))))))
private theorem g94002 : Go (table idle) 1411 x94002 x95413 :=
  counted 38 17 1411 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x95513 : Tape 17 := R 8 (one 17 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 37 (zero 8 []))))
private theorem g95413 : Go (table idle) 100 x95413 x95513 := by
  unfold Go
  decide +kernel
private def x96971 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 19 (zero 1 (one 19 (zero 1 (one 18 (zero 7 [])))))))
private theorem g95513 : Go (table idle) 1458 x95513 x96971 :=
  counted 37 18 1458 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x97070 : Tape 17 := R 8 (one 18 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 36 (zero 8 []))))
private theorem g96971 : Go (table idle) 99 x96971 x97070 := by
  unfold Go
  decide +kernel
private def x98571 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 20 (zero 1 (one 17 (zero 1 (one 19 (zero 7 [])))))))
private theorem g97070 : Go (table idle) 1501 x97070 x98571 :=
  counted 36 19 1501 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x98669 : Tape 17 := R 8 (one 19 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 35 (zero 8 []))))
private theorem g98571 : Go (table idle) 98 x98571 x98669 := by
  unfold Go
  decide +kernel
private def x100209 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 21 (zero 1 (one 15 (zero 1 (one 20 (zero 7 [])))))))
private theorem g98669 : Go (table idle) 1540 x98669 x100209 :=
  counted 35 20 1540 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x100306 : Tape 17 := R 8 (one 20 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 34 (zero 8 []))))
private theorem g100209 : Go (table idle) 97 x100209 x100306 := by
  unfold Go
  decide +kernel
private def x101881 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 22 (zero 1 (one 13 (zero 1 (one 21 (zero 7 [])))))))
private theorem g100306 : Go (table idle) 1575 x100306 x101881 :=
  counted 34 21 1575 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x101977 : Tape 17 := R 8 (one 21 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 33 (zero 8 []))))
private theorem g101881 : Go (table idle) 96 x101881 x101977 := by
  unfold Go
  decide +kernel
private def x103583 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 23 (zero 1 (one 11 (zero 1 (one 22 (zero 7 [])))))))
private theorem g101977 : Go (table idle) 1606 x101977 x103583 :=
  counted 33 22 1606 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x103678 : Tape 17 := R 8 (one 22 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 32 (zero 8 []))))
private theorem g103583 : Go (table idle) 95 x103583 x103678 := by
  unfold Go
  decide +kernel
private def x105311 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 24 (zero 1 (one 9 (zero 1 (one 23 (zero 7 [])))))))
private theorem g103678 : Go (table idle) 1633 x103678 x105311 :=
  counted 32 23 1633 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x105405 : Tape 17 := R 8 (one 23 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 31 (zero 8 []))))
private theorem g105311 : Go (table idle) 94 x105311 x105405 := by
  unfold Go
  decide +kernel
private def x107061 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 25 (zero 1 (one 7 (zero 1 (one 24 (zero 7 [])))))))
private theorem g105405 : Go (table idle) 1656 x105405 x107061 :=
  counted 31 24 1656 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x107154 : Tape 17 := R 8 (one 24 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 30 (zero 8 []))))
private theorem g107061 : Go (table idle) 93 x107061 x107154 := by
  unfold Go
  decide +kernel

private theorem h83023 : Path (some (false,true,16),some (false,true,6)) 24131 (view x83023) (view x107154) := by
  let o : Hole := (some (false,true,16),some (false,true,6))
  refine Path.join (m := 24021) (quiet o g83023) ?_
  refine Path.join (m := 23213) (quiet o g83133) ?_
  refine Path.join (m := 23104) (quiet o g83941) ?_
  refine Path.join (m := 22213) (quiet o g84050) ?_
  refine Path.join (m := 22105) (quiet o g84941) ?_
  refine Path.join (m := 21135) (quiet o g85049) ?_
  refine Path.join (m := 21028) (quiet o g86019) ?_
  refine Path.join (m := 19983) (quiet o g86126) ?_
  refine Path.join (m := 19877) (quiet o g87171) ?_
  refine Path.join (m := 18761) (quiet o g87277) ?_
  refine Path.join (m := 18656) (quiet o g88393) ?_
  refine Path.join (m := 17473) (quiet o g88498) ?_
  refine Path.join (m := 17369) (quiet o g89681) ?_
  refine Path.join (m := 16123) (quiet o g89785) ?_
  refine Path.join (m := 16020) (quiet o g91031) ?_
  refine Path.join (m := 14715) (quiet o g91134) ?_
  refine Path.join (m := 14613) (quiet o g92439) ?_
  refine Path.join (m := 13253) (quiet o g92541) ?_
  refine Path.join (m := 13152) (quiet o g93901) ?_
  refine Path.join (m := 11741) (quiet o g94002) ?_
  refine Path.join (m := 11641) (quiet o g95413) ?_
  refine Path.join (m := 10183) (quiet o g95513) ?_
  refine Path.join (m := 10084) (quiet o g96971) ?_
  refine Path.join (m := 8583) (quiet o g97070) ?_
  refine Path.join (m := 8485) (quiet o g98571) ?_
  refine Path.join (m := 6945) (quiet o g98669) ?_
  refine Path.join (m := 6848) (quiet o g100209) ?_
  refine Path.join (m := 5273) (quiet o g100306) ?_
  refine Path.join (m := 5177) (quiet o g101881) ?_
  refine Path.join (m := 3571) (quiet o g101977) ?_
  refine Path.join (m := 3476) (quiet o g103583) ?_
  refine Path.join (m := 1843) (quiet o g103678) ?_
  refine Path.join (m := 1749) (quiet o g105311) ?_
  refine Path.join (m := 93) (quiet o g105405) ?_
  exact (quiet o g107061)

private def x108829 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 26 (zero 1 (one 5 (zero 1 (one 25 (zero 7 [])))))))
private theorem g107154 : Go (table idle) 1675 x107154 x108829 :=
  counted 30 25 1675 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x108921 : Tape 17 := R 8 (one 25 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 29 (zero 8 []))))
private theorem g108829 : Go (table idle) 92 x108829 x108921 := by
  unfold Go
  decide +kernel
private def x110611 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 27 (zero 1 (one 3 (zero 1 (one 26 (zero 7 [])))))))
private theorem g108921 : Go (table idle) 1690 x108921 x110611 :=
  counted 29 26 1690 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x110702 : Tape 17 := R 8 (one 26 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 28 (zero 8 []))))
private theorem g110611 : Go (table idle) 91 x110611 x110702 := by
  unfold Go
  decide +kernel
private def x112403 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 28 (zero 1 (one 1 (zero 1 (one 27 (zero 7 [])))))))
private theorem g110702 : Go (table idle) 1701 x110702 x112403 :=
  counted 28 27 1701 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x112493 : Tape 17 := R 8 (one 27 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 27 (zero 8 []))))
private theorem g112403 : Go (table idle) 90 x112403 x112493 := by
  unfold Go
  decide +kernel
private def x114259 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 29 (zero 1 (one 27 (zero 8 [])))))
private theorem g112493 : Go (table idle) 1766 x112493 x114259 :=
  counted 27 28 1766 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x114348 : Tape 17 := R 8 (one 28 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 26 (zero 8 []))))
private theorem g114259 : Go (table idle) 89 x114259 x114348 := by
  unfold Go
  decide +kernel
private def x116223 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 30 (zero 1 (one 24 (zero 1 (one 2 (zero 7 [])))))))
private theorem g114348 : Go (table idle) 1875 x114348 x116223 :=
  counted 26 29 1875 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x116311 : Tape 17 := R 8 (one 29 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 25 (zero 8 []))))
private theorem g116223 : Go (table idle) 88 x116223 x116311 := by
  unfold Go
  decide +kernel
private def x118283 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 31 (zero 1 (one 21 (zero 1 (one 4 (zero 7 [])))))))
private theorem g116311 : Go (table idle) 1972 x116311 x118283 :=
  counted 25 30 1972 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x118370 : Tape 17 := R 8 (one 30 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 24 (zero 8 []))))
private theorem g118283 : Go (table idle) 87 x118283 x118370 := by
  unfold Go
  decide +kernel
private def x120427 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 32 (zero 1 (one 18 (zero 1 (one 6 (zero 7 [])))))))
private theorem g118370 : Go (table idle) 2057 x118370 x120427 :=
  counted 24 31 2057 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x120513 : Tape 17 := R 8 (one 31 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 23 (zero 8 []))))
private theorem g120427 : Go (table idle) 86 x120427 x120513 := by
  unfold Go
  decide +kernel
private def x122643 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 33 (zero 1 (one 15 (zero 1 (one 8 (zero 7 [])))))))
private theorem g120513 : Go (table idle) 2130 x120513 x122643 :=
  counted 23 32 2130 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x122728 : Tape 17 := R 8 (one 32 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 22 (zero 8 []))))
private theorem g122643 : Go (table idle) 85 x122643 x122728 := by
  unfold Go
  decide +kernel
private def x124919 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 34 (zero 1 (one 12 (zero 1 (one 10 (zero 7 [])))))))
private theorem g122728 : Go (table idle) 2191 x122728 x124919 :=
  counted 22 33 2191 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x125003 : Tape 17 := R 8 (one 33 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 21 (zero 8 []))))
private theorem g124919 : Go (table idle) 84 x124919 x125003 := by
  unfold Go
  decide +kernel
private def x127243 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 35 (zero 1 (one 9 (zero 1 (one 12 (zero 7 [])))))))
private theorem g125003 : Go (table idle) 2240 x125003 x127243 :=
  counted 21 34 2240 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x127326 : Tape 17 := R 8 (one 34 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 20 (zero 8 []))))
private theorem g127243 : Go (table idle) 83 x127243 x127326 := by
  unfold Go
  decide +kernel
private def x129603 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 36 (zero 1 (one 6 (zero 1 (one 14 (zero 7 [])))))))
private theorem g127326 : Go (table idle) 2277 x127326 x129603 :=
  counted 20 35 2277 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x129685 : Tape 17 := R 8 (one 35 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 19 (zero 8 []))))
private theorem g129603 : Go (table idle) 82 x129603 x129685 := by
  unfold Go
  decide +kernel
private def x131987 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 37 (zero 1 (one 3 (zero 1 (one 16 (zero 7 [])))))))
private theorem g129685 : Go (table idle) 2302 x129685 x131987 :=
  counted 19 36 2302 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x132068 : Tape 17 := R 8 (one 36 (zero 1 (one 4 (zero 8 [])))) (one 2 (zero 1 (one 18 (zero 8 []))))
private theorem g131987 : Go (table idle) 81 x131987 x132068 := by
  unfold Go
  decide +kernel
private def x134383 : Tape 17 := R 8 (one 4 (zero 8 [])) (zero 1 (one 38 (zero 2 (one 18 (zero 7 [])))))
private theorem g132068 : Go (table idle) 2315 x132068 x134383 :=
  counted 18 37 2315 (one 4 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x134703 : Tape 17 := R 6 (zero 19 (one 3 (zero 1 (one 3 (zero 8 []))))) (zero 1 (one 35 (zero 8 [])))
private theorem g134383 : Go (table idle) 320 x134383 x134703 := by
  unfold Go
  decide +kernel
private def x134725 : Tape 17 := R 8 (zero 1 (one 3 (zero 8 []))) (one 2 (zero 1 (one 55 (zero 8 []))))
private theorem g134703 : Go (table idle) 22 x134703 x134725 := by
  unfold Go
  decide +kernel
private def x134842 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 2 (zero 1 (one 54 (zero 1 (one 1 (zero 7 [])))))))
private theorem g134725 : Go (table idle) 117 x134725 x134842 :=
  counted 55 1 117 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x134960 : Tape 17 := R 8 (one 1 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 54 (zero 8 []))))
private theorem g134842 : Go (table idle) 118 x134842 x134960 := by
  unfold Go
  decide +kernel
private def x135190 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 3 (zero 1 (one 52 (zero 1 (one 2 (zero 7 [])))))))
private theorem g134960 : Go (table idle) 230 x134960 x135190 :=
  counted 54 2 230 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x135307 : Tape 17 := R 8 (one 2 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 53 (zero 8 []))))
private theorem g135190 : Go (table idle) 117 x135190 x135307 := by
  unfold Go
  decide +kernel
private def x135646 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 4 (zero 1 (one 50 (zero 1 (one 3 (zero 7 [])))))))
private theorem g135307 : Go (table idle) 339 x135307 x135646 :=
  counted 53 3 339 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x135762 : Tape 17 := R 8 (one 3 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 52 (zero 8 []))))
private theorem g135646 : Go (table idle) 116 x135646 x135762 := by
  unfold Go
  decide +kernel
private def x136206 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 5 (zero 1 (one 48 (zero 1 (one 4 (zero 7 [])))))))
private theorem g135762 : Go (table idle) 444 x135762 x136206 :=
  counted 52 4 444 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x136321 : Tape 17 := R 8 (one 4 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 51 (zero 8 []))))
private theorem g136206 : Go (table idle) 115 x136206 x136321 := by
  unfold Go
  decide +kernel

private theorem h107154 : Path (some (false,true,16),some (false,true,6)) 29167 (view x107154) (view x136321) := by
  let o : Hole := (some (false,true,16),some (false,true,6))
  refine Path.join (m := 27492) (quiet o g107154) ?_
  refine Path.join (m := 27400) (quiet o g108829) ?_
  refine Path.join (m := 25710) (quiet o g108921) ?_
  refine Path.join (m := 25619) (quiet o g110611) ?_
  refine Path.join (m := 23918) (quiet o g110702) ?_
  refine Path.join (m := 23828) (quiet o g112403) ?_
  refine Path.join (m := 22062) (quiet o g112493) ?_
  refine Path.join (m := 21973) (quiet o g114259) ?_
  refine Path.join (m := 20098) (quiet o g114348) ?_
  refine Path.join (m := 20010) (quiet o g116223) ?_
  refine Path.join (m := 18038) (quiet o g116311) ?_
  refine Path.join (m := 17951) (quiet o g118283) ?_
  refine Path.join (m := 15894) (quiet o g118370) ?_
  refine Path.join (m := 15808) (quiet o g120427) ?_
  refine Path.join (m := 13678) (quiet o g120513) ?_
  refine Path.join (m := 13593) (quiet o g122643) ?_
  refine Path.join (m := 11402) (quiet o g122728) ?_
  refine Path.join (m := 11318) (quiet o g124919) ?_
  refine Path.join (m := 9078) (quiet o g125003) ?_
  refine Path.join (m := 8995) (quiet o g127243) ?_
  refine Path.join (m := 6718) (quiet o g127326) ?_
  refine Path.join (m := 6636) (quiet o g129603) ?_
  refine Path.join (m := 4334) (quiet o g129685) ?_
  refine Path.join (m := 4253) (quiet o g131987) ?_
  refine Path.join (m := 1938) (quiet o g132068) ?_
  refine Path.join (m := 1618) (quiet o g134383) ?_
  refine Path.join (m := 1596) (quiet o g134703) ?_
  refine Path.join (m := 1479) (quiet o g134725) ?_
  refine Path.join (m := 1361) (quiet o g134842) ?_
  refine Path.join (m := 1131) (quiet o g134960) ?_
  refine Path.join (m := 1014) (quiet o g135190) ?_
  refine Path.join (m := 675) (quiet o g135307) ?_
  refine Path.join (m := 559) (quiet o g135646) ?_
  refine Path.join (m := 115) (quiet o g135762) ?_
  exact (quiet o g136206)

private def x136866 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 6 (zero 1 (one 46 (zero 1 (one 5 (zero 7 [])))))))
private theorem g136321 : Go (table idle) 545 x136321 x136866 :=
  counted 51 5 545 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x136980 : Tape 17 := R 8 (one 5 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 50 (zero 8 []))))
private theorem g136866 : Go (table idle) 114 x136866 x136980 := by
  unfold Go
  decide +kernel
private def x137622 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 7 (zero 1 (one 44 (zero 1 (one 6 (zero 7 [])))))))
private theorem g136980 : Go (table idle) 642 x136980 x137622 :=
  counted 50 6 642 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x137735 : Tape 17 := R 8 (one 6 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 49 (zero 8 []))))
private theorem g137622 : Go (table idle) 113 x137622 x137735 := by
  unfold Go
  decide +kernel
private def x138470 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 8 (zero 1 (one 42 (zero 1 (one 7 (zero 7 [])))))))
private theorem g137735 : Go (table idle) 735 x137735 x138470 :=
  counted 49 7 735 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x138582 : Tape 17 := R 8 (one 7 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 48 (zero 8 []))))
private theorem g138470 : Go (table idle) 112 x138470 x138582 := by
  unfold Go
  decide +kernel
private def x139406 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 9 (zero 1 (one 40 (zero 1 (one 8 (zero 7 [])))))))
private theorem g138582 : Go (table idle) 824 x138582 x139406 :=
  counted 48 8 824 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x139517 : Tape 17 := R 8 (one 8 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 47 (zero 8 []))))
private theorem g139406 : Go (table idle) 111 x139406 x139517 := by
  unfold Go
  decide +kernel
private def x140426 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 10 (zero 1 (one 38 (zero 1 (one 9 (zero 7 [])))))))
private theorem g139517 : Go (table idle) 909 x139517 x140426 :=
  counted 47 9 909 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x140536 : Tape 17 := R 8 (one 9 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 46 (zero 8 []))))
private theorem g140426 : Go (table idle) 110 x140426 x140536 := by
  unfold Go
  decide +kernel
private def x141526 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 11 (zero 1 (one 36 (zero 1 (one 10 (zero 7 [])))))))
private theorem g140536 : Go (table idle) 990 x140536 x141526 :=
  counted 46 10 990 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x141635 : Tape 17 := R 8 (one 10 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 45 (zero 8 []))))
private theorem g141526 : Go (table idle) 109 x141526 x141635 := by
  unfold Go
  decide +kernel
private def x142702 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 12 (zero 1 (one 34 (zero 1 (one 11 (zero 7 [])))))))
private theorem g141635 : Go (table idle) 1067 x141635 x142702 :=
  counted 45 11 1067 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x142810 : Tape 17 := R 8 (one 11 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 44 (zero 8 []))))
private theorem g142702 : Go (table idle) 108 x142702 x142810 := by
  unfold Go
  decide +kernel
private def x143950 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 13 (zero 1 (one 32 (zero 1 (one 12 (zero 7 [])))))))
private theorem g142810 : Go (table idle) 1140 x142810 x143950 :=
  counted 44 12 1140 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x144057 : Tape 17 := R 8 (one 12 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 43 (zero 8 []))))
private theorem g143950 : Go (table idle) 107 x143950 x144057 := by
  unfold Go
  decide +kernel
private def x145266 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 14 (zero 1 (one 30 (zero 1 (one 13 (zero 7 [])))))))
private theorem g144057 : Go (table idle) 1209 x144057 x145266 :=
  counted 43 13 1209 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x145372 : Tape 17 := R 8 (one 13 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 42 (zero 8 []))))
private theorem g145266 : Go (table idle) 106 x145266 x145372 := by
  unfold Go
  decide +kernel
private def x146646 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 15 (zero 1 (one 28 (zero 1 (one 14 (zero 7 [])))))))
private theorem g145372 : Go (table idle) 1274 x145372 x146646 :=
  counted 42 14 1274 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x146751 : Tape 17 := R 8 (one 14 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 41 (zero 8 []))))
private theorem g146646 : Go (table idle) 105 x146646 x146751 := by
  unfold Go
  decide +kernel
private def x148086 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 16 (zero 1 (one 26 (zero 1 (one 15 (zero 7 [])))))))
private theorem g146751 : Go (table idle) 1335 x146751 x148086 :=
  counted 41 15 1335 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x148190 : Tape 17 := R 8 (one 15 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 40 (zero 8 []))))
private theorem g148086 : Go (table idle) 104 x148086 x148190 := by
  unfold Go
  decide +kernel
private def x149582 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 17 (zero 1 (one 24 (zero 1 (one 16 (zero 7 [])))))))
private theorem g148190 : Go (table idle) 1392 x148190 x149582 :=
  counted 40 16 1392 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x149685 : Tape 17 := R 8 (one 16 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 39 (zero 8 []))))
private theorem g149582 : Go (table idle) 103 x149582 x149685 := by
  unfold Go
  decide +kernel
private def x151130 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 18 (zero 1 (one 22 (zero 1 (one 17 (zero 7 [])))))))
private theorem g149685 : Go (table idle) 1445 x149685 x151130 :=
  counted 39 17 1445 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x151232 : Tape 17 := R 8 (one 17 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 38 (zero 8 []))))
private theorem g151130 : Go (table idle) 102 x151130 x151232 := by
  unfold Go
  decide +kernel
private def x152726 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 19 (zero 1 (one 20 (zero 1 (one 18 (zero 7 [])))))))
private theorem g151232 : Go (table idle) 1494 x151232 x152726 :=
  counted 38 18 1494 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x152827 : Tape 17 := R 8 (one 18 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 37 (zero 8 []))))
private theorem g152726 : Go (table idle) 101 x152726 x152827 := by
  unfold Go
  decide +kernel
private def x154366 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 20 (zero 1 (one 18 (zero 1 (one 19 (zero 7 [])))))))
private theorem g152827 : Go (table idle) 1539 x152827 x154366 :=
  counted 37 19 1539 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x154466 : Tape 17 := R 8 (one 19 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 36 (zero 8 []))))
private theorem g154366 : Go (table idle) 100 x154366 x154466 := by
  unfold Go
  decide +kernel
private def x156046 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 21 (zero 1 (one 16 (zero 1 (one 20 (zero 7 [])))))))
private theorem g154466 : Go (table idle) 1580 x154466 x156046 :=
  counted 36 20 1580 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x156145 : Tape 17 := R 8 (one 20 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 35 (zero 8 []))))
private theorem g156046 : Go (table idle) 99 x156046 x156145 := by
  unfold Go
  decide +kernel
private def x157762 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 22 (zero 1 (one 14 (zero 1 (one 21 (zero 7 [])))))))
private theorem g156145 : Go (table idle) 1617 x156145 x157762 :=
  counted 35 21 1617 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x157860 : Tape 17 := R 8 (one 21 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 34 (zero 8 []))))
private theorem g157762 : Go (table idle) 98 x157762 x157860 := by
  unfold Go
  decide +kernel
private def x159510 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 23 (zero 1 (one 12 (zero 1 (one 22 (zero 7 [])))))))
private theorem g157860 : Go (table idle) 1650 x157860 x159510 :=
  counted 34 22 1650 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)

private theorem h136321 : Path (some (false,true,16),some (false,true,6)) 23189 (view x136321) (view x159510) := by
  let o : Hole := (some (false,true,16),some (false,true,6))
  refine Path.join (m := 22644) (quiet o g136321) ?_
  refine Path.join (m := 22530) (quiet o g136866) ?_
  refine Path.join (m := 21888) (quiet o g136980) ?_
  refine Path.join (m := 21775) (quiet o g137622) ?_
  refine Path.join (m := 21040) (quiet o g137735) ?_
  refine Path.join (m := 20928) (quiet o g138470) ?_
  refine Path.join (m := 20104) (quiet o g138582) ?_
  refine Path.join (m := 19993) (quiet o g139406) ?_
  refine Path.join (m := 19084) (quiet o g139517) ?_
  refine Path.join (m := 18974) (quiet o g140426) ?_
  refine Path.join (m := 17984) (quiet o g140536) ?_
  refine Path.join (m := 17875) (quiet o g141526) ?_
  refine Path.join (m := 16808) (quiet o g141635) ?_
  refine Path.join (m := 16700) (quiet o g142702) ?_
  refine Path.join (m := 15560) (quiet o g142810) ?_
  refine Path.join (m := 15453) (quiet o g143950) ?_
  refine Path.join (m := 14244) (quiet o g144057) ?_
  refine Path.join (m := 14138) (quiet o g145266) ?_
  refine Path.join (m := 12864) (quiet o g145372) ?_
  refine Path.join (m := 12759) (quiet o g146646) ?_
  refine Path.join (m := 11424) (quiet o g146751) ?_
  refine Path.join (m := 11320) (quiet o g148086) ?_
  refine Path.join (m := 9928) (quiet o g148190) ?_
  refine Path.join (m := 9825) (quiet o g149582) ?_
  refine Path.join (m := 8380) (quiet o g149685) ?_
  refine Path.join (m := 8278) (quiet o g151130) ?_
  refine Path.join (m := 6784) (quiet o g151232) ?_
  refine Path.join (m := 6683) (quiet o g152726) ?_
  refine Path.join (m := 5144) (quiet o g152827) ?_
  refine Path.join (m := 5044) (quiet o g154366) ?_
  refine Path.join (m := 3464) (quiet o g154466) ?_
  refine Path.join (m := 3365) (quiet o g156046) ?_
  refine Path.join (m := 1748) (quiet o g156145) ?_
  refine Path.join (m := 1650) (quiet o g157762) ?_
  exact (quiet o g157860)

private def x159607 : Tape 17 := R 8 (one 22 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 33 (zero 8 []))))
private theorem g159510 : Go (table idle) 97 x159510 x159607 := by
  unfold Go
  decide +kernel
private def x161286 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 24 (zero 1 (one 10 (zero 1 (one 23 (zero 7 [])))))))
private theorem g159607 : Go (table idle) 1679 x159607 x161286 :=
  counted 33 23 1679 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x161382 : Tape 17 := R 8 (one 23 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 32 (zero 8 []))))
private theorem g161286 : Go (table idle) 96 x161286 x161382 := by
  unfold Go
  decide +kernel
private def x163086 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 25 (zero 1 (one 8 (zero 1 (one 24 (zero 7 [])))))))
private theorem g161382 : Go (table idle) 1704 x161382 x163086 :=
  counted 32 24 1704 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x163181 : Tape 17 := R 8 (one 24 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 31 (zero 8 []))))
private theorem g163086 : Go (table idle) 95 x163086 x163181 := by
  unfold Go
  decide +kernel
private def x164906 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 26 (zero 1 (one 6 (zero 1 (one 25 (zero 7 [])))))))
private theorem g163181 : Go (table idle) 1725 x163181 x164906 :=
  counted 31 25 1725 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x165000 : Tape 17 := R 8 (one 25 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 30 (zero 8 []))))
private theorem g164906 : Go (table idle) 94 x164906 x165000 := by
  unfold Go
  decide +kernel
private def x166742 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 27 (zero 1 (one 4 (zero 1 (one 26 (zero 7 [])))))))
private theorem g165000 : Go (table idle) 1742 x165000 x166742 :=
  counted 30 26 1742 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x166835 : Tape 17 := R 8 (one 26 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 29 (zero 8 []))))
private theorem g166742 : Go (table idle) 93 x166742 x166835 := by
  unfold Go
  decide +kernel
private def x168590 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 28 (zero 1 (one 2 (zero 1 (one 27 (zero 7 [])))))))
private theorem g166835 : Go (table idle) 1755 x166835 x168590 :=
  counted 29 27 1755 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x168682 : Tape 17 := R 8 (one 27 (zero 1 (one 3 (zero 8 [])))) (one 2 (zero 1 (one 28 (zero 8 []))))
private theorem g168590 : Go (table idle) 92 x168590 x168682 := by
  unfold Go
  decide +kernel
private def x170446 : Tape 17 := R 8 (one 3 (zero 8 [])) (zero 1 (one 29 (zero 2 (one 28 (zero 7 [])))))
private theorem g168682 : Go (table idle) 1764 x168682 x170446 :=
  counted 28 28 1764 (one 3 (zero 8 [])) (zero 6 []) (by decide +kernel)
private def x170522 : Tape 17 := R 4 (one 1 (zero 8 [])) (one 1 (zero 1 (one 60 (zero 7 []))))
private theorem g170446 : Go (table idle) 76 x170446 x170522 := by
  unfold Go
  decide +kernel

private theorem h159510 : Path (some (false,true,16),some (false,true,6)) 11012 (view x159510) (view x170522) := by
  let o : Hole := (some (false,true,16),some (false,true,6))
  refine Path.join (m := 10915) (quiet o g159510) ?_
  refine Path.join (m := 9236) (quiet o g159607) ?_
  refine Path.join (m := 9140) (quiet o g161286) ?_
  refine Path.join (m := 7436) (quiet o g161382) ?_
  refine Path.join (m := 7341) (quiet o g163086) ?_
  refine Path.join (m := 5616) (quiet o g163181) ?_
  refine Path.join (m := 5522) (quiet o g164906) ?_
  refine Path.join (m := 3780) (quiet o g165000) ?_
  refine Path.join (m := 3687) (quiet o g166742) ?_
  refine Path.join (m := 1932) (quiet o g166835) ?_
  refine Path.join (m := 1840) (quiet o g168590) ?_
  refine Path.join (m := 76) (quiet o g168682) ?_
  exact (quiet o g170446)

theorem case0RQ0RG : Answer (some (false,true,16),some (false,true,6)) (some 170522) := by
  have e : view x0 = signal 7 5 := viewSignal 7 5 (allZero_zero 5 allZero_nil) (allZero_zero 53 allZero_nil)
  refine Path.close (b := x170522) ?_ rfl rfl rfl
  rw [←e]
  refine Path.join (m := 164963) h0 ?_
  refine Path.join (m := 153579) h5559 ?_
  refine Path.join (m := 139650) h16943 ?_
  refine Path.join (m := 112931) h30872 ?_
  refine Path.join (m := 87499) h57591 ?_
  refine Path.join (m := 63368) h83023 ?_
  refine Path.join (m := 34201) h107154 ?_
  refine Path.join (m := 11012) h136321 ?_
  exact h159510
end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.case0RQ0RG
