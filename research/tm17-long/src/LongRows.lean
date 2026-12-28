import LongClause
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace TM17.Long.Checked
def Processed (s : ℕ) : Prop := ∃ p q z t,
  p+q=s ∧ Rows.First p q ∧ t<13116124 ∧
  run table (blank 0) t=some (view (report p q 0 z))

theorem rowCheck (p q z a b t : ℕ)
    (pa : Nat.Prime p) (pb : Nat.Prime q)
    (pre : ∀ j < q, Nat.Prime j → ¬Nat.Prime (p+q-j))
    (boot : Go table a start (entry p q 0 z))
    (time : exitTime p q=b) (e : a+b=t) (lt : t<13116124) :
    Processed (p+q) := by
  refine ⟨p,q,z,t,rfl,⟨pa,pb,?_⟩,lt,?_⟩
  · intro i j u v sum
    by_contra! small
    exact pre j small v (by rwa [show p+q-j=i by omega])
  have g := iterate_sound (appendStep boot (primeMove p q 0 z b pa pb time) t e)
  rwa [startView] at g

theorem sum4 : Processed 4 :=
  rowCheck 2 2 108 69 21 90 (by decide) (by decide) (by decide +kernel)
    bootPart (by unfold exitTime; rw [t2]) rfl (by decide)
theorem sum6 : Processed 6 :=
  rowCheck 3 3 106 164 66 230 (by decide) (by decide) (by decide +kernel)
    path164 (by unfold exitTime; rw [t3]) rfl (by decide)
theorem sum8 : Processed 8 :=
  rowCheck 5 3 104 364 160 524 (by decide) (by decide) (by decide +kernel)
    path364 (by unfold exitTime; rw [t5,t3]) rfl (by decide)
theorem sum10 : Processed 10 :=
  rowCheck 7 3 102 750 342 1092 (by decide) (by decide) (by decide +kernel)
    path750 (by unfold exitTime; rw [t7,t3]) rfl (by decide)
theorem sum12 : Processed 12 :=
  rowCheck 7 5 100 2030 438 2468 (by decide) (by decide) (by decide +kernel)
    path2030 (by unfold exitTime; rw [t7,t5]) rfl (by decide)
theorem sum14 : Processed 14 :=
  rowCheck 11 3 98 3006 1070 4076 (by decide) (by decide) (by decide +kernel)
    path3006 (by unfold exitTime; rw [t11,t3]) rfl (by decide)
theorem sum16 : Processed 16 :=
  rowCheck 13 3 96 4850 1672 6522 (by decide) (by decide) (by decide +kernel)
    path4850 (by unfold exitTime; rw [t13,t3]) rfl (by decide)
theorem sum18 : Processed 18 :=
  rowCheck 13 5 94 9696 1768 11464 (by decide) (by decide) (by decide +kernel)
    path9696 (by unfold exitTime; rw [t13,t5]) rfl (by decide)
theorem sum20 : Processed 20 :=
  rowCheck 17 3 92 12910 3472 16382 (by decide) (by decide) (by decide +kernel)
    path12910 (by unfold exitTime; rw [t17,t3]) rfl (by decide)
theorem sum22 : Processed 22 :=
  rowCheck 19 3 90 18280 4724 23004 (by decide) (by decide) (by decide +kernel)
    path18280 (by unfold exitTime; rw [t19,t3]) rfl (by decide)
theorem sum24 : Processed 24 :=
  rowCheck 19 5 88 30628 4820 35448 (by decide) (by decide) (by decide +kernel)
    path30628 (by unfold exitTime; rw [t19,t5]) rfl (by decide)
theorem sum26 : Processed 26 :=
  rowCheck 23 3 86 38522 8068 46590 (by decide) (by decide) (by decide +kernel)
    path38522 (by unfold exitTime; rw [t23,t3]) rfl (by decide)
theorem sum28 : Processed 28 :=
  rowCheck 23 5 84 60774 8164 68938 (by decide) (by decide) (by decide +kernel)
    path60774 (by unfold exitTime; rw [t23,t5]) rfl (by decide)
theorem sum30 : Processed 30 :=
  rowCheck 23 7 82 94376 8348 102724 (by decide) (by decide) (by decide +kernel)
    path94376 (by unfold exitTime; rw [t23,t7]) rfl (by decide)
theorem sum32 : Processed 32 :=
  rowCheck 29 3 80 108362 15572 123934 (by decide) (by decide) (by decide +kernel)
    path108362 (by unfold exitTime; rw [t29,t3]) rfl (by decide)
theorem sum34 : Processed 34 :=
  rowCheck 31 3 78 130672 18846 149518 (by decide) (by decide) (by decide +kernel)
    path130672 (by unfold exitTime; rw [t31,t3]) rfl (by decide)
theorem sum36 : Processed 36 :=
  rowCheck 31 5 76 175804 18942 194746 (by decide) (by decide) (by decide +kernel)
    path175804 (by unfold exitTime; rw [t31,t5]) rfl (by decide)
theorem sum38 : Processed 38 :=
  rowCheck 31 7 74 249138 19126 268264 (by decide) (by decide) (by decide +kernel)
    path249138 (by unfold exitTime; rw [t31,t7]) rfl (by decide)
theorem sum40 : Processed 40 :=
  rowCheck 37 3 72 279150 31338 310488 (by decide) (by decide) (by decide +kernel)
    path279150 (by unfold exitTime; rw [t37,t3]) rfl (by decide)
theorem sum42 : Processed 42 :=
  rowCheck 37 5 70 352546 31434 383980 (by decide) (by decide) (by decide +kernel)
    path352546 (by unfold exitTime; rw [t37,t5]) rfl (by decide)
theorem sum44 : Processed 44 :=
  rowCheck 41 3 68 398418 42142 440560 (by decide) (by decide) (by decide +kernel)
    path398418 (by unfold exitTime; rw [t41,t3]) rfl (by decide)
theorem sum46 : Processed 46 :=
  rowCheck 43 3 66 457034 48384 505418 (by decide) (by decide) (by decide +kernel)
    path457034 (by unfold exitTime; rw [t43,t3]) rfl (by decide)
theorem sum48 : Processed 48 :=
  rowCheck 43 5 64 568582 48480 617062 (by decide) (by decide) (by decide +kernel)
    path568582 (by unfold exitTime; rw [t43,t5]) rfl (by decide)
theorem sum50 : Processed 50 :=
  rowCheck 47 3 62 638168 62632 700800 (by decide) (by decide) (by decide +kernel)
    path638168 (by unfold exitTime; rw [t47,t3]) rfl (by decide)
theorem sum52 : Processed 52 :=
  rowCheck 47 5 60 801048 62728 863776 (by decide) (by decide) (by decide +kernel)
    path801048 (by unfold exitTime; rw [t47,t5]) rfl (by decide)
theorem sum54 : Processed 54 :=
  rowCheck 47 7 58 1030690 62912 1093602 (by decide) (by decide) (by decide +kernel)
    path1030690 (by unfold exitTime; rw [t47,t7]) rfl (by decide)
theorem sum56 : Processed 56 :=
  rowCheck 53 3 56 1123176 88874 1212050 (by decide) (by decide) (by decide +kernel)
    path1123176 (by unfold exitTime; rw [t53,t3]) rfl (by decide)
theorem sum58 : Processed 58 :=
  rowCheck 53 5 54 1342902 88970 1431872 (by decide) (by decide) (by decide +kernel)
    path1342902 (by unfold exitTime; rw [t53,t5]) rfl (by decide)
theorem sum60 : Processed 60 :=
  rowCheck 53 7 52 1654388 89154 1743542 (by decide) (by decide) (by decide +kernel)
    path1654388 (by unfold exitTime; rw [t53,t7]) rfl (by decide)
theorem sum62 : Processed 62 :=
  rowCheck 59 3 50 1783600 121564 1905164 (by decide) (by decide) (by decide +kernel)
    path1783600 (by unfold exitTime; rw [t59,t3]) rfl (by decide)
theorem sum64 : Processed 64 :=
  rowCheck 61 3 48 1949202 134022 2083224 (by decide) (by decide) (by decide +kernel)
    path1949202 (by unfold exitTime; rw [t61,t3]) rfl (by decide)
theorem sum66 : Processed 66 :=
  rowCheck 61 5 46 2249510 134118 2383628 (by decide) (by decide) (by decide +kernel)
    path2249510 (by unfold exitTime; rw [t61,t5]) rfl (by decide)
theorem sum68 : Processed 68 :=
  rowCheck 61 7 44 2713780 134302 2848082 (by decide) (by decide) (by decide +kernel)
    path2713780 (by unfold exitTime; rw [t61,t7]) rfl (by decide)
theorem sum70 : Processed 70 :=
  rowCheck 67 3 42 2905628 176448 3082076 (by decide) (by decide) (by decide +kernel)
    path2905628 (by unfold exitTime; rw [t67,t3]) rfl (by decide)
theorem sum72 : Processed 72 :=
  rowCheck 67 5 40 3298604 176544 3475148 (by decide) (by decide) (by decide +kernel)
    path3298604 (by unfold exitTime; rw [t67,t5]) rfl (by decide)
theorem sum74 : Processed 74 :=
  rowCheck 71 3 38 3543086 209144 3752230 (by decide) (by decide) (by decide +kernel)
    path3543086 (by unfold exitTime; rw [t71,t3]) rfl (by decide)
theorem sum76 : Processed 76 :=
  rowCheck 73 3 36 3825804 226964 4052768 (by decide) (by decide) (by decide +kernel)
    path3825804 (by unfold exitTime; rw [t73,t3]) rfl (by decide)
theorem sum78 : Processed 78 :=
  rowCheck 73 5 34 4328772 227060 4555832 (by decide) (by decide) (by decide +kernel)
    path4328772 (by unfold exitTime; rw [t73,t5]) rfl (by decide)
theorem sum80 : Processed 80 :=
  rowCheck 73 7 32 5123252 227244 5350496 (by decide) (by decide) (by decide +kernel)
    path5123252 (by unfold exitTime; rw [t73,t7]) rfl (by decide)
theorem sum82 : Processed 82 :=
  rowCheck 79 3 30 5442834 286294 5729128 (by decide) (by decide) (by decide +kernel)
    path5442834 (by unfold exitTime; rw [t79,t3]) rfl (by decide)
theorem sum84 : Processed 84 :=
  rowCheck 79 5 28 6074622 286390 6361012 (by decide) (by decide) (by decide +kernel)
    path6074622 (by unfold exitTime; rw [t79,t5]) rfl (by decide)
theorem sum86 : Processed 86 :=
  rowCheck 83 3 26 6467486 331136 6798622 (by decide) (by decide) (by decide +kernel)
    path6467486 (by unfold exitTime; rw [t83,t3]) rfl (by decide)
theorem sum88 : Processed 88 :=
  rowCheck 83 5 24 7262178 331232 7593410 (by decide) (by decide) (by decide +kernel)
    path7262178 (by unfold exitTime; rw [t83,t5]) rfl (by decide)
theorem sum90 : Processed 90 :=
  rowCheck 83 7 22 8368690 331416 8700106 (by decide) (by decide) (by decide +kernel)
    path8368690 (by unfold exitTime; rw [t83,t7]) rfl (by decide)
theorem sum92 : Processed 92 :=
  rowCheck 89 3 20 8830384 406746 9237130 (by decide) (by decide) (by decide +kernel)
    path8830384 (by unfold exitTime; rw [t89,t3]) rfl (by decide)
theorem sum94 : Processed 94 :=
  rowCheck 89 5 18 9841666 406842 10248508 (by decide) (by decide) (by decide +kernel)
    path9841666 (by unfold exitTime; rw [t89,t5]) rfl (by decide)
theorem sum96 : Processed 96 :=
  rowCheck 89 7 16 11231742 407026 11638768 (by decide) (by decide) (by decide +kernel)
    path11231742 (by unfold exitTime; rw [t89,t7]) rfl (by decide)

theorem through96 {s : ℕ} (lo : 4≤s) (hi : s≤96) (ev : s%2=0) : Processed s := by
  have e : s=4 ∨ s=6 ∨ s=8 ∨ s=10 ∨ s=12 ∨ s=14 ∨ s=16 ∨ s=18 ∨ s=20 ∨ s=22 ∨ s=24 ∨ s=26 ∨ s=28 ∨ s=30 ∨ s=32 ∨ s=34 ∨ s=36 ∨ s=38 ∨ s=40 ∨ s=42 ∨ s=44 ∨ s=46 ∨ s=48 ∨ s=50 ∨ s=52 ∨ s=54 ∨ s=56 ∨ s=58 ∨ s=60 ∨ s=62 ∨ s=64 ∨ s=66 ∨ s=68 ∨ s=70 ∨ s=72 ∨ s=74 ∨ s=76 ∨ s=78 ∨ s=80 ∨ s=82 ∨ s=84 ∨ s=86 ∨ s=88 ∨ s=90 ∨ s=92 ∨ s=94 ∨ s=96 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sum4
  · exact sum6
  · exact sum8
  · exact sum10
  · exact sum12
  · exact sum14
  · exact sum16
  · exact sum18
  · exact sum20
  · exact sum22
  · exact sum24
  · exact sum26
  · exact sum28
  · exact sum30
  · exact sum32
  · exact sum34
  · exact sum36
  · exact sum38
  · exact sum40
  · exact sum42
  · exact sum44
  · exact sum46
  · exact sum48
  · exact sum50
  · exact sum52
  · exact sum54
  · exact sum56
  · exact sum58
  · exact sum60
  · exact sum62
  · exact sum64
  · exact sum66
  · exact sum68
  · exact sum70
  · exact sum72
  · exact sum74
  · exact sum76
  · exact sum78
  · exact sum80
  · exact sum82
  · exact sum84
  · exact sum86
  · exact sum88
  · exact sum90
  · exact sum92
  · exact sum94
  · exact sum96

end TM17.Long.Checked
#print axioms TM17.Long.Checked.through96
