import LongMetric
import LongTail
/-! Regenerate with route.py. Each time, tape, and transition is checked
by the kernel. Three anomalous continuations are verified with the arbitrary-tail lemmas. -/
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
namespace TM17.Long.Checked
open Split (testTime mark)
def start : Tape 17 := R 0 (zero 3 []) (zero (7+108) [])
def entry (p q k z : ℕ) := pairZ p q [] (one k (zero z []))
def report (p q k z : ℕ) := testingZ p q [] (one k (zero z []))

theorem primeMove (p q k z t : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (eq : exitTime p q = t) :
    Go table t (entry p q k z) (report p q k z) :=
  (exitZ hp hq [] _).time eq

theorem mergeMove (p q z t : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (eq : mergeTime p q = t) :
    Go table t (entry p q 0 (z+2)) (entry (p+q) 2 0 z) :=
  (doubleZ hp hq [] _).time eq

theorem leftMove (p q k z t : ℕ) (hp : 2≤p) (h : ¬Nat.Prime p)
    (eq : leftTime p = t) :
    Go table t (entry p q k z) (entry (p-1) (q+1) k z) :=
  (leftPairZ hp h q [] _).time eq

theorem rightMove (p q k z t : ℕ) (hp : Nat.Prime p) (hq : 2≤q) (h : ¬Nat.Prime q)
    (eq : rightTime p q = t) :
    Go table t (entry p q k z) (entry (p-1) q (k+1) z) :=
  (rightZ hp hq h [] _).time eq

theorem appendStep {a b c : Tape 17} {m n : ℕ}
    (h : Go table m a b) (g : Go table n b c) (i : ℕ) (e : m+n=i) :
    Go table i a c := (h.plus g).time e

theorem bootPart : Go table 69 start (entry 2 2 0 108) := bootAnyZ [] (zero 108 [])

private theorem jump113 : Go table 44 (entry 2 2 0 108) (entry 4 2 0 106) :=
  mergeMove 2 2 106 44 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t2])
theorem path113 : Go table 113 start (entry 4 2 0 106) :=
  appendStep bootPart jump113 113 rfl
private theorem jump164 : Go table 51 (entry 4 2 0 106) (entry 3 3 0 106) :=
  leftMove 4 2 0 106 51 (by decide) (by decide) (by unfold leftTime; rw [t4,z4])
theorem path164 : Go table 164 start (entry 3 3 0 106) :=
  appendStep path113 jump164 164 rfl
private theorem jump257 : Go table 93 (entry 3 3 0 106) (entry 6 2 0 104) :=
  mergeMove 3 3 104 93 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t3])
theorem path257 : Go table 257 start (entry 6 2 0 104) :=
  appendStep path164 jump257 257 rfl
private theorem jump364 : Go table 107 (entry 6 2 0 104) (entry 5 3 0 104) :=
  leftMove 6 2 0 104 107 (by decide) (by decide) (by unfold leftTime; rw [t6,z6])
theorem path364 : Go table 364 start (entry 5 3 0 104) :=
  appendStep path257 jump364 364 rfl
private theorem jump555 : Go table 191 (entry 5 3 0 104) (entry 8 2 0 102) :=
  mergeMove 5 3 102 191 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t5,t3])
theorem path555 : Go table 555 start (entry 8 2 0 102) :=
  appendStep path364 jump555 555 rfl
private theorem jump750 : Go table 195 (entry 8 2 0 102) (entry 7 3 0 102) :=
  leftMove 8 2 0 102 195 (by decide) (by decide) (by unfold leftTime; rw [t8,z8])
theorem path750 : Go table 750 start (entry 7 3 0 102) :=
  appendStep path555 jump750 750 rfl
private theorem jump1127 : Go table 377 (entry 7 3 0 102) (entry 10 2 0 100) :=
  mergeMove 7 3 100 377 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t7,t3])
theorem path1127 : Go table 1127 start (entry 10 2 0 100) :=
  appendStep path750 jump1127 1127 rfl
private theorem jump1450 : Go table 323 (entry 10 2 0 100) (entry 9 3 0 100) :=
  leftMove 10 2 0 100 323 (by decide) (by decide) (by unfold leftTime; rw [t10,z10])
theorem path1450 : Go table 1450 start (entry 9 3 0 100) :=
  appendStep path1127 jump1450 1450 rfl
private theorem jump1835 : Go table 385 (entry 9 3 0 100) (entry 8 4 0 100) :=
  leftMove 9 3 0 100 385 (by decide) (by decide) (by unfold leftTime; rw [t9,z9])
theorem path1835 : Go table 1835 start (entry 8 4 0 100) :=
  appendStep path1450 jump1835 1835 rfl
private theorem jump2030 : Go table 195 (entry 8 4 0 100) (entry 7 5 0 100) :=
  leftMove 8 4 0 100 195 (by decide) (by decide) (by unfold leftTime; rw [t8,z8])
theorem path2030 : Go table 2030 start (entry 7 5 0 100) :=
  appendStep path1835 jump2030 2030 rfl
private theorem jump2507 : Go table 477 (entry 7 5 0 100) (entry 12 2 0 98) :=
  mergeMove 7 5 98 477 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t7,t5])
theorem path2507 : Go table 2507 start (entry 12 2 0 98) :=
  appendStep path2030 jump2507 2507 rfl
private theorem jump3006 : Go table 499 (entry 12 2 0 98) (entry 11 3 0 98) :=
  leftMove 12 2 0 98 499 (by decide) (by decide) (by unfold leftTime; rw [t12,z12])
theorem path3006 : Go table 3006 start (entry 11 3 0 98) :=
  appendStep path2507 jump3006 3006 rfl
private theorem jump4119 : Go table 1113 (entry 11 3 0 98) (entry 14 2 0 96) :=
  mergeMove 11 3 96 1113 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t11,t3])
theorem path4119 : Go table 4119 start (entry 14 2 0 96) :=
  appendStep path3006 jump4119 4119 rfl
private theorem jump4850 : Go table 731 (entry 14 2 0 96) (entry 13 3 0 96) :=
  leftMove 14 2 0 96 731 (by decide) (by decide) (by unfold leftTime; rw [t14,z14])
theorem path4850 : Go table 4850 start (entry 13 3 0 96) :=
  appendStep path4119 jump4850 4850 rfl
private theorem jump6569 : Go table 1719 (entry 13 3 0 96) (entry 16 2 0 94) :=
  mergeMove 13 3 94 1719 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t13,t3])
theorem path6569 : Go table 6569 start (entry 16 2 0 94) :=
  appendStep path4850 jump6569 6569 rfl
private theorem jump7596 : Go table 1027 (entry 16 2 0 94) (entry 15 3 0 94) :=
  leftMove 16 2 0 94 1027 (by decide) (by decide) (by unfold leftTime; rw [t16,z16])
theorem path7596 : Go table 7596 start (entry 15 3 0 94) :=
  appendStep path6569 jump7596 7596 rfl
private theorem jump8965 : Go table 1369 (entry 15 3 0 94) (entry 14 4 0 94) :=
  leftMove 15 3 0 94 1369 (by decide) (by decide) (by unfold leftTime; rw [t15,z15])
theorem path8965 : Go table 8965 start (entry 14 4 0 94) :=
  appendStep path7596 jump8965 8965 rfl
private theorem jump9696 : Go table 731 (entry 14 4 0 94) (entry 13 5 0 94) :=
  leftMove 14 4 0 94 731 (by decide) (by decide) (by unfold leftTime; rw [t14,z14])
theorem path9696 : Go table 9696 start (entry 13 5 0 94) :=
  appendStep path8965 jump9696 9696 rfl
private theorem jump11515 : Go table 1819 (entry 13 5 0 94) (entry 18 2 0 92) :=
  mergeMove 13 5 92 1819 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t13,t5])
theorem path11515 : Go table 11515 start (entry 18 2 0 92) :=
  appendStep path9696 jump11515 11515 rfl
private theorem jump12910 : Go table 1395 (entry 18 2 0 92) (entry 17 3 0 92) :=
  leftMove 18 2 0 92 1395 (by decide) (by decide) (by unfold leftTime; rw [t18,z18])
theorem path12910 : Go table 12910 start (entry 17 3 0 92) :=
  appendStep path11515 jump12910 12910 rfl
private theorem jump16437 : Go table 3527 (entry 17 3 0 92) (entry 20 2 0 90) :=
  mergeMove 17 3 90 3527 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t17,t3])
theorem path16437 : Go table 16437 start (entry 20 2 0 90) :=
  appendStep path12910 jump16437 16437 rfl
private theorem jump18280 : Go table 1843 (entry 20 2 0 90) (entry 19 3 0 90) :=
  leftMove 20 2 0 90 1843 (by decide) (by decide) (by unfold leftTime; rw [t20,z20])
theorem path18280 : Go table 18280 start (entry 19 3 0 90) :=
  appendStep path16437 jump18280 18280 rfl
private theorem jump23063 : Go table 4783 (entry 19 3 0 90) (entry 22 2 0 88) :=
  mergeMove 19 3 88 4783 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t19,t3])
theorem path23063 : Go table 23063 start (entry 22 2 0 88) :=
  appendStep path18280 jump23063 23063 rfl
private theorem jump25442 : Go table 2379 (entry 22 2 0 88) (entry 21 3 0 88) :=
  leftMove 22 2 0 88 2379 (by decide) (by decide) (by unfold leftTime; rw [t22,z22])
theorem path25442 : Go table 25442 start (entry 21 3 0 88) :=
  appendStep path23063 jump25442 25442 rfl
private theorem jump28785 : Go table 3343 (entry 21 3 0 88) (entry 20 4 0 88) :=
  leftMove 21 3 0 88 3343 (by decide) (by decide) (by unfold leftTime; rw [t21,z21])
theorem path28785 : Go table 28785 start (entry 20 4 0 88) :=
  appendStep path25442 jump28785 28785 rfl
private theorem jump30628 : Go table 1843 (entry 20 4 0 88) (entry 19 5 0 88) :=
  leftMove 20 4 0 88 1843 (by decide) (by decide) (by unfold leftTime; rw [t20,z20])
theorem path30628 : Go table 30628 start (entry 19 5 0 88) :=
  appendStep path28785 jump30628 30628 rfl
private theorem jump35511 : Go table 4883 (entry 19 5 0 88) (entry 24 2 0 86) :=
  mergeMove 19 5 86 4883 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t19,t5])
theorem path35511 : Go table 35511 start (entry 24 2 0 86) :=
  appendStep path30628 jump35511 35511 rfl
private theorem jump38522 : Go table 3011 (entry 24 2 0 86) (entry 23 3 0 86) :=
  leftMove 24 2 0 86 3011 (by decide) (by decide) (by unfold leftTime; rw [t24,z24])
theorem path38522 : Go table 38522 start (entry 23 3 0 86) :=
  appendStep path35511 jump38522 38522 rfl
private theorem jump46657 : Go table 8135 (entry 23 3 0 86) (entry 26 2 0 84) :=
  mergeMove 23 3 84 8135 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t23,t3])
theorem path46657 : Go table 46657 start (entry 26 2 0 84) :=
  appendStep path38522 jump46657 46657 rfl
private theorem jump50404 : Go table 3747 (entry 26 2 0 84) (entry 25 3 0 84) :=
  leftMove 26 2 0 84 3747 (by decide) (by decide) (by unfold leftTime; rw [t26,z26])
theorem path50404 : Go table 50404 start (entry 25 3 0 84) :=
  appendStep path46657 jump50404 50404 rfl
private theorem jump57763 : Go table 7359 (entry 25 3 0 84) (entry 24 4 0 84) :=
  leftMove 25 3 0 84 7359 (by decide) (by decide) (by unfold leftTime; rw [t25,z25])
theorem path57763 : Go table 57763 start (entry 24 4 0 84) :=
  appendStep path50404 jump57763 57763 rfl
private theorem jump60774 : Go table 3011 (entry 24 4 0 84) (entry 23 5 0 84) :=
  leftMove 24 4 0 84 3011 (by decide) (by decide) (by unfold leftTime; rw [t24,z24])
theorem path60774 : Go table 60774 start (entry 23 5 0 84) :=
  appendStep path57763 jump60774 60774 rfl
private theorem jump69009 : Go table 8235 (entry 23 5 0 84) (entry 28 2 0 82) :=
  mergeMove 23 5 82 8235 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t23,t5])
theorem path69009 : Go table 69009 start (entry 28 2 0 82) :=
  appendStep path60774 jump69009 69009 rfl
private theorem jump73604 : Go table 4595 (entry 28 2 0 82) (entry 27 3 0 82) :=
  leftMove 28 2 0 82 4595 (by decide) (by decide) (by unfold leftTime; rw [t28,z28])
theorem path73604 : Go table 73604 start (entry 27 3 0 82) :=
  appendStep path69009 jump73604 73604 rfl
private theorem jump80259 : Go table 6655 (entry 27 3 0 82) (entry 26 4 0 82) :=
  leftMove 27 3 0 82 6655 (by decide) (by decide) (by unfold leftTime; rw [t27,z27])
theorem path80259 : Go table 80259 start (entry 26 4 0 82) :=
  appendStep path73604 jump80259 80259 rfl
private theorem jump84006 : Go table 3747 (entry 26 4 0 82) (entry 25 5 0 82) :=
  leftMove 26 4 0 82 3747 (by decide) (by decide) (by unfold leftTime; rw [t26,z26])
theorem path84006 : Go table 84006 start (entry 25 5 0 82) :=
  appendStep path80259 jump84006 84006 rfl
private theorem jump91365 : Go table 7359 (entry 25 5 0 82) (entry 24 6 0 82) :=
  leftMove 25 5 0 82 7359 (by decide) (by decide) (by unfold leftTime; rw [t25,z25])
theorem path91365 : Go table 91365 start (entry 24 6 0 82) :=
  appendStep path84006 jump91365 91365 rfl
private theorem jump94376 : Go table 3011 (entry 24 6 0 82) (entry 23 7 0 82) :=
  leftMove 24 6 0 82 3011 (by decide) (by decide) (by unfold leftTime; rw [t24,z24])
theorem path94376 : Go table 94376 start (entry 23 7 0 82) :=
  appendStep path91365 jump94376 94376 rfl
private theorem jump102799 : Go table 8423 (entry 23 7 0 82) (entry 30 2 0 80) :=
  mergeMove 23 7 80 8423 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t23,t7])
theorem path102799 : Go table 102799 start (entry 30 2 0 80) :=
  appendStep path94376 jump102799 102799 rfl
private theorem jump108362 : Go table 5563 (entry 30 2 0 80) (entry 29 3 0 80) :=
  leftMove 30 2 0 80 5563 (by decide) (by decide) (by unfold leftTime; rw [t30,z30])
theorem path108362 : Go table 108362 start (entry 29 3 0 80) :=
  appendStep path102799 jump108362 108362 rfl
private theorem jump124013 : Go table 15651 (entry 29 3 0 80) (entry 32 2 0 78) :=
  mergeMove 29 3 78 15651 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t29,t3])
theorem path124013 : Go table 124013 start (entry 32 2 0 78) :=
  appendStep path108362 jump124013 124013 rfl
private theorem jump130672 : Go table 6659 (entry 32 2 0 78) (entry 31 3 0 78) :=
  leftMove 32 2 0 78 6659 (by decide) (by decide) (by unfold leftTime; rw [t32,z32])
theorem path130672 : Go table 130672 start (entry 31 3 0 78) :=
  appendStep path124013 jump130672 130672 rfl
private theorem jump149601 : Go table 18929 (entry 31 3 0 78) (entry 34 2 0 76) :=
  mergeMove 31 3 76 18929 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t31,t3])
theorem path149601 : Go table 149601 start (entry 34 2 0 76) :=
  appendStep path130672 jump149601 149601 rfl
private theorem jump157492 : Go table 7891 (entry 34 2 0 76) (entry 33 3 0 76) :=
  leftMove 34 2 0 76 7891 (by decide) (by decide) (by unfold leftTime; rw [t34,z34])
theorem path157492 : Go table 157492 start (entry 33 3 0 76) :=
  appendStep path149601 jump157492 157492 rfl
private theorem jump169145 : Go table 11653 (entry 33 3 0 76) (entry 32 4 0 76) :=
  leftMove 33 3 0 76 11653 (by decide) (by decide) (by unfold leftTime; rw [t33,z33])
theorem path169145 : Go table 169145 start (entry 32 4 0 76) :=
  appendStep path157492 jump169145 169145 rfl
private theorem jump175804 : Go table 6659 (entry 32 4 0 76) (entry 31 5 0 76) :=
  leftMove 32 4 0 76 6659 (by decide) (by decide) (by unfold leftTime; rw [t32,z32])
theorem path175804 : Go table 175804 start (entry 31 5 0 76) :=
  appendStep path169145 jump175804 175804 rfl
private theorem jump194833 : Go table 19029 (entry 31 5 0 76) (entry 36 2 0 74) :=
  mergeMove 31 5 74 19029 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t31,t5])
theorem path194833 : Go table 194833 start (entry 36 2 0 74) :=
  appendStep path175804 jump194833 194833 rfl
private theorem jump204100 : Go table 9267 (entry 36 2 0 74) (entry 35 3 0 74) :=
  leftMove 36 2 0 74 9267 (by decide) (by decide) (by unfold leftTime; rw [t36,z36])
theorem path204100 : Go table 204100 start (entry 35 3 0 74) :=
  appendStep path194833 jump204100 204100 rfl
private theorem jump222935 : Go table 18835 (entry 35 3 0 74) (entry 34 4 0 74) :=
  leftMove 35 3 0 74 18835 (by decide) (by decide) (by unfold leftTime; rw [t35,z35])
theorem path222935 : Go table 222935 start (entry 34 4 0 74) :=
  appendStep path204100 jump222935 222935 rfl
private theorem jump230826 : Go table 7891 (entry 34 4 0 74) (entry 33 5 0 74) :=
  leftMove 34 4 0 74 7891 (by decide) (by decide) (by unfold leftTime; rw [t34,z34])
theorem path230826 : Go table 230826 start (entry 33 5 0 74) :=
  appendStep path222935 jump230826 230826 rfl
private theorem jump242479 : Go table 11653 (entry 33 5 0 74) (entry 32 6 0 74) :=
  leftMove 33 5 0 74 11653 (by decide) (by decide) (by unfold leftTime; rw [t33,z33])
theorem path242479 : Go table 242479 start (entry 32 6 0 74) :=
  appendStep path230826 jump242479 242479 rfl
private theorem jump249138 : Go table 6659 (entry 32 6 0 74) (entry 31 7 0 74) :=
  leftMove 32 6 0 74 6659 (by decide) (by decide) (by unfold leftTime; rw [t32,z32])
theorem path249138 : Go table 249138 start (entry 31 7 0 74) :=
  appendStep path242479 jump249138 249138 rfl
private theorem jump268355 : Go table 19217 (entry 31 7 0 74) (entry 38 2 0 72) :=
  mergeMove 31 7 72 19217 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t31,t7])
theorem path268355 : Go table 268355 start (entry 38 2 0 72) :=
  appendStep path249138 jump268355 268355 rfl
private theorem jump279150 : Go table 10795 (entry 38 2 0 72) (entry 37 3 0 72) :=
  leftMove 38 2 0 72 10795 (by decide) (by decide) (by unfold leftTime; rw [t38,z38])
theorem path279150 : Go table 279150 start (entry 37 3 0 72) :=
  appendStep path268355 jump279150 279150 rfl
private theorem jump310583 : Go table 31433 (entry 37 3 0 72) (entry 40 2 0 70) :=
  mergeMove 37 3 70 31433 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t37,t3])
theorem path310583 : Go table 310583 start (entry 40 2 0 70) :=
  appendStep path279150 jump310583 310583 rfl
private theorem jump323066 : Go table 12483 (entry 40 2 0 70) (entry 39 3 0 70) :=
  leftMove 40 2 0 70 12483 (by decide) (by decide) (by unfold leftTime; rw [t40,z40])
theorem path323066 : Go table 323066 start (entry 39 3 0 70) :=
  appendStep path310583 jump323066 323066 rfl
private theorem jump341751 : Go table 18685 (entry 39 3 0 70) (entry 38 4 0 70) :=
  leftMove 39 3 0 70 18685 (by decide) (by decide) (by unfold leftTime; rw [t39,z39])
theorem path341751 : Go table 341751 start (entry 38 4 0 70) :=
  appendStep path323066 jump341751 341751 rfl
private theorem jump352546 : Go table 10795 (entry 38 4 0 70) (entry 37 5 0 70) :=
  leftMove 38 4 0 70 10795 (by decide) (by decide) (by unfold leftTime; rw [t38,z38])
theorem path352546 : Go table 352546 start (entry 37 5 0 70) :=
  appendStep path341751 jump352546 352546 rfl
private theorem jump384079 : Go table 31533 (entry 37 5 0 70) (entry 42 2 0 68) :=
  mergeMove 37 5 68 31533 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t37,t5])
theorem path384079 : Go table 384079 start (entry 42 2 0 68) :=
  appendStep path352546 jump384079 384079 rfl
private theorem jump398418 : Go table 14339 (entry 42 2 0 68) (entry 41 3 0 68) :=
  leftMove 42 2 0 68 14339 (by decide) (by decide) (by unfold leftTime; rw [t42,z42])
theorem path398418 : Go table 398418 start (entry 41 3 0 68) :=
  appendStep path384079 jump398418 398418 rfl
private theorem jump440663 : Go table 42245 (entry 41 3 0 68) (entry 44 2 0 66) :=
  mergeMove 41 3 66 42245 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t41,t3])
theorem path440663 : Go table 440663 start (entry 44 2 0 66) :=
  appendStep path398418 jump440663 440663 rfl
private theorem jump457034 : Go table 16371 (entry 44 2 0 66) (entry 43 3 0 66) :=
  leftMove 44 2 0 66 16371 (by decide) (by decide) (by unfold leftTime; rw [t44,z44])
theorem path457034 : Go table 457034 start (entry 43 3 0 66) :=
  appendStep path440663 jump457034 457034 rfl
private theorem jump505525 : Go table 48491 (entry 43 3 0 66) (entry 46 2 0 64) :=
  mergeMove 43 3 64 48491 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t43,t3])
theorem path505525 : Go table 505525 start (entry 46 2 0 64) :=
  appendStep path457034 jump505525 505525 rfl
private theorem jump524112 : Go table 18587 (entry 46 2 0 64) (entry 45 3 0 64) :=
  leftMove 46 2 0 64 18587 (by decide) (by decide) (by unfold leftTime; rw [t46,z46])
theorem path524112 : Go table 524112 start (entry 45 3 0 64) :=
  appendStep path505525 jump524112 524112 rfl
private theorem jump552211 : Go table 28099 (entry 45 3 0 64) (entry 44 4 0 64) :=
  leftMove 45 3 0 64 28099 (by decide) (by decide) (by unfold leftTime; rw [t45,z45])
theorem path552211 : Go table 552211 start (entry 44 4 0 64) :=
  appendStep path524112 jump552211 552211 rfl
private theorem jump568582 : Go table 16371 (entry 44 4 0 64) (entry 43 5 0 64) :=
  leftMove 44 4 0 64 16371 (by decide) (by decide) (by unfold leftTime; rw [t44,z44])
theorem path568582 : Go table 568582 start (entry 43 5 0 64) :=
  appendStep path552211 jump568582 568582 rfl
private theorem jump617173 : Go table 48591 (entry 43 5 0 64) (entry 48 2 0 62) :=
  mergeMove 43 5 62 48591 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t43,t5])
theorem path617173 : Go table 617173 start (entry 48 2 0 62) :=
  appendStep path568582 jump617173 617173 rfl
private theorem jump638168 : Go table 20995 (entry 48 2 0 62) (entry 47 3 0 62) :=
  leftMove 48 2 0 62 20995 (by decide) (by decide) (by unfold leftTime; rw [t48,z48])
theorem path638168 : Go table 638168 start (entry 47 3 0 62) :=
  appendStep path617173 jump638168 638168 rfl
private theorem jump700915 : Go table 62747 (entry 47 3 0 62) (entry 50 2 0 60) :=
  mergeMove 47 3 60 62747 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t47,t3])
theorem path700915 : Go table 700915 start (entry 50 2 0 60) :=
  appendStep path638168 jump700915 700915 rfl
private theorem jump724518 : Go table 23603 (entry 50 2 0 60) (entry 49 3 0 60) :=
  leftMove 50 2 0 60 23603 (by decide) (by decide) (by unfold leftTime; rw [t50,z50])
theorem path724518 : Go table 724518 start (entry 49 3 0 60) :=
  appendStep path700915 jump724518 724518 rfl
private theorem jump780053 : Go table 55535 (entry 49 3 0 60) (entry 48 4 0 60) :=
  leftMove 49 3 0 60 55535 (by decide) (by decide) (by unfold leftTime; rw [t49,z49])
theorem path780053 : Go table 780053 start (entry 48 4 0 60) :=
  appendStep path724518 jump780053 780053 rfl
private theorem jump801048 : Go table 20995 (entry 48 4 0 60) (entry 47 5 0 60) :=
  leftMove 48 4 0 60 20995 (by decide) (by decide) (by unfold leftTime; rw [t48,z48])
theorem path801048 : Go table 801048 start (entry 47 5 0 60) :=
  appendStep path780053 jump801048 801048 rfl
private theorem jump863895 : Go table 62847 (entry 47 5 0 60) (entry 52 2 0 58) :=
  mergeMove 47 5 58 62847 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t47,t5])
theorem path863895 : Go table 863895 start (entry 52 2 0 58) :=
  appendStep path801048 jump863895 863895 rfl
private theorem jump890314 : Go table 26419 (entry 52 2 0 58) (entry 51 3 0 58) :=
  leftMove 52 2 0 58 26419 (by decide) (by decide) (by unfold leftTime; rw [t52,z52])
theorem path890314 : Go table 890314 start (entry 51 3 0 58) :=
  appendStep path863895 jump890314 890314 rfl
private theorem jump930557 : Go table 40243 (entry 51 3 0 58) (entry 50 4 0 58) :=
  leftMove 51 3 0 58 40243 (by decide) (by decide) (by unfold leftTime; rw [t51,z51])
theorem path930557 : Go table 930557 start (entry 50 4 0 58) :=
  appendStep path890314 jump930557 930557 rfl
private theorem jump954160 : Go table 23603 (entry 50 4 0 58) (entry 49 5 0 58) :=
  leftMove 50 4 0 58 23603 (by decide) (by decide) (by unfold leftTime; rw [t50,z50])
theorem path954160 : Go table 954160 start (entry 49 5 0 58) :=
  appendStep path930557 jump954160 954160 rfl
private theorem jump1009695 : Go table 55535 (entry 49 5 0 58) (entry 48 6 0 58) :=
  leftMove 49 5 0 58 55535 (by decide) (by decide) (by unfold leftTime; rw [t49,z49])
theorem path1009695 : Go table 1009695 start (entry 48 6 0 58) :=
  appendStep path954160 jump1009695 1009695 rfl
private theorem jump1030690 : Go table 20995 (entry 48 6 0 58) (entry 47 7 0 58) :=
  leftMove 48 6 0 58 20995 (by decide) (by decide) (by unfold leftTime; rw [t48,z48])
theorem path1030690 : Go table 1030690 start (entry 47 7 0 58) :=
  appendStep path1009695 jump1030690 1030690 rfl
private theorem jump1093725 : Go table 63035 (entry 47 7 0 58) (entry 54 2 0 56) :=
  mergeMove 47 7 56 63035 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t47,t7])
theorem path1093725 : Go table 1093725 start (entry 54 2 0 56) :=
  appendStep path1030690 jump1093725 1093725 rfl
private theorem jump1123176 : Go table 29451 (entry 54 2 0 56) (entry 53 3 0 56) :=
  leftMove 54 2 0 56 29451 (by decide) (by decide) (by unfold leftTime; rw [t54,z54])
theorem path1123176 : Go table 1123176 start (entry 53 3 0 56) :=
  appendStep path1093725 jump1123176 1123176 rfl
private theorem jump1212177 : Go table 89001 (entry 53 3 0 56) (entry 56 2 0 54) :=
  mergeMove 53 3 54 89001 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t53,t3])
theorem path1212177 : Go table 1212177 start (entry 56 2 0 54) :=
  appendStep path1123176 jump1212177 1212177 rfl
private theorem jump1244884 : Go table 32707 (entry 56 2 0 54) (entry 55 3 0 54) :=
  leftMove 56 2 0 54 32707 (by decide) (by decide) (by unfold leftTime; rw [t56,z56])
theorem path1244884 : Go table 1244884 start (entry 55 3 0 54) :=
  appendStep path1212177 jump1244884 1244884 rfl
private theorem jump1313451 : Go table 68567 (entry 55 3 0 54) (entry 54 4 0 54) :=
  leftMove 55 3 0 54 68567 (by decide) (by decide) (by unfold leftTime; rw [t55,z55])
theorem path1313451 : Go table 1313451 start (entry 54 4 0 54) :=
  appendStep path1244884 jump1313451 1313451 rfl
private theorem jump1342902 : Go table 29451 (entry 54 4 0 54) (entry 53 5 0 54) :=
  leftMove 54 4 0 54 29451 (by decide) (by decide) (by unfold leftTime; rw [t54,z54])
theorem path1342902 : Go table 1342902 start (entry 53 5 0 54) :=
  appendStep path1313451 jump1342902 1342902 rfl
private theorem jump1432003 : Go table 89101 (entry 53 5 0 54) (entry 58 2 0 52) :=
  mergeMove 53 5 52 89101 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t53,t5])
theorem path1432003 : Go table 1432003 start (entry 58 2 0 52) :=
  appendStep path1342902 jump1432003 1432003 rfl
private theorem jump1468198 : Go table 36195 (entry 58 2 0 52) (entry 57 3 0 52) :=
  leftMove 58 2 0 52 36195 (by decide) (by decide) (by unfold leftTime; rw [t58,z58])
theorem path1468198 : Go table 1468198 start (entry 57 3 0 52) :=
  appendStep path1432003 jump1468198 1468198 rfl
private theorem jump1523663 : Go table 55465 (entry 57 3 0 52) (entry 56 4 0 52) :=
  leftMove 57 3 0 52 55465 (by decide) (by decide) (by unfold leftTime; rw [t57,z57])
theorem path1523663 : Go table 1523663 start (entry 56 4 0 52) :=
  appendStep path1468198 jump1523663 1523663 rfl
private theorem jump1556370 : Go table 32707 (entry 56 4 0 52) (entry 55 5 0 52) :=
  leftMove 56 4 0 52 32707 (by decide) (by decide) (by unfold leftTime; rw [t56,z56])
theorem path1556370 : Go table 1556370 start (entry 55 5 0 52) :=
  appendStep path1523663 jump1556370 1556370 rfl
private theorem jump1624937 : Go table 68567 (entry 55 5 0 52) (entry 54 6 0 52) :=
  leftMove 55 5 0 52 68567 (by decide) (by decide) (by unfold leftTime; rw [t55,z55])
theorem path1624937 : Go table 1624937 start (entry 54 6 0 52) :=
  appendStep path1556370 jump1624937 1624937 rfl
private theorem jump1654388 : Go table 29451 (entry 54 6 0 52) (entry 53 7 0 52) :=
  leftMove 54 6 0 52 29451 (by decide) (by decide) (by unfold leftTime; rw [t54,z54])
theorem path1654388 : Go table 1654388 start (entry 53 7 0 52) :=
  appendStep path1624937 jump1654388 1654388 rfl
private theorem jump1743677 : Go table 89289 (entry 53 7 0 52) (entry 60 2 0 50) :=
  mergeMove 53 7 50 89289 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t53,t7])
theorem path1743677 : Go table 1743677 start (entry 60 2 0 50) :=
  appendStep path1654388 jump1743677 1743677 rfl
private theorem jump1783600 : Go table 39923 (entry 60 2 0 50) (entry 59 3 0 50) :=
  leftMove 60 2 0 50 39923 (by decide) (by decide) (by unfold leftTime; rw [t60,z60])
theorem path1783600 : Go table 1783600 start (entry 59 3 0 50) :=
  appendStep path1743677 jump1783600 1783600 rfl
private theorem jump1905303 : Go table 121703 (entry 59 3 0 50) (entry 62 2 0 48) :=
  mergeMove 59 3 48 121703 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t59,t3])
theorem path1905303 : Go table 1905303 start (entry 62 2 0 48) :=
  appendStep path1783600 jump1905303 1905303 rfl
private theorem jump1949202 : Go table 43899 (entry 62 2 0 48) (entry 61 3 0 48) :=
  leftMove 62 2 0 48 43899 (by decide) (by decide) (by unfold leftTime; rw [t62,z62])
theorem path1949202 : Go table 1949202 start (entry 61 3 0 48) :=
  appendStep path1905303 jump1949202 1949202 rfl
private theorem jump2083367 : Go table 134165 (entry 61 3 0 48) (entry 64 2 0 46) :=
  mergeMove 61 3 46 134165 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t61,t3])
theorem path2083367 : Go table 2083367 start (entry 64 2 0 46) :=
  appendStep path1949202 jump2083367 2083367 rfl
private theorem jump2131498 : Go table 48131 (entry 64 2 0 46) (entry 63 3 0 46) :=
  leftMove 64 2 0 46 48131 (by decide) (by decide) (by unfold leftTime; rw [t64,z64])
theorem path2131498 : Go table 2131498 start (entry 63 3 0 46) :=
  appendStep path2083367 jump2131498 2131498 rfl
private theorem jump2205611 : Go table 74113 (entry 63 3 0 46) (entry 62 4 0 46) :=
  leftMove 63 3 0 46 74113 (by decide) (by decide) (by unfold leftTime; rw [t63,z63])
theorem path2205611 : Go table 2205611 start (entry 62 4 0 46) :=
  appendStep path2131498 jump2205611 2205611 rfl
private theorem jump2249510 : Go table 43899 (entry 62 4 0 46) (entry 61 5 0 46) :=
  leftMove 62 4 0 46 43899 (by decide) (by decide) (by unfold leftTime; rw [t62,z62])
theorem path2249510 : Go table 2249510 start (entry 61 5 0 46) :=
  appendStep path2205611 jump2249510 2249510 rfl
private theorem jump2383775 : Go table 134265 (entry 61 5 0 46) (entry 66 2 0 44) :=
  mergeMove 61 5 44 134265 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t61,t5])
theorem path2383775 : Go table 2383775 start (entry 66 2 0 44) :=
  appendStep path2249510 jump2383775 2383775 rfl
private theorem jump2436402 : Go table 52627 (entry 66 2 0 44) (entry 65 3 0 44) :=
  leftMove 66 2 0 44 52627 (by decide) (by decide) (by unfold leftTime; rw [t66,z66])
theorem path2436402 : Go table 2436402 start (entry 65 3 0 44) :=
  appendStep path2383775 jump2436402 2436402 rfl
private theorem jump2547637 : Go table 111235 (entry 65 3 0 44) (entry 64 4 0 44) :=
  leftMove 65 3 0 44 111235 (by decide) (by decide) (by unfold leftTime; rw [t65,z65])
theorem path2547637 : Go table 2547637 start (entry 64 4 0 44) :=
  appendStep path2436402 jump2547637 2547637 rfl
private theorem jump2595768 : Go table 48131 (entry 64 4 0 44) (entry 63 5 0 44) :=
  leftMove 64 4 0 44 48131 (by decide) (by decide) (by unfold leftTime; rw [t64,z64])
theorem path2595768 : Go table 2595768 start (entry 63 5 0 44) :=
  appendStep path2547637 jump2595768 2595768 rfl
private theorem jump2669881 : Go table 74113 (entry 63 5 0 44) (entry 62 6 0 44) :=
  leftMove 63 5 0 44 74113 (by decide) (by decide) (by unfold leftTime; rw [t63,z63])
theorem path2669881 : Go table 2669881 start (entry 62 6 0 44) :=
  appendStep path2595768 jump2669881 2669881 rfl
private theorem jump2713780 : Go table 43899 (entry 62 6 0 44) (entry 61 7 0 44) :=
  leftMove 62 6 0 44 43899 (by decide) (by decide) (by unfold leftTime; rw [t62,z62])
theorem path2713780 : Go table 2713780 start (entry 61 7 0 44) :=
  appendStep path2669881 jump2713780 2713780 rfl
private theorem jump2848233 : Go table 134453 (entry 61 7 0 44) (entry 68 2 0 42) :=
  mergeMove 61 7 42 134453 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t61,t7])
theorem path2848233 : Go table 2848233 start (entry 68 2 0 42) :=
  appendStep path2713780 jump2848233 2848233 rfl
private theorem jump2905628 : Go table 57395 (entry 68 2 0 42) (entry 67 3 0 42) :=
  leftMove 68 2 0 42 57395 (by decide) (by decide) (by unfold leftTime; rw [t68,z68])
theorem path2905628 : Go table 2905628 start (entry 67 3 0 42) :=
  appendStep path2848233 jump2905628 2905628 rfl
private theorem jump3082231 : Go table 176603 (entry 67 3 0 42) (entry 70 2 0 40) :=
  mergeMove 67 3 40 176603 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t67,t3])
theorem path3082231 : Go table 3082231 start (entry 70 2 0 40) :=
  appendStep path2905628 jump3082231 3082231 rfl
private theorem jump3144674 : Go table 62443 (entry 70 2 0 40) (entry 69 3 0 40) :=
  leftMove 70 2 0 40 62443 (by decide) (by decide) (by unfold leftTime; rw [t70,z70])
theorem path3144674 : Go table 3144674 start (entry 69 3 0 40) :=
  appendStep path3082231 jump3144674 3144674 rfl
private theorem jump3241209 : Go table 96535 (entry 69 3 0 40) (entry 68 4 0 40) :=
  leftMove 69 3 0 40 96535 (by decide) (by decide) (by unfold leftTime; rw [t69,z69])
theorem path3241209 : Go table 3241209 start (entry 68 4 0 40) :=
  appendStep path3144674 jump3241209 3241209 rfl
private theorem jump3298604 : Go table 57395 (entry 68 4 0 40) (entry 67 5 0 40) :=
  leftMove 68 4 0 40 57395 (by decide) (by decide) (by unfold leftTime; rw [t68,z68])
theorem path3298604 : Go table 3298604 start (entry 67 5 0 40) :=
  appendStep path3241209 jump3298604 3298604 rfl
private theorem jump3475307 : Go table 176703 (entry 67 5 0 40) (entry 72 2 0 38) :=
  mergeMove 67 5 38 176703 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t67,t5])
theorem path3475307 : Go table 3475307 start (entry 72 2 0 38) :=
  appendStep path3298604 jump3475307 3475307 rfl
private theorem jump3543086 : Go table 67779 (entry 72 2 0 38) (entry 71 3 0 38) :=
  leftMove 72 2 0 38 67779 (by decide) (by decide) (by unfold leftTime; rw [t72,z72])
theorem path3543086 : Go table 3543086 start (entry 71 3 0 38) :=
  appendStep path3475307 jump3543086 3543086 rfl
private theorem jump3752393 : Go table 209307 (entry 71 3 0 38) (entry 74 2 0 36) :=
  mergeMove 71 3 36 209307 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t71,t3])
theorem path3752393 : Go table 3752393 start (entry 74 2 0 36) :=
  appendStep path3543086 jump3752393 3752393 rfl
private theorem jump3825804 : Go table 73411 (entry 74 2 0 36) (entry 73 3 0 36) :=
  leftMove 74 2 0 36 73411 (by decide) (by decide) (by unfold leftTime; rw [t74,z74])
theorem path3825804 : Go table 3825804 start (entry 73 3 0 36) :=
  appendStep path3752393 jump3825804 3825804 rfl
private theorem jump4052935 : Go table 227131 (entry 73 3 0 36) (entry 76 2 0 34) :=
  mergeMove 73 3 34 227131 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t73,t3])
theorem path4052935 : Go table 4052935 start (entry 76 2 0 34) :=
  appendStep path3825804 jump4052935 4052935 rfl
private theorem jump4132282 : Go table 79347 (entry 76 2 0 34) (entry 75 3 0 34) :=
  leftMove 76 2 0 34 79347 (by decide) (by decide) (by unfold leftTime; rw [t76,z76])
theorem path4132282 : Go table 4132282 start (entry 75 3 0 34) :=
  appendStep path4052935 jump4132282 4132282 rfl
private theorem jump4255361 : Go table 123079 (entry 75 3 0 34) (entry 74 4 0 34) :=
  leftMove 75 3 0 34 123079 (by decide) (by decide) (by unfold leftTime; rw [t75,z75])
theorem path4255361 : Go table 4255361 start (entry 74 4 0 34) :=
  appendStep path4132282 jump4255361 4255361 rfl
private theorem jump4328772 : Go table 73411 (entry 74 4 0 34) (entry 73 5 0 34) :=
  leftMove 74 4 0 34 73411 (by decide) (by decide) (by unfold leftTime; rw [t74,z74])
theorem path4328772 : Go table 4328772 start (entry 73 5 0 34) :=
  appendStep path4255361 jump4328772 4328772 rfl
private theorem jump4556003 : Go table 227231 (entry 73 5 0 34) (entry 78 2 0 32) :=
  mergeMove 73 5 32 227231 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t73,t5])
theorem path4556003 : Go table 4556003 start (entry 78 2 0 32) :=
  appendStep path4328772 jump4556003 4556003 rfl
private theorem jump4641598 : Go table 85595 (entry 78 2 0 32) (entry 77 3 0 32) :=
  leftMove 78 2 0 32 85595 (by decide) (by decide) (by unfold leftTime; rw [t78,z78])
theorem path4641598 : Go table 4641598 start (entry 77 3 0 32) :=
  appendStep path4556003 jump4641598 4641598 rfl
private theorem jump4847415 : Go table 205817 (entry 77 3 0 32) (entry 76 4 0 32) :=
  leftMove 77 3 0 32 205817 (by decide) (by decide) (by unfold leftTime; rw [t77,z77])
theorem path4847415 : Go table 4847415 start (entry 76 4 0 32) :=
  appendStep path4641598 jump4847415 4847415 rfl
private theorem jump4926762 : Go table 79347 (entry 76 4 0 32) (entry 75 5 0 32) :=
  leftMove 76 4 0 32 79347 (by decide) (by decide) (by unfold leftTime; rw [t76,z76])
theorem path4926762 : Go table 4926762 start (entry 75 5 0 32) :=
  appendStep path4847415 jump4926762 4926762 rfl
private theorem jump5049841 : Go table 123079 (entry 75 5 0 32) (entry 74 6 0 32) :=
  leftMove 75 5 0 32 123079 (by decide) (by decide) (by unfold leftTime; rw [t75,z75])
theorem path5049841 : Go table 5049841 start (entry 74 6 0 32) :=
  appendStep path4926762 jump5049841 5049841 rfl
private theorem jump5123252 : Go table 73411 (entry 74 6 0 32) (entry 73 7 0 32) :=
  leftMove 74 6 0 32 73411 (by decide) (by decide) (by unfold leftTime; rw [t74,z74])
theorem path5123252 : Go table 5123252 start (entry 73 7 0 32) :=
  appendStep path5049841 jump5123252 5123252 rfl
private theorem jump5350671 : Go table 227419 (entry 73 7 0 32) (entry 80 2 0 30) :=
  mergeMove 73 7 30 227419 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t73,t7])
theorem path5350671 : Go table 5350671 start (entry 80 2 0 30) :=
  appendStep path5123252 jump5350671 5350671 rfl
private theorem jump5442834 : Go table 92163 (entry 80 2 0 30) (entry 79 3 0 30) :=
  leftMove 80 2 0 30 92163 (by decide) (by decide) (by unfold leftTime; rw [t80,z80])
theorem path5442834 : Go table 5442834 start (entry 79 3 0 30) :=
  appendStep path5350671 jump5442834 5442834 rfl
private theorem jump5729307 : Go table 286473 (entry 79 3 0 30) (entry 82 2 0 28) :=
  mergeMove 79 3 28 286473 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t79,t3])
theorem path5729307 : Go table 5729307 start (entry 82 2 0 28) :=
  appendStep path5442834 jump5729307 5729307 rfl
private theorem jump5828366 : Go table 99059 (entry 82 2 0 28) (entry 81 3 0 28) :=
  leftMove 82 2 0 28 99059 (by decide) (by decide) (by unfold leftTime; rw [t82,z82])
theorem path5828366 : Go table 5828366 start (entry 81 3 0 28) :=
  appendStep path5729307 jump5828366 5828366 rfl
private theorem jump5982459 : Go table 154093 (entry 81 3 0 28) (entry 80 4 0 28) :=
  leftMove 81 3 0 28 154093 (by decide) (by decide) (by unfold leftTime; rw [t81,z81])
theorem path5982459 : Go table 5982459 start (entry 80 4 0 28) :=
  appendStep path5828366 jump5982459 5982459 rfl
private theorem jump6074622 : Go table 92163 (entry 80 4 0 28) (entry 79 5 0 28) :=
  leftMove 80 4 0 28 92163 (by decide) (by decide) (by unfold leftTime; rw [t80,z80])
theorem path6074622 : Go table 6074622 start (entry 79 5 0 28) :=
  appendStep path5982459 jump6074622 6074622 rfl
private theorem jump6361195 : Go table 286573 (entry 79 5 0 28) (entry 84 2 0 26) :=
  mergeMove 79 5 26 286573 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t79,t5])
theorem path6361195 : Go table 6361195 start (entry 84 2 0 26) :=
  appendStep path6074622 jump6361195 6361195 rfl
private theorem jump6467486 : Go table 106291 (entry 84 2 0 26) (entry 83 3 0 26) :=
  leftMove 84 2 0 26 106291 (by decide) (by decide) (by unfold leftTime; rw [t84,z84])
theorem path6467486 : Go table 6467486 start (entry 83 3 0 26) :=
  appendStep path6361195 jump6467486 6467486 rfl
private theorem jump6798809 : Go table 331323 (entry 83 3 0 26) (entry 86 2 0 24) :=
  mergeMove 83 3 24 331323 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t83,t3])
theorem path6798809 : Go table 6798809 start (entry 86 2 0 24) :=
  appendStep path6467486 jump6798809 6798809 rfl
private theorem jump6912676 : Go table 113867 (entry 86 2 0 24) (entry 85 3 0 24) :=
  leftMove 86 2 0 24 113867 (by decide) (by decide) (by unfold leftTime; rw [t86,z86])
theorem path6912676 : Go table 6912676 start (entry 85 3 0 24) :=
  appendStep path6798809 jump6912676 6912676 rfl
private theorem jump7155887 : Go table 243211 (entry 85 3 0 24) (entry 84 4 0 24) :=
  leftMove 85 3 0 24 243211 (by decide) (by decide) (by unfold leftTime; rw [t85,z85])
theorem path7155887 : Go table 7155887 start (entry 84 4 0 24) :=
  appendStep path6912676 jump7155887 7155887 rfl
private theorem jump7262178 : Go table 106291 (entry 84 4 0 24) (entry 83 5 0 24) :=
  leftMove 84 4 0 24 106291 (by decide) (by decide) (by unfold leftTime; rw [t84,z84])
theorem path7262178 : Go table 7262178 start (entry 83 5 0 24) :=
  appendStep path7155887 jump7262178 7262178 rfl
private theorem jump7593601 : Go table 331423 (entry 83 5 0 24) (entry 88 2 0 22) :=
  mergeMove 83 5 22 331423 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t83,t5])
theorem path7593601 : Go table 7593601 start (entry 88 2 0 22) :=
  appendStep path7262178 jump7593601 7593601 rfl
private theorem jump7715396 : Go table 121795 (entry 88 2 0 22) (entry 87 3 0 22) :=
  leftMove 88 2 0 22 121795 (by decide) (by decide) (by unfold leftTime; rw [t88,z88])
theorem path7715396 : Go table 7715396 start (entry 87 3 0 22) :=
  appendStep path7593601 jump7715396 7715396 rfl
private theorem jump7905321 : Go table 189925 (entry 87 3 0 22) (entry 86 4 0 22) :=
  leftMove 87 3 0 22 189925 (by decide) (by decide) (by unfold leftTime; rw [t87,z87])
theorem path7905321 : Go table 7905321 start (entry 86 4 0 22) :=
  appendStep path7715396 jump7905321 7905321 rfl
private theorem jump8019188 : Go table 113867 (entry 86 4 0 22) (entry 85 5 0 22) :=
  leftMove 86 4 0 22 113867 (by decide) (by decide) (by unfold leftTime; rw [t86,z86])
theorem path8019188 : Go table 8019188 start (entry 85 5 0 22) :=
  appendStep path7905321 jump8019188 8019188 rfl
private theorem jump8262399 : Go table 243211 (entry 85 5 0 22) (entry 84 6 0 22) :=
  leftMove 85 5 0 22 243211 (by decide) (by decide) (by unfold leftTime; rw [t85,z85])
theorem path8262399 : Go table 8262399 start (entry 84 6 0 22) :=
  appendStep path8019188 jump8262399 8262399 rfl
private theorem jump8368690 : Go table 106291 (entry 84 6 0 22) (entry 83 7 0 22) :=
  leftMove 84 6 0 22 106291 (by decide) (by decide) (by unfold leftTime; rw [t84,z84])
theorem path8368690 : Go table 8368690 start (entry 83 7 0 22) :=
  appendStep path8262399 jump8368690 8368690 rfl
private theorem jump8700301 : Go table 331611 (entry 83 7 0 22) (entry 90 2 0 20) :=
  mergeMove 83 7 20 331611 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t83,t7])
theorem path8700301 : Go table 8700301 start (entry 90 2 0 20) :=
  appendStep path8368690 jump8700301 8700301 rfl
private theorem jump8830384 : Go table 130083 (entry 90 2 0 20) (entry 89 3 0 20) :=
  leftMove 90 2 0 20 130083 (by decide) (by decide) (by unfold leftTime; rw [t90,z90])
theorem path8830384 : Go table 8830384 start (entry 89 3 0 20) :=
  appendStep path8700301 jump8830384 8830384 rfl
private theorem jump9237329 : Go table 406945 (entry 89 3 0 20) (entry 92 2 0 18) :=
  mergeMove 89 3 18 406945 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t89,t3])
theorem path9237329 : Go table 9237329 start (entry 92 2 0 18) :=
  appendStep path8830384 jump9237329 9237329 rfl
private theorem jump9376068 : Go table 138739 (entry 92 2 0 18) (entry 91 3 0 18) :=
  leftMove 92 2 0 18 138739 (by decide) (by decide) (by unfold leftTime; rw [t92,z92])
theorem path9376068 : Go table 9376068 start (entry 91 3 0 18) :=
  appendStep path9237329 jump9376068 9376068 rfl
private theorem jump9711583 : Go table 335515 (entry 91 3 0 18) (entry 90 4 0 18) :=
  leftMove 91 3 0 18 335515 (by decide) (by decide) (by unfold leftTime; rw [t91,z91])
theorem path9711583 : Go table 9711583 start (entry 90 4 0 18) :=
  appendStep path9376068 jump9711583 9711583 rfl
private theorem jump9841666 : Go table 130083 (entry 90 4 0 18) (entry 89 5 0 18) :=
  leftMove 90 4 0 18 130083 (by decide) (by decide) (by unfold leftTime; rw [t90,z90])
theorem path9841666 : Go table 9841666 start (entry 89 5 0 18) :=
  appendStep path9711583 jump9841666 9841666 rfl
private theorem jump10248711 : Go table 407045 (entry 89 5 0 18) (entry 94 2 0 16) :=
  mergeMove 89 5 16 407045 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t89,t5])
theorem path10248711 : Go table 10248711 start (entry 94 2 0 16) :=
  appendStep path9841666 jump10248711 10248711 rfl
private theorem jump10396482 : Go table 147771 (entry 94 2 0 16) (entry 93 3 0 16) :=
  leftMove 94 2 0 16 147771 (by decide) (by decide) (by unfold leftTime; rw [t94,z94])
theorem path10396482 : Go table 10396482 start (entry 93 3 0 16) :=
  appendStep path10248711 jump10396482 10396482 rfl
private theorem jump10627405 : Go table 230923 (entry 93 3 0 16) (entry 92 4 0 16) :=
  leftMove 93 3 0 16 230923 (by decide) (by decide) (by unfold leftTime; rw [t93,z93])
theorem path10627405 : Go table 10627405 start (entry 92 4 0 16) :=
  appendStep path10396482 jump10627405 10627405 rfl
private theorem jump10766144 : Go table 138739 (entry 92 4 0 16) (entry 91 5 0 16) :=
  leftMove 92 4 0 16 138739 (by decide) (by decide) (by unfold leftTime; rw [t92,z92])
theorem path10766144 : Go table 10766144 start (entry 91 5 0 16) :=
  appendStep path10627405 jump10766144 10766144 rfl
private theorem jump11101659 : Go table 335515 (entry 91 5 0 16) (entry 90 6 0 16) :=
  leftMove 91 5 0 16 335515 (by decide) (by decide) (by unfold leftTime; rw [t91,z91])
theorem path11101659 : Go table 11101659 start (entry 90 6 0 16) :=
  appendStep path10766144 jump11101659 11101659 rfl
private theorem jump11231742 : Go table 130083 (entry 90 6 0 16) (entry 89 7 0 16) :=
  leftMove 90 6 0 16 130083 (by decide) (by decide) (by unfold leftTime; rw [t90,z90])
theorem path11231742 : Go table 11231742 start (entry 89 7 0 16) :=
  appendStep path11101659 jump11231742 11231742 rfl
private theorem jump11638975 : Go table 407233 (entry 89 7 0 16) (entry 96 2 0 14) :=
  mergeMove 89 7 14 407233 (by decide) (by decide) (by unfold mergeTime exitTime; rw [t89,t7])
theorem path11638975 : Go table 11638975 start (entry 96 2 0 14) :=
  appendStep path11231742 jump11638975 11638975 rfl
private theorem jump11796162 : Go table 157187 (entry 96 2 0 14) (entry 95 3 0 14) :=
  leftMove 96 2 0 14 157187 (by decide) (by decide) (by unfold leftTime; rw [t96,z96])
theorem path11796162 : Go table 11796162 start (entry 95 3 0 14) :=
  appendStep path11638975 jump11796162 11796162 rfl
private theorem jump12133093 : Go table 336931 (entry 95 3 0 14) (entry 94 4 0 14) :=
  leftMove 95 3 0 14 336931 (by decide) (by decide) (by unfold leftTime; rw [t95,z95])
theorem path12133093 : Go table 12133093 start (entry 94 4 0 14) :=
  appendStep path11796162 jump12133093 12133093 rfl
private theorem jump12280864 : Go table 147771 (entry 94 4 0 14) (entry 93 5 0 14) :=
  leftMove 94 4 0 14 147771 (by decide) (by decide) (by unfold leftTime; rw [t94,z94])
theorem path12280864 : Go table 12280864 start (entry 93 5 0 14) :=
  appendStep path12133093 jump12280864 12280864 rfl
private theorem jump12511787 : Go table 230923 (entry 93 5 0 14) (entry 92 6 0 14) :=
  leftMove 93 5 0 14 230923 (by decide) (by decide) (by unfold leftTime; rw [t93,z93])
theorem path12511787 : Go table 12511787 start (entry 92 6 0 14) :=
  appendStep path12280864 jump12511787 12511787 rfl
private theorem jump12650526 : Go table 138739 (entry 92 6 0 14) (entry 91 7 0 14) :=
  leftMove 92 6 0 14 138739 (by decide) (by decide) (by unfold leftTime; rw [t92,z92])
theorem path12650526 : Go table 12650526 start (entry 91 7 0 14) :=
  appendStep path12511787 jump12650526 12650526 rfl
private theorem jump12986041 : Go table 335515 (entry 91 7 0 14) (entry 90 8 0 14) :=
  leftMove 91 7 0 14 335515 (by decide) (by decide) (by unfold leftTime; rw [t91,z91])
theorem path12986041 : Go table 12986041 start (entry 90 8 0 14) :=
  appendStep path12650526 jump12986041 12986041 rfl
private theorem jump13116124 : Go table 130083 (entry 90 8 0 14) (entry 89 9 0 14) :=
  leftMove 90 8 0 14 130083 (by decide) (by decide) (by unfold leftTime; rw [t90,z90])
theorem path13116124 : Go table 13116124 start (entry 89 9 0 14) :=
  appendStep path12986041 jump13116124 13116124 rfl
private theorem jump13523399 : Go table 407275 (entry 89 9 0 14) (entry 88 9 1 14) :=
  rightMove 89 9 0 14 407275 (by decide) (by decide) (by decide) (by unfold rightTime exitTime; rw [t89,t9,z9])
theorem failure89 : Go table 13523399 start (entry 88 9 1 14) :=
  appendStep path13116124 jump13523399 13523399 rfl
private theorem jump13645194 : Go table 121795 (entry 88 9 1 14) (entry 87 10 1 14) :=
  leftMove 88 9 1 14 121795 (by decide) (by decide) (by unfold leftTime; rw [t88,z88])
theorem path13645194 : Go table 13645194 start (entry 87 10 1 14) :=
  appendStep failure89 jump13645194 13645194 rfl
private theorem jump13835119 : Go table 189925 (entry 87 10 1 14) (entry 86 11 1 14) :=
  leftMove 87 10 1 14 189925 (by decide) (by decide) (by unfold leftTime; rw [t87,z87])
theorem path13835119 : Go table 13835119 start (entry 86 11 1 14) :=
  appendStep path13645194 jump13835119 13835119 rfl
private theorem jump13948986 : Go table 113867 (entry 86 11 1 14) (entry 85 12 1 14) :=
  leftMove 86 11 1 14 113867 (by decide) (by decide) (by unfold leftTime; rw [t86,z86])
theorem path13948986 : Go table 13948986 start (entry 85 12 1 14) :=
  appendStep path13835119 jump13948986 13948986 rfl
private theorem jump14192197 : Go table 243211 (entry 85 12 1 14) (entry 84 13 1 14) :=
  leftMove 85 12 1 14 243211 (by decide) (by decide) (by unfold leftTime; rw [t85,z85])
theorem path14192197 : Go table 14192197 start (entry 84 13 1 14) :=
  appendStep path13948986 jump14192197 14192197 rfl
private theorem jump14298488 : Go table 106291 (entry 84 13 1 14) (entry 83 14 1 14) :=
  leftMove 84 13 1 14 106291 (by decide) (by decide) (by unfold leftTime; rw [t84,z84])
theorem path14298488 : Go table 14298488 start (entry 83 14 1 14) :=
  appendStep path14192197 jump14298488 14298488 rfl
private theorem jump14630487 : Go table 331999 (entry 83 14 1 14) (entry 82 14 2 14) :=
  rightMove 83 14 1 14 331999 (by decide) (by decide) (by decide) (by unfold rightTime exitTime; rw [t83,t14,z14])
theorem failure83 : Go table 14630487 start (entry 82 14 2 14) :=
  appendStep path14298488 jump14630487 14630487 rfl
private theorem jump14729546 : Go table 99059 (entry 82 14 2 14) (entry 81 15 2 14) :=
  leftMove 82 14 2 14 99059 (by decide) (by decide) (by unfold leftTime; rw [t82,z82])
theorem path14729546 : Go table 14729546 start (entry 81 15 2 14) :=
  appendStep failure83 jump14729546 14729546 rfl
private theorem jump14883639 : Go table 154093 (entry 81 15 2 14) (entry 80 16 2 14) :=
  leftMove 81 15 2 14 154093 (by decide) (by decide) (by unfold leftTime; rw [t81,z81])
theorem path14883639 : Go table 14883639 start (entry 80 16 2 14) :=
  appendStep path14729546 jump14883639 14883639 rfl
private theorem jump14975802 : Go table 92163 (entry 80 16 2 14) (entry 79 17 2 14) :=
  leftMove 80 16 2 14 92163 (by decide) (by decide) (by unfold leftTime; rw [t80,z80])
theorem path14975802 : Go table 14975802 start (entry 79 17 2 14) :=
  appendStep path14883639 jump14975802 14975802 rfl
private theorem jump15265516 : Go table 289714 (entry 79 17 2 14) (report 79 17 2 14) :=
  primeMove 79 17 2 14 289714 (by decide) (by decide) (by unfold exitTime; rw [t79,t17])
theorem corrupt79 : Go table 15265516 start (report 79 17 2 14) :=
  appendStep path14975802 jump15265516 15265516 rfl
private theorem jump15265719 : Go table 203 (report 79 17 2 14) (entry 78 20 2 12) :=
  from79
theorem path15265719 : Go table 15265719 start (entry 78 20 2 12) :=
  appendStep corrupt79 jump15265719 15265719 rfl
private theorem jump15351314 : Go table 85595 (entry 78 20 2 12) (entry 77 21 2 12) :=
  leftMove 78 20 2 12 85595 (by decide) (by decide) (by unfold leftTime; rw [t78,z78])
theorem path15351314 : Go table 15351314 start (entry 77 21 2 12) :=
  appendStep path15265719 jump15351314 15351314 rfl
private theorem jump15557131 : Go table 205817 (entry 77 21 2 12) (entry 76 22 2 12) :=
  leftMove 77 21 2 12 205817 (by decide) (by decide) (by unfold leftTime; rw [t77,z77])
theorem path15557131 : Go table 15557131 start (entry 76 22 2 12) :=
  appendStep path15351314 jump15557131 15557131 rfl
private theorem jump15636478 : Go table 79347 (entry 76 22 2 12) (entry 75 23 2 12) :=
  leftMove 76 22 2 12 79347 (by decide) (by decide) (by unfold leftTime; rw [t76,z76])
theorem path15636478 : Go table 15636478 start (entry 75 23 2 12) :=
  appendStep path15557131 jump15636478 15636478 rfl
private theorem jump15759557 : Go table 123079 (entry 75 23 2 12) (entry 74 24 2 12) :=
  leftMove 75 23 2 12 123079 (by decide) (by decide) (by unfold leftTime; rw [t75,z75])
theorem path15759557 : Go table 15759557 start (entry 74 24 2 12) :=
  appendStep path15636478 jump15759557 15759557 rfl
private theorem jump15832968 : Go table 73411 (entry 74 24 2 12) (entry 73 25 2 12) :=
  leftMove 74 24 2 12 73411 (by decide) (by decide) (by unfold leftTime; rw [t74,z74])
theorem path15832968 : Go table 15832968 start (entry 73 25 2 12) :=
  appendStep path15759557 jump15832968 15832968 rfl
private theorem jump16067403 : Go table 234435 (entry 73 25 2 12) (entry 72 25 3 12) :=
  rightMove 73 25 2 12 234435 (by decide) (by decide) (by decide) (by unfold rightTime exitTime; rw [t73,t25,z25])
theorem failure73 : Go table 16067403 start (entry 72 25 3 12) :=
  appendStep path15832968 jump16067403 16067403 rfl
private theorem jump16135182 : Go table 67779 (entry 72 25 3 12) (entry 71 26 3 12) :=
  leftMove 72 25 3 12 67779 (by decide) (by decide) (by unfold leftTime; rw [t72,z72])
theorem path16135182 : Go table 16135182 start (entry 71 26 3 12) :=
  appendStep failure73 jump16135182 16135182 rfl
private theorem jump16348181 : Go table 212999 (entry 71 26 3 12) (entry 70 26 4 12) :=
  rightMove 71 26 3 12 212999 (by decide) (by decide) (by decide) (by unfold rightTime exitTime; rw [t71,t26,z26])
theorem failure71 : Go table 16348181 start (entry 70 26 4 12) :=
  appendStep path16135182 jump16348181 16348181 rfl
private theorem jump16410624 : Go table 62443 (entry 70 26 4 12) (entry 69 27 4 12) :=
  leftMove 70 26 4 12 62443 (by decide) (by decide) (by unfold leftTime; rw [t70,z70])
theorem path16410624 : Go table 16410624 start (entry 69 27 4 12) :=
  appendStep failure71 jump16410624 16410624 rfl
private theorem jump16507159 : Go table 96535 (entry 69 27 4 12) (entry 68 28 4 12) :=
  leftMove 69 27 4 12 96535 (by decide) (by decide) (by unfold leftTime; rw [t69,z69])
theorem path16507159 : Go table 16507159 start (entry 68 28 4 12) :=
  appendStep path16410624 jump16507159 16507159 rfl
private theorem jump16564554 : Go table 57395 (entry 68 28 4 12) (entry 67 29 4 12) :=
  leftMove 68 28 4 12 57395 (by decide) (by decide) (by unfold leftTime; rw [t68,z68])
theorem path16564554 : Go table 16564554 start (entry 67 29 4 12) :=
  appendStep path16507159 jump16564554 16564554 rfl
private theorem jump16756534 : Go table 191980 (entry 67 29 4 12) (report 67 29 4 12) :=
  primeMove 67 29 4 12 191980 (by decide) (by decide) (by unfold exitTime; rw [t67,t29])
theorem corrupt67 : Go table 16756534 start (report 67 29 4 12) :=
  appendStep path16564554 jump16756534 16756534 rfl
private theorem jump16756785 : Go table 251 (report 67 29 4 12) (entry 96 4 1 11) :=
  from67
theorem path16756785 : Go table 16756785 start (entry 96 4 1 11) :=
  appendStep corrupt67 jump16756785 16756785 rfl
private theorem jump16913972 : Go table 157187 (entry 96 4 1 11) (entry 95 5 1 11) :=
  leftMove 96 4 1 11 157187 (by decide) (by decide) (by unfold leftTime; rw [t96,z96])
theorem path16913972 : Go table 16913972 start (entry 95 5 1 11) :=
  appendStep path16756785 jump16913972 16913972 rfl
private theorem jump17250903 : Go table 336931 (entry 95 5 1 11) (entry 94 6 1 11) :=
  leftMove 95 5 1 11 336931 (by decide) (by decide) (by unfold leftTime; rw [t95,z95])
theorem path17250903 : Go table 17250903 start (entry 94 6 1 11) :=
  appendStep path16913972 jump17250903 17250903 rfl
private theorem jump17398674 : Go table 147771 (entry 94 6 1 11) (entry 93 7 1 11) :=
  leftMove 94 6 1 11 147771 (by decide) (by decide) (by unfold leftTime; rw [t94,z94])
theorem path17398674 : Go table 17398674 start (entry 93 7 1 11) :=
  appendStep path17250903 jump17398674 17398674 rfl
private theorem jump17629597 : Go table 230923 (entry 93 7 1 11) (entry 92 8 1 11) :=
  leftMove 93 7 1 11 230923 (by decide) (by decide) (by unfold leftTime; rw [t93,z93])
theorem path17629597 : Go table 17629597 start (entry 92 8 1 11) :=
  appendStep path17398674 jump17629597 17629597 rfl
private theorem jump17768336 : Go table 138739 (entry 92 8 1 11) (entry 91 9 1 11) :=
  leftMove 92 8 1 11 138739 (by decide) (by decide) (by unfold leftTime; rw [t92,z92])
theorem path17768336 : Go table 17768336 start (entry 91 9 1 11) :=
  appendStep path17629597 jump17768336 17768336 rfl
private theorem jump18103851 : Go table 335515 (entry 91 9 1 11) (entry 90 10 1 11) :=
  leftMove 91 9 1 11 335515 (by decide) (by decide) (by unfold leftTime; rw [t91,z91])
theorem path18103851 : Go table 18103851 start (entry 90 10 1 11) :=
  appendStep path17768336 jump18103851 18103851 rfl
private theorem jump18233934 : Go table 130083 (entry 90 10 1 11) (entry 89 11 1 11) :=
  leftMove 90 10 1 11 130083 (by decide) (by decide) (by unfold leftTime; rw [t90,z90])
theorem path18233934 : Go table 18233934 start (entry 89 11 1 11) :=
  appendStep path18103851 jump18233934 18233934 rfl
private theorem jump18641692 : Go table 407758 (entry 89 11 1 11) (report 89 11 1 11) :=
  primeMove 89 11 1 11 407758 (by decide) (by decide) (by unfold exitTime; rw [t89,t11])
theorem corrupt89 : Go table 18641692 start (report 89 11 1 11) :=
  appendStep path18233934 jump18641692 18641692 rfl

def lastCell : Tape 17 :=
  R 4 (true::false::one 11 (false::one 89 (zero 3 []))) (true::zero 11 [])

private theorem jump18641697 : Go table 5 (report 89 11 1 11) lastCell :=
  from89
theorem finished : Go table 18641697 start lastCell :=
  appendStep corrupt89 jump18641697 18641697 rfl

theorem startView : view start = blank 0 := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => exact allZero_zero 3 allZero_nil j
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => exact allZero_zero 114 allZero_nil j

theorem halt18641697 :
    run table (blank 0) 18641697 = some (view lastCell) ∧ step table (view lastCell)=none := by
  have eq := iterate_sound finished
  rw [startView] at eq
  exact ⟨eq,rfl⟩

end TM17.Long.Checked
#print axioms TM17.Long.Checked.failure89
#print axioms TM17.Long.Checked.corrupt79
#print axioms TM17.Long.Checked.halt18641697
