import RecoverExit
/-! Generated arithmetic certificates. Every exact step count is checked
in the kernel. The initial configuration is a row input, not the blank tape. -/
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000
namespace TM17.Recover
open Split (testTime mark)
variable (q0 : Slot) (l r : Bits)

private theorem t9 : testTime 9=350 := by decide +kernel
private theorem z9 : mark 9=2 := by decide +kernel
private theorem t15 : testTime 15=1312 := by decide +kernel
private theorem z15 : mark 15=4 := by decide +kernel
private theorem t17 : testTime 17=3436 := by decide +kernel
private theorem t19 : testTime 19=4688 := by decide +kernel
private theorem t79 : testTime 79=286258 := by decide +kernel
private theorem t80 : testTime 80=91801 := by decide +kernel
private theorem z80 : mark 80=39 := by decide +kernel
private theorem t81 : testTime 81=153794 := by decide +kernel
private theorem z81 : mark 81=26 := by decide +kernel
private theorem t83 : testTime 83=331100 := by decide +kernel
private theorem t84 : testTime 84=105911 := by decide +kernel
private theorem z84 : mark 84=41 := by decide +kernel
private theorem t85 : testTime 85=242954 := by decide +kernel
private theorem z85 : mark 85=16 := by decide +kernel
private theorem t86 : testTime 86=113478 := by decide +kernel
private theorem z86 : mark 86=42 := by decide +kernel
private theorem t87 : testTime 87=189604 := by decide +kernel
private theorem z87 : mark 87=28 := by decide +kernel
private theorem t89 : testTime 89=406710 := by decide +kernel
private theorem t90 : testTime 90=129676 := by decide +kernel
private theorem z90 : mark 90=44 := by decide +kernel
private theorem t91 : testTime 91=335266 := by decide +kernel
private theorem z91 : mark 91=12 := by decide +kernel
private theorem t92 : testTime 92=138323 := by decide +kernel
private theorem z92 : mark 92=45 := by decide +kernel
private theorem t93 : testTime 93=230580 := by decide +kernel
private theorem z93 : mark 93=30 := by decide +kernel
private theorem t94 : testTime 94=147346 := by decide +kernel
private theorem z94 : mark 94=46 := by decide +kernel
private theorem t95 : testTime 95=336644 := by decide +kernel
private theorem z95 : mark 95=18 := by decide +kernel
private theorem t96 : testTime 96=156753 := by decide +kernel
private theorem z96 : mark 96=47 := by decide +kernel
private theorem t131 : testTime 131=1276218 := by decide +kernel
private theorem t132 : testTime 132=400863 := by decide +kernel
private theorem z132 : mark 132=65 := by decide +kernel
private theorem t133 : testTime 133=1024614 := by decide +kernel
private theorem z133 : mark 133=18 := by decide +kernel
private theorem t134 : testTime 134=419086 := by decide +kernel
private theorem z134 : mark 134=66 := by decide +kernel
private theorem t135 : testTime 135=691292 := by decide +kernel
private theorem z135 : mark 135=44 := by decide +kernel
private theorem t137 : testTime 137=1457592 := by decide +kernel
private theorem t139 : testTime 139=1521606 := by decide +kernel
private theorem t140 : testTime 140=477051 := by decide +kernel
private theorem z140 : mark 140=69 := by decide +kernel
private theorem t141 : testTime 141=786124 := by decide +kernel
private theorem z141 : mark 141=46 := by decide +kernel
private theorem t142 : testTime 142=497498 := by decide +kernel
private theorem z142 : mark 142=70 := by decide +kernel
private theorem t143 : testTime 143=1410202 := by decide +kernel
private theorem z143 : mark 143=12 := by decide +kernel
private theorem t144 : testTime 144=518521 := by decide +kernel
private theorem z144 : mark 144=71 := by decide +kernel
private theorem t145 : testTime 145=1170740 := by decide +kernel
private theorem z145 : mark 145=28 := by decide +kernel
private theorem t146 : testTime 146=540128 := by decide +kernel
private theorem z146 : mark 146=72 := by decide +kernel
private theorem m98_0 :
    Go (table q0) 156907 (entry 96 2 0 l (false::false::r)) (entry 95 3 0 l (false::false::r)) := by
  have g := left q0 (p:=96) (by decide) (by decide) 2 0 l (false::false::r)
  unfold leftTime at g
  rw [t96,z96] at g
  exact g

private theorem m98_1 :
    Go (table q0) 336825 (entry 95 3 0 l (false::false::r)) (entry 94 4 0 l (false::false::r)) := by
  have g := left q0 (p:=95) (by decide) (by decide) 3 0 l (false::false::r)
  unfold leftTime at g
  rw [t95,z95] at g
  exact g

private theorem seg98_1 :
    Go (table q0) 493732 (entry 96 2 0 l (false::false::r)) (entry 94 4 0 l (false::false::r)) :=
  (Go.plus (m98_0 q0 l r) (m98_1 q0 l r)).time (by decide)

private theorem m98_2 :
    Go (table q0) 147497 (entry 94 4 0 l (false::false::r)) (entry 93 5 0 l (false::false::r)) := by
  have g := left q0 (p:=94) (by decide) (by decide) 4 0 l (false::false::r)
  unfold leftTime at g
  rw [t94,z94] at g
  exact g

private theorem seg98_2 :
    Go (table q0) 641229 (entry 96 2 0 l (false::false::r)) (entry 93 5 0 l (false::false::r)) :=
  (Go.plus (seg98_1 q0 l r) (m98_2 q0 l r)).time (by decide)

private theorem m98_3 :
    Go (table q0) 230745 (entry 93 5 0 l (false::false::r)) (entry 92 6 0 l (false::false::r)) := by
  have g := left q0 (p:=93) (by decide) (by decide) 5 0 l (false::false::r)
  unfold leftTime at g
  rw [t93,z93] at g
  exact g

private theorem seg98_3 :
    Go (table q0) 871974 (entry 96 2 0 l (false::false::r)) (entry 92 6 0 l (false::false::r)) :=
  (Go.plus (seg98_2 q0 l r) (m98_3 q0 l r)).time (by decide)

private theorem m98_4 :
    Go (table q0) 138471 (entry 92 6 0 l (false::false::r)) (entry 91 7 0 l (false::false::r)) := by
  have g := left q0 (p:=92) (by decide) (by decide) 6 0 l (false::false::r)
  unfold leftTime at g
  rw [t92,z92] at g
  exact g

private theorem seg98_4 :
    Go (table q0) 1010445 (entry 96 2 0 l (false::false::r)) (entry 91 7 0 l (false::false::r)) :=
  (Go.plus (seg98_3 q0 l r) (m98_4 q0 l r)).time (by decide)

private theorem m98_5 :
    Go (table q0) 335445 (entry 91 7 0 l (false::false::r)) (entry 90 8 0 l (false::false::r)) := by
  have g := left q0 (p:=91) (by decide) (by decide) 7 0 l (false::false::r)
  unfold leftTime at g
  rw [t91,z91] at g
  exact g

private theorem seg98_5 :
    Go (table q0) 1345890 (entry 96 2 0 l (false::false::r)) (entry 90 8 0 l (false::false::r)) :=
  (Go.plus (seg98_4 q0 l r) (m98_5 q0 l r)).time (by decide)

private theorem m98_6 :
    Go (table q0) 129821 (entry 90 8 0 l (false::false::r)) (entry 89 9 0 l (false::false::r)) := by
  have g := left q0 (p:=90) (by decide) (by decide) 8 0 l (false::false::r)
  unfold leftTime at g
  rw [t90,z90] at g
  exact g

private theorem seg98_6 :
    Go (table q0) 1475711 (entry 96 2 0 l (false::false::r)) (entry 89 9 0 l (false::false::r)) :=
  (Go.plus (seg98_5 q0 l r) (m98_6 q0 l r)).time (by decide)

private theorem m98_7 :
    Go (table q0) 407266 (entry 89 9 0 l (false::false::r)) (entry 87 1 10 l (false::false::r)) := by
  have g := right q0 (p:=89) (u:=9) (k:=0) (by decide) (by decide) (by decide) (by decide) l (false::false::r)
  unfold rightTime bothTime at g
  rw [show 9+0=9 by rfl,t89,t9,z9] at g
  exact g

private theorem seg98_7 :
    Go (table q0) 1882977 (entry 96 2 0 l (false::false::r)) (entry 87 1 10 l (false::false::r)) :=
  (Go.plus (seg98_6 q0 l r) (m98_7 q0 l r)).time (by decide)

private theorem m98_8 :
    Go (table q0) 189759 (entry 87 1 10 l (false::false::r)) (entry 86 2 10 l (false::false::r)) := by
  have g := left q0 (p:=87) (by decide) (by decide) 1 10 l (false::false::r)
  unfold leftTime at g
  rw [t87,z87] at g
  exact g

private theorem seg98_8 :
    Go (table q0) 2072736 (entry 96 2 0 l (false::false::r)) (entry 86 2 10 l (false::false::r)) :=
  (Go.plus (seg98_7 q0 l r) (m98_8 q0 l r)).time (by decide)

private theorem m98_9 :
    Go (table q0) 113617 (entry 86 2 10 l (false::false::r)) (entry 85 3 10 l (false::false::r)) := by
  have g := left q0 (p:=86) (by decide) (by decide) 2 10 l (false::false::r)
  unfold leftTime at g
  rw [t86,z86] at g
  exact g

private theorem seg98_9 :
    Go (table q0) 2186353 (entry 96 2 0 l (false::false::r)) (entry 85 3 10 l (false::false::r)) :=
  (Go.plus (seg98_8 q0 l r) (m98_9 q0 l r)).time (by decide)

private theorem m98_10 :
    Go (table q0) 243117 (entry 85 3 10 l (false::false::r)) (entry 84 4 10 l (false::false::r)) := by
  have g := left q0 (p:=85) (by decide) (by decide) 3 10 l (false::false::r)
  unfold leftTime at g
  rw [t85,z85] at g
  exact g

private theorem seg98_10 :
    Go (table q0) 2429470 (entry 96 2 0 l (false::false::r)) (entry 84 4 10 l (false::false::r)) :=
  (Go.plus (seg98_9 q0 l r) (m98_10 q0 l r)).time (by decide)

private theorem m98_11 :
    Go (table q0) 106047 (entry 84 4 10 l (false::false::r)) (entry 83 5 10 l (false::false::r)) := by
  have g := left q0 (p:=84) (by decide) (by decide) 4 10 l (false::false::r)
  unfold leftTime at g
  rw [t84,z84] at g
  exact g

private theorem seg98_11 :
    Go (table q0) 2535517 (entry 96 2 0 l (false::false::r)) (entry 83 5 10 l (false::false::r)) :=
  (Go.plus (seg98_10 q0 l r) (m98_11 q0 l r)).time (by decide)

private theorem m98_12 :
    Go (table q0) 332616 (entry 83 5 10 l (false::false::r)) (entry 81 1 16 l (false::false::r)) := by
  have g := right q0 (p:=83) (u:=5) (k:=10) (by decide) (by decide) (by decide) (by decide) l (false::false::r)
  unfold rightTime bothTime at g
  rw [show 5+10=15 by rfl,t83,t15,z15] at g
  exact g

private theorem seg98_12 :
    Go (table q0) 2868133 (entry 96 2 0 l (false::false::r)) (entry 81 1 16 l (false::false::r)) :=
  (Go.plus (seg98_11 q0 l r) (m98_12 q0 l r)).time (by decide)

private theorem m98_13 :
    Go (table q0) 153939 (entry 81 1 16 l (false::false::r)) (entry 80 2 16 l (false::false::r)) := by
  have g := left q0 (p:=81) (by decide) (by decide) 1 16 l (false::false::r)
  unfold leftTime at g
  rw [t81,z81] at g
  exact g

private theorem seg98_13 :
    Go (table q0) 3022072 (entry 96 2 0 l (false::false::r)) (entry 80 2 16 l (false::false::r)) :=
  (Go.plus (seg98_12 q0 l r) (m98_13 q0 l r)).time (by decide)

private theorem m98_14 :
    Go (table q0) 91931 (entry 80 2 16 l (false::false::r)) (entry 79 3 16 l (false::false::r)) := by
  have g := left q0 (p:=80) (by decide) (by decide) 2 16 l (false::false::r)
  unfold leftTime at g
  rw [t80,z80] at g
  exact g

private theorem seg98_14 :
    Go (table q0) 3114003 (entry 96 2 0 l (false::false::r)) (entry 79 3 16 l (false::false::r)) :=
  (Go.plus (seg98_13 q0 l r) (m98_14 q0 l r)).time (by decide)

private theorem m98_15 :
    Go (table q0) 290969 (entry 79 3 16 l (false::false::r)) (report 79 19 l r) := by
  have g := win q0 (p:=79) (u:=3) (k:=16) (by decide) (by decide) (by decide) l r
  unfold bothTime at g
  rw [show 3+16=19 by rfl,t79,t19] at g
  exact g

private theorem seg98_15 :
    Go (table q0) 3404972 (entry 96 2 0 l (false::false::r)) (report 79 19 l r) :=
  (Go.plus (seg98_14 q0 l r) (m98_15 q0 l r)).time (by decide)

theorem row98 :
    Go (table q0) 3404972 (entry 96 2 0 l (false::false::r)) (report 79 19 l r) :=
  seg98_15 q0 l r

private theorem m148_0 :
    Go (table q0) 540357 (entry 146 2 0 l (false::false::r)) (entry 145 3 0 l (false::false::r)) := by
  have g := left q0 (p:=146) (by decide) (by decide) 2 0 l (false::false::r)
  unfold leftTime at g
  rw [t146,z146] at g
  exact g

private theorem m148_1 :
    Go (table q0) 1171011 (entry 145 3 0 l (false::false::r)) (entry 144 4 0 l (false::false::r)) := by
  have g := left q0 (p:=145) (by decide) (by decide) 3 0 l (false::false::r)
  unfold leftTime at g
  rw [t145,z145] at g
  exact g

private theorem seg148_1 :
    Go (table q0) 1711368 (entry 146 2 0 l (false::false::r)) (entry 144 4 0 l (false::false::r)) :=
  (Go.plus (m148_0 q0 l r) (m148_1 q0 l r)).time (by decide)

private theorem m148_2 :
    Go (table q0) 518747 (entry 144 4 0 l (false::false::r)) (entry 143 5 0 l (false::false::r)) := by
  have g := left q0 (p:=144) (by decide) (by decide) 4 0 l (false::false::r)
  unfold leftTime at g
  rw [t144,z144] at g
  exact g

private theorem seg148_2 :
    Go (table q0) 2230115 (entry 146 2 0 l (false::false::r)) (entry 143 5 0 l (false::false::r)) :=
  (Go.plus (seg148_1 q0 l r) (m148_2 q0 l r)).time (by decide)

private theorem m148_3 :
    Go (table q0) 1410485 (entry 143 5 0 l (false::false::r)) (entry 142 6 0 l (false::false::r)) := by
  have g := left q0 (p:=143) (by decide) (by decide) 5 0 l (false::false::r)
  unfold leftTime at g
  rw [t143,z143] at g
  exact g

private theorem seg148_3 :
    Go (table q0) 3640600 (entry 146 2 0 l (false::false::r)) (entry 142 6 0 l (false::false::r)) :=
  (Go.plus (seg148_2 q0 l r) (m148_3 q0 l r)).time (by decide)

private theorem m148_4 :
    Go (table q0) 497721 (entry 142 6 0 l (false::false::r)) (entry 141 7 0 l (false::false::r)) := by
  have g := left q0 (p:=142) (by decide) (by decide) 6 0 l (false::false::r)
  unfold leftTime at g
  rw [t142,z142] at g
  exact g

private theorem seg148_4 :
    Go (table q0) 4138321 (entry 146 2 0 l (false::false::r)) (entry 141 7 0 l (false::false::r)) :=
  (Go.plus (seg148_3 q0 l r) (m148_4 q0 l r)).time (by decide)

private theorem m148_5 :
    Go (table q0) 786369 (entry 141 7 0 l (false::false::r)) (entry 140 8 0 l (false::false::r)) := by
  have g := left q0 (p:=141) (by decide) (by decide) 7 0 l (false::false::r)
  unfold leftTime at g
  rw [t141,z141] at g
  exact g

private theorem seg148_5 :
    Go (table q0) 4924690 (entry 146 2 0 l (false::false::r)) (entry 140 8 0 l (false::false::r)) :=
  (Go.plus (seg148_4 q0 l r) (m148_5 q0 l r)).time (by decide)

private theorem m148_6 :
    Go (table q0) 477271 (entry 140 8 0 l (false::false::r)) (entry 139 9 0 l (false::false::r)) := by
  have g := left q0 (p:=140) (by decide) (by decide) 8 0 l (false::false::r)
  unfold leftTime at g
  rw [t140,z140] at g
  exact g

private theorem seg148_6 :
    Go (table q0) 5401961 (entry 146 2 0 l (false::false::r)) (entry 139 9 0 l (false::false::r)) :=
  (Go.plus (seg148_5 q0 l r) (m148_6 q0 l r)).time (by decide)

private theorem m148_7 :
    Go (table q0) 1522262 (entry 139 9 0 l (false::false::r)) (entry 137 1 10 l (false::false::r)) := by
  have g := right q0 (p:=139) (u:=9) (k:=0) (by decide) (by decide) (by decide) (by decide) l (false::false::r)
  unfold rightTime bothTime at g
  rw [show 9+0=9 by rfl,t139,t9,z9] at g
  exact g

private theorem seg148_7 :
    Go (table q0) 6924223 (entry 146 2 0 l (false::false::r)) (entry 137 1 10 l (false::false::r)) :=
  (Go.plus (seg148_6 q0 l r) (m148_7 q0 l r)).time (by decide)

private theorem m148_8 :
    Go (table q0) 1457880 (entry 137 1 10 l (false::false::r)) (entry 135 1 12 l (false::false::r)) := by
  have g := thin q0 (p:=137) (k:=10) (by decide) (by decide) (by decide) l (false::false::r)
  unfold thinTime at g
  rw [t137] at g
  exact g

private theorem seg148_8 :
    Go (table q0) 8382103 (entry 146 2 0 l (false::false::r)) (entry 135 1 12 l (false::false::r)) :=
  (Go.plus (seg148_7 q0 l r) (m148_8 q0 l r)).time (by decide)

private theorem m148_9 :
    Go (table q0) 691527 (entry 135 1 12 l (false::false::r)) (entry 134 2 12 l (false::false::r)) := by
  have g := left q0 (p:=135) (by decide) (by decide) 1 12 l (false::false::r)
  unfold leftTime at g
  rw [t135,z135] at g
  exact g

private theorem seg148_9 :
    Go (table q0) 9073630 (entry 146 2 0 l (false::false::r)) (entry 134 2 12 l (false::false::r)) :=
  (Go.plus (seg148_8 q0 l r) (m148_9 q0 l r)).time (by decide)

private theorem m148_10 :
    Go (table q0) 419297 (entry 134 2 12 l (false::false::r)) (entry 133 3 12 l (false::false::r)) := by
  have g := left q0 (p:=134) (by decide) (by decide) 2 12 l (false::false::r)
  unfold leftTime at g
  rw [t134,z134] at g
  exact g

private theorem seg148_10 :
    Go (table q0) 9492927 (entry 146 2 0 l (false::false::r)) (entry 133 3 12 l (false::false::r)) :=
  (Go.plus (seg148_9 q0 l r) (m148_10 q0 l r)).time (by decide)

private theorem m148_11 :
    Go (table q0) 1024871 (entry 133 3 12 l (false::false::r)) (entry 132 4 12 l (false::false::r)) := by
  have g := left q0 (p:=133) (by decide) (by decide) 3 12 l (false::false::r)
  unfold leftTime at g
  rw [t133,z133] at g
  exact g

private theorem seg148_11 :
    Go (table q0) 10517798 (entry 146 2 0 l (false::false::r)) (entry 132 4 12 l (false::false::r)) :=
  (Go.plus (seg148_10 q0 l r) (m148_11 q0 l r)).time (by decide)

private theorem m148_12 :
    Go (table q0) 401071 (entry 132 4 12 l (false::false::r)) (entry 131 5 12 l (false::false::r)) := by
  have g := left q0 (p:=132) (by decide) (by decide) 4 12 l (false::false::r)
  unfold leftTime at g
  rw [t132,z132] at g
  exact g

private theorem seg148_12 :
    Go (table q0) 10918869 (entry 146 2 0 l (false::false::r)) (entry 131 5 12 l (false::false::r)) :=
  (Go.plus (seg148_11 q0 l r) (m148_12 q0 l r)).time (by decide)

private theorem m148_13 :
    Go (table q0) 1279675 (entry 131 5 12 l (false::false::r)) (report 131 17 l r) := by
  have g := win q0 (p:=131) (u:=5) (k:=12) (by decide) (by decide) (by decide) l r
  unfold bothTime at g
  rw [show 5+12=17 by rfl,t131,t17] at g
  exact g

private theorem seg148_13 :
    Go (table q0) 12198544 (entry 146 2 0 l (false::false::r)) (report 131 17 l r) :=
  (Go.plus (seg148_12 q0 l r) (m148_13 q0 l r)).time (by decide)

theorem row148 :
    Go (table q0) 12198544 (entry 146 2 0 l (false::false::r)) (report 131 17 l r) :=
  seg148_13 q0 l r

end TM17.Recover
#print axioms TM17.Recover.row98
#print axioms TM17.Recover.row148
