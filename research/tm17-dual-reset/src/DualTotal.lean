import DualExtend
import DualZig
import DualLate
import DualStrip0
import DualStrip1
import DualStrip2
import DualWindow0
import DualWindow1
import DualWindow2
import DualWindow3
import DualWindow4
-- Generated certificates. All transitions are checked by the kernel.
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 12000000
namespace TM17.Dual.Reset

def index : Slot → ℕ
  | none => 0
  | some (w,d,s) => (if w then 34 else 0)+(if d then 17 else 0)+s.val+1

def lookup : ℕ → ℕ → Option ℕ
  | 0 => fun _ => some 0
  | 1 => fun _ => none
  | 2 => fun _ => none
  | 3 => fun _ => some 3
  | 4 => fun _ => none
  | 5 => fun _ => none
  | 6 => fun _ => some 2786
  | 7 => fun _ => some 3580
  | 8 => fun _ => none
  | 9 => fun _ => none
  | 10 => fun
    | 0 => some 4
    | 3 => some 8
    | 4 => some 1372
    | 5 => some 5
    | 6 => some 3342
    | 13 => some 7
    | 14 => some 2154
    | 16 => some 1372
    | 17 => some 2158
    | 20 => some 7
    | 23 => some 2794
    | 24 => some 3588
    | 36 => some 2154
    | 38 => some 1912
    | 39 => some 5
    | 40 => some 13862
    | 48 => some 10346
    | 49 => some 8
    | 50 => some 1912
    | 51 => some 9
    | 53 => some 6
    | 58 => some 3218
    | 67 => some 1916
    | _ => none
  | 11 => fun _ => none
  | 12 => fun _ => none
  | 13 => fun _ => none
  | 14 => fun _ => none
  | 15 => fun _ => none
  | 16 => fun _ => none
  | 17 => fun
    | 0 => some 1
    | 2 => some 3
    | 3 => some 2150
    | 10 => some 2154
    | 16 => some 1368
    | 17 => some 2154
    | 22 => some 3584
    | 23 => some 3492
    | 24 => some 8860
    | 30 => some 3584
    | 31 => some 3588
    | 36 => some 3
    | 37 => some 10334
    | 39 => some 2786
    | 41 => some 3580
    | 44 => some 10346
    | 45 => some 2504
    | 46 => some 9172
    | 47 => some 2786
    | 49 => some 8
    | 50 => some 3344
    | 53 => some 3
    | 54 => some 3592
    | 58 => some 8126
    | 61 => some 3596
    | 67 => some 3350
    | _ => none
  | 18 => fun _ => none
  | 19 => fun _ => some 3584
  | 20 => fun _ => some 7134
  | 21 => fun _ => none
  | 22 => fun _ => some 8860
  | 23 => fun _ => some 8596
  | 24 => fun _ => some 2948
  | 25 => fun _ => none
  | 26 => fun _ => none
  | 27 => fun _ => none
  | 28 => fun _ => none
  | 29 => fun _ => none
  | 30 => fun _ => some 8860
  | 31 => fun _ => some 8866
  | 32 => fun _ => none
  | 33 => fun _ => none
  | 34 => fun
    | 0 => some 1
    | 5 => some 3584
    | 6 => some 3492
    | 7 => some 8860
    | 13 => some 3584
    | 14 => some 3588
    | 17 => some 2158
    | 19 => some 8866
    | 22 => some 2950
    | 23 => some 3314
    | 24 => some 170522
    | 30 => some 2950
    | 31 => some 2952
    | 36 => some 7134
    | 37 => some 75
    | 39 => some 8596
    | 40 => some 8862
    | 41 => some 2948
    | 44 => some 2956
    | 45 => some 3000
    | 46 => some 38774
    | 47 => some 8596
    | 48 => some 8872
    | 49 => some 8
    | 50 => some 8228
    | 53 => some 3
    | 54 => some 2954
    | 58 => some 8196
    | 67 => some 8236
    | _ => none
  | 35 => fun _ => none
  | 36 => fun _ => none
  | 37 => fun _ => some 3
  | 38 => fun _ => none
  | 39 => fun _ => some 3488
  | 40 => fun _ => some 3262
  | 41 => fun _ => some 8854
  | 42 => fun _ => none
  | 43 => fun _ => none
  | 44 => fun _ => none
  | 45 => fun _ => some 570
  | 46 => fun _ => none
  | 47 => fun _ => some 3488
  | 48 => fun _ => some 3588
  | 49 => fun
    | 0 => some 3
    | 2 => some 3592
    | 3 => some 7146
    | 5 => some 4
    | 6 => some 8608
    | 13 => some 6
    | 14 => some 8878
    | 17 => some 8884
    | 20 => some 6
    | 22 => some 2990
    | 23 => some 38774
    | 30 => some 2990
    | 31 => some 2992
    | 36 => some 8878
    | 38 => some 3000
    | 39 => some 4
    | 40 => some 3318
    | 41 => some 2988
    | 44 => some 2996
    | 45 => some 2994
    | 48 => some 2956
    | 49 => some 7
    | 50 => some 3000
    | 51 => some 8
    | 53 => some 5
    | 54 => some 2994
    | 61 => some 8
    | 67 => some 3002
    | _ => none
  | 50 => fun
    | 0 => some 5
    | 2 => some 3596
    | 3 => some 7152
    | 5 => some 6
    | 6 => some 8614
    | 13 => some 8
    | 14 => some 8884
    | 17 => some 8890
    | 20 => some 8
    | 22 => some 2992
    | 23 => some 38786
    | 30 => some 2992
    | 31 => some 2994
    | 36 => some 8884
    | 38 => some 3002
    | 39 => some 6
    | 40 => some 3320
    | 41 => some 2990
    | 44 => some 2998
    | 45 => some 2996
    | 48 => some 2958
    | 49 => some 9
    | 50 => some 3002
    | 51 => some 10
    | 53 => some 7
    | 54 => some 2996
    | 61 => some 17
    | 67 => some 3004
    | _ => none
  | 51 => fun
    | 0 => some 1
    | 1 => some 2814
    | 2 => some 3
    | 7 => some 3488
    | 8 => some 8120
    | 10 => some 7
    | 12 => some 3226
    | 15 => some 3270
    | 19 => some 3588
    | 20 => some 7140
    | 22 => some 2
    | 23 => some 8602
    | 30 => some 4
    | 31 => some 8872
    | 34 => some 8878
    | 36 => some 3
    | 37 => some 3134
    | 38 => some 6
    | 39 => some 3262
    | 40 => some 3596
    | 41 => some 8854
    | 44 => some 7152
    | 45 => some 2810
    | 46 => some 18068
    | 47 => some 3262
    | 48 => some 3592
    | 49 => some 8150
    | 50 => some 568
    | 51 => some 7152
    | 54 => some 5
    | 55 => some 570
    | 56 => some 2
    | 61 => some 9
    | 64 => some 4
    | 65 => some 8138
    | 67 => some 570
    | 68 => some 8144
    | _ => none
  | 52 => fun _ => none
  | 53 => fun _ => some 2
  | 54 => fun _ => some 8872
  | 55 => fun _ => none
  | 56 => fun _ => none
  | 57 => fun _ => none
  | 58 => fun _ => some 2986
  | 59 => fun _ => none
  | 60 => fun _ => none
  | 61 => fun _ => none
  | 62 => fun _ => none
  | 63 => fun _ => none
  | 64 => fun _ => none
  | 65 => fun _ => none
  | 66 => fun _ => none
  | 67 => fun
    | 0 => some 7
    | 2 => some 3600
    | 3 => some 7158
    | 5 => some 8
    | 6 => some 8620
    | 13 => some 10
    | 14 => some 8890
    | 17 => some 8896
    | 20 => some 10
    | 22 => some 2994
    | 23 => some 38798
    | 30 => some 2994
    | 31 => some 2996
    | 36 => some 8890
    | 38 => some 3004
    | 39 => some 8
    | 40 => some 3322
    | 41 => some 2992
    | 44 => some 3000
    | 45 => some 2998
    | 48 => some 2960
    | 49 => some 11
    | 50 => some 3004
    | 51 => some 12
    | 53 => some 9
    | 54 => some 2998
    | 61 => some 21
    | 67 => some 3006
    | _ => none
  | 68 => fun
    | 0 => some 1
    | 2 => some 3588
    | 3 => some 7140
    | 5 => some 2
    | 6 => some 8602
    | 13 => some 4
    | 14 => some 8872
    | 17 => some 8878
    | 20 => some 4
    | 22 => some 2988
    | 23 => some 38762
    | 30 => some 2988
    | 31 => some 2990
    | 36 => some 8872
    | 38 => some 2998
    | 39 => some 2
    | 40 => some 3316
    | 41 => some 2986
    | 44 => some 2994
    | 45 => some 2992
    | 48 => some 2954
    | 49 => some 5
    | 50 => some 2998
    | 51 => some 6
    | 53 => some 3
    | 54 => some 2992
    | 67 => some 3000
    | _ => none
  | _ => fun _ => none

def clock (o : Hole) := lookup (index o.1) (index o.2)

theorem line0LJ (q : Slot) : Answer (some (false,false,9),q) (clock (some (false,false,9),q)) := by
  rcases q with _|⟨w,d,⟨s,h⟩⟩
  · exact case0LJH
  have e : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 := by omega
  cases w <;> cases d <;> rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case0LJ0LA
  · exact case0LJ0LB
  · exact case0LJ0LC
  · exact case0LJ0LD
  · exact case0LJ0LE
  · exact case0LJ0LF
  · exact case0LJ0LG
  · exact case0LJ0LH
  · exact case0LJ0LI
  · exact case0LJ0LJ
  · exact case0LJ0LK
  · exact case0LJ0LL
  · exact case0LJ0LM
  · exact case0LJ0LN
  · exact case0LJ0LO
  · exact case0LJ0LP
  · exact case0LJ0LQ
  · exact case0LJ0RA
  · exact case0LJ0RB
  · exact case0LJ0RC
  · exact case0LJ0RD
  · exact case0LJ0RE
  · exact case0LJ0RF
  · exact case0LJ0RG
  · exact case0LJ0RH
  · exact case0LJ0RI
  · exact case0LJ0RJ
  · exact case0LJ0RK
  · exact case0LJ0RL
  · exact case0LJ0RM
  · exact case0LJ0RN
  · exact case0LJ0RO
  · exact case0LJ0RP
  · exact case0LJ0RQ
  · exact case0LJ1LA
  · exact case0LJ1LB
  · exact case0LJ1LC
  · exact case0LJ1LD
  · exact case0LJ1LE
  · exact case0LJ1LF
  · exact case0LJ1LG
  · exact case0LJ1LH
  · exact case0LJ1LI
  · exact case0LJ1LJ
  · exact case0LJ1LK
  · exact case0LJ1LL
  · exact case0LJ1LM
  · exact case0LJ1LN
  · exact case0LJ1LO
  · exact case0LJ1LP
  · exact case0LJ1LQ
  · exact case0LJ1RA
  · exact case0LJ1RB
  · exact case0LJ1RC
  · exact case0LJ1RD
  · exact case0LJ1RE
  · exact case0LJ1RF
  · exact case0LJ1RG
  · exact case0LJ1RH
  · exact case0LJ1RI
  · exact case0LJ1RJ
  · exact case0LJ1RK
  · exact case0LJ1RL
  · exact case0LJ1RM
  · exact case0LJ1RN
  · exact case0LJ1RO
  · exact case0LJ1RP
  · exact case0LJ1RQ

theorem line0LQ (q : Slot) : Answer (some (false,false,16),q) (clock (some (false,false,16),q)) := by
  rcases q with _|⟨w,d,⟨s,h⟩⟩
  · exact case0LQH
  have e : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 := by omega
  cases w <;> cases d <;> rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case0LQ0LA
  · exact case0LQ0LB
  · exact case0LQ0LC
  · exact case0LQ0LD
  · exact case0LQ0LE
  · exact case0LQ0LF
  · exact case0LQ0LG
  · exact case0LQ0LH
  · exact case0LQ0LI
  · exact case0LQ0LJ
  · exact case0LQ0LK
  · exact case0LQ0LL
  · exact case0LQ0LM
  · exact case0LQ0LN
  · exact case0LQ0LO
  · exact case0LQ0LP
  · exact case0LQ0LQ
  · exact case0LQ0RA
  · exact case0LQ0RB
  · exact case0LQ0RC
  · exact case0LQ0RD
  · exact case0LQ0RE
  · exact case0LQ0RF
  · exact case0LQ0RG
  · exact case0LQ0RH
  · exact case0LQ0RI
  · exact case0LQ0RJ
  · exact case0LQ0RK
  · exact case0LQ0RL
  · exact case0LQ0RM
  · exact case0LQ0RN
  · exact case0LQ0RO
  · exact case0LQ0RP
  · exact case0LQ0RQ
  · exact case0LQ1LA
  · exact case0LQ1LB
  · exact case0LQ1LC
  · exact case0LQ1LD
  · exact case0LQ1LE
  · exact case0LQ1LF
  · exact case0LQ1LG
  · exact case0LQ1LH
  · exact case0LQ1LI
  · exact case0LQ1LJ
  · exact case0LQ1LK
  · exact case0LQ1LL
  · exact case0LQ1LM
  · exact case0LQ1LN
  · exact case0LQ1LO
  · exact case0LQ1LP
  · exact case0LQ1LQ
  · exact case0LQ1RA
  · exact case0LQ1RB
  · exact case0LQ1RC
  · exact case0LQ1RD
  · exact case0LQ1RE
  · exact case0LQ1RF
  · exact case0LQ1RG
  · exact case0LQ1RH
  · exact case0LQ1RI
  · exact case0LQ1RJ
  · exact case0LQ1RK
  · exact case0LQ1RL
  · exact case0LQ1RM
  · exact case0LQ1RN
  · exact case0LQ1RO
  · exact case0LQ1RP
  · exact case0LQ1RQ

theorem line0RQ (q : Slot) : Answer (some (false,true,16),q) (clock (some (false,true,16),q)) := by
  rcases q with _|⟨w,d,⟨s,h⟩⟩
  · exact case0RQH
  have e : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 := by omega
  cases w <;> cases d <;> rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case0RQ0LA
  · exact case0RQ0LB
  · exact case0RQ0LC
  · exact case0RQ0LD
  · exact case0RQ0LE
  · exact case0RQ0LF
  · exact case0RQ0LG
  · exact case0RQ0LH
  · exact case0RQ0LI
  · exact case0RQ0LJ
  · exact case0RQ0LK
  · exact case0RQ0LL
  · exact case0RQ0LM
  · exact case0RQ0LN
  · exact case0RQ0LO
  · exact case0RQ0LP
  · exact case0RQ0LQ
  · exact case0RQ0RA
  · exact case0RQ0RB
  · exact case0RQ0RC
  · exact case0RQ0RD
  · exact case0RQ0RE
  · exact case0RQ0RF
  · exact case0RQ0RG
  · exact case0RQ0RH
  · exact case0RQ0RI
  · exact case0RQ0RJ
  · exact case0RQ0RK
  · exact case0RQ0RL
  · exact case0RQ0RM
  · exact case0RQ0RN
  · exact case0RQ0RO
  · exact case0RQ0RP
  · exact case0RQ0RQ
  · exact case0RQ1LA
  · exact case0RQ1LB
  · exact case0RQ1LC
  · exact case0RQ1LD
  · exact case0RQ1LE
  · exact case0RQ1LF
  · exact case0RQ1LG
  · exact case0RQ1LH
  · exact case0RQ1LI
  · exact case0RQ1LJ
  · exact case0RQ1LK
  · exact case0RQ1LL
  · exact case0RQ1LM
  · exact case0RQ1LN
  · exact case0RQ1LO
  · exact case0RQ1LP
  · exact case0RQ1LQ
  · exact case0RQ1RA
  · exact case0RQ1RB
  · exact case0RQ1RC
  · exact case0RQ1RD
  · exact case0RQ1RE
  · exact case0RQ1RF
  · exact case0RQ1RG
  · exact case0RQ1RH
  · exact case0RQ1RI
  · exact case0RQ1RJ
  · exact case0RQ1RK
  · exact case0RQ1RL
  · exact case0RQ1RM
  · exact case0RQ1RN
  · exact case0RQ1RO
  · exact case0RQ1RP
  · exact case0RQ1RQ

theorem line1LO (q : Slot) : Answer (some (true,false,14),q) (clock (some (true,false,14),q)) := by
  rcases q with _|⟨w,d,⟨s,h⟩⟩
  · exact case1LOH
  have e : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 := by omega
  cases w <;> cases d <;> rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case1LO0LA
  · exact case1LO0LB
  · exact case1LO0LC
  · exact case1LO0LD
  · exact case1LO0LE
  · exact case1LO0LF
  · exact case1LO0LG
  · exact case1LO0LH
  · exact case1LO0LI
  · exact case1LO0LJ
  · exact case1LO0LK
  · exact case1LO0LL
  · exact case1LO0LM
  · exact case1LO0LN
  · exact case1LO0LO
  · exact case1LO0LP
  · exact case1LO0LQ
  · exact case1LO0RA
  · exact case1LO0RB
  · exact case1LO0RC
  · exact case1LO0RD
  · exact case1LO0RE
  · exact case1LO0RF
  · exact case1LO0RG
  · exact case1LO0RH
  · exact case1LO0RI
  · exact case1LO0RJ
  · exact case1LO0RK
  · exact case1LO0RL
  · exact case1LO0RM
  · exact case1LO0RN
  · exact case1LO0RO
  · exact case1LO0RP
  · exact case1LO0RQ
  · exact case1LO1LA
  · exact case1LO1LB
  · exact case1LO1LC
  · exact case1LO1LD
  · exact case1LO1LE
  · exact case1LO1LF
  · exact case1LO1LG
  · exact case1LO1LH
  · exact case1LO1LI
  · exact case1LO1LJ
  · exact case1LO1LK
  · exact case1LO1LL
  · exact case1LO1LM
  · exact case1LO1LN
  · exact case1LO1LO
  · exact case1LO1LP
  · exact case1LO1LQ
  · exact case1LO1RA
  · exact case1LO1RB
  · exact case1LO1RC
  · exact case1LO1RD
  · exact case1LO1RE
  · exact case1LO1RF
  · exact case1LO1RG
  · exact case1LO1RH
  · exact case1LO1RI
  · exact case1LO1RJ
  · exact case1LO1RK
  · exact case1LO1RL
  · exact case1LO1RM
  · exact case1LO1RN
  · exact case1LO1RO
  · exact case1LO1RP
  · exact case1LO1RQ

theorem line1LP (q : Slot) : Answer (some (true,false,15),q) (clock (some (true,false,15),q)) := by
  rcases q with _|⟨w,d,⟨s,h⟩⟩
  · exact case1LPH
  have e : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 := by omega
  cases w <;> cases d <;> rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case1LP0LA
  · exact case1LP0LB
  · exact case1LP0LC
  · exact case1LP0LD
  · exact case1LP0LE
  · exact case1LP0LF
  · exact case1LP0LG
  · exact case1LP0LH
  · exact case1LP0LI
  · exact case1LP0LJ
  · exact case1LP0LK
  · exact case1LP0LL
  · exact case1LP0LM
  · exact case1LP0LN
  · exact case1LP0LO
  · exact case1LP0LP
  · exact case1LP0LQ
  · exact case1LP0RA
  · exact case1LP0RB
  · exact case1LP0RC
  · exact case1LP0RD
  · exact case1LP0RE
  · exact case1LP0RF
  · exact case1LP0RG
  · exact case1LP0RH
  · exact case1LP0RI
  · exact case1LP0RJ
  · exact case1LP0RK
  · exact case1LP0RL
  · exact case1LP0RM
  · exact case1LP0RN
  · exact case1LP0RO
  · exact case1LP0RP
  · exact case1LP0RQ
  · exact case1LP1LA
  · exact case1LP1LB
  · exact case1LP1LC
  · exact case1LP1LD
  · exact case1LP1LE
  · exact case1LP1LF
  · exact case1LP1LG
  · exact case1LP1LH
  · exact case1LP1LI
  · exact case1LP1LJ
  · exact case1LP1LK
  · exact case1LP1LL
  · exact case1LP1LM
  · exact case1LP1LN
  · exact case1LP1LO
  · exact case1LP1LP
  · exact case1LP1LQ
  · exact case1LP1RA
  · exact case1LP1RB
  · exact case1LP1RC
  · exact case1LP1RD
  · exact case1LP1RE
  · exact case1LP1RF
  · exact case1LP1RG
  · exact case1LP1RH
  · exact case1LP1RI
  · exact case1LP1RJ
  · exact case1LP1RK
  · exact case1LP1RL
  · exact case1LP1RM
  · exact case1LP1RN
  · exact case1LP1RO
  · exact case1LP1RP
  · exact case1LP1RQ

theorem line1LQ (q : Slot) : Answer (some (true,false,16),q) (clock (some (true,false,16),q)) := by
  rcases q with _|⟨w,d,⟨s,h⟩⟩
  · exact case1LQH
  have e : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 := by omega
  cases w <;> cases d <;> rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case1LQ0LA
  · exact case1LQ0LB
  · exact case1LQ0LC
  · exact case1LQ0LD
  · exact case1LQ0LE
  · exact case1LQ0LF
  · exact case1LQ0LG
  · exact case1LQ0LH
  · exact case1LQ0LI
  · exact case1LQ0LJ
  · exact case1LQ0LK
  · exact case1LQ0LL
  · exact case1LQ0LM
  · exact case1LQ0LN
  · exact case1LQ0LO
  · exact case1LQ0LP
  · exact case1LQ0LQ
  · exact case1LQ0RA
  · exact case1LQ0RB
  · exact case1LQ0RC
  · exact case1LQ0RD
  · exact case1LQ0RE
  · exact case1LQ0RF
  · exact case1LQ0RG
  · exact case1LQ0RH
  · exact case1LQ0RI
  · exact case1LQ0RJ
  · exact case1LQ0RK
  · exact case1LQ0RL
  · exact case1LQ0RM
  · exact case1LQ0RN
  · exact case1LQ0RO
  · exact case1LQ0RP
  · exact case1LQ0RQ
  · exact case1LQ1LA
  · exact case1LQ1LB
  · exact case1LQ1LC
  · exact case1LQ1LD
  · exact case1LQ1LE
  · exact case1LQ1LF
  · exact case1LQ1LG
  · exact case1LQ1LH
  · exact case1LQ1LI
  · exact case1LQ1LJ
  · exact case1LQ1LK
  · exact case1LQ1LL
  · exact case1LQ1LM
  · exact case1LQ1LN
  · exact case1LQ1LO
  · exact case1LQ1LP
  · exact case1LQ1LQ
  · exact case1LQ1RA
  · exact case1LQ1RB
  · exact case1LQ1RC
  · exact case1LQ1RD
  · exact case1LQ1RE
  · exact case1LQ1RF
  · exact case1LQ1RG
  · exact case1LQ1RH
  · exact case1LQ1RI
  · exact case1LQ1RJ
  · exact case1LQ1RK
  · exact case1LQ1RL
  · exact case1LQ1RM
  · exact case1LQ1RN
  · exact case1LQ1RO
  · exact case1LQ1RP
  · exact case1LQ1RQ

theorem line1RP (q : Slot) : Answer (some (true,true,15),q) (clock (some (true,true,15),q)) := by
  rcases q with _|⟨w,d,⟨s,h⟩⟩
  · exact case1RPH
  have e : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 := by omega
  cases w <;> cases d <;> rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case1RP0LA
  · exact case1RP0LB
  · exact case1RP0LC
  · exact case1RP0LD
  · exact case1RP0LE
  · exact case1RP0LF
  · exact case1RP0LG
  · exact case1RP0LH
  · exact case1RP0LI
  · exact case1RP0LJ
  · exact case1RP0LK
  · exact case1RP0LL
  · exact case1RP0LM
  · exact case1RP0LN
  · exact case1RP0LO
  · exact case1RP0LP
  · exact case1RP0LQ
  · exact case1RP0RA
  · exact case1RP0RB
  · exact case1RP0RC
  · exact case1RP0RD
  · exact case1RP0RE
  · exact case1RP0RF
  · exact case1RP0RG
  · exact case1RP0RH
  · exact case1RP0RI
  · exact case1RP0RJ
  · exact case1RP0RK
  · exact case1RP0RL
  · exact case1RP0RM
  · exact case1RP0RN
  · exact case1RP0RO
  · exact case1RP0RP
  · exact case1RP0RQ
  · exact case1RP1LA
  · exact case1RP1LB
  · exact case1RP1LC
  · exact case1RP1LD
  · exact case1RP1LE
  · exact case1RP1LF
  · exact case1RP1LG
  · exact case1RP1LH
  · exact case1RP1LI
  · exact case1RP1LJ
  · exact case1RP1LK
  · exact case1RP1LL
  · exact case1RP1LM
  · exact case1RP1LN
  · exact case1RP1LO
  · exact case1RP1LP
  · exact case1RP1LQ
  · exact case1RP1RA
  · exact case1RP1RB
  · exact case1RP1RC
  · exact case1RP1RD
  · exact case1RP1RE
  · exact case1RP1RF
  · exact case1RP1RG
  · exact case1RP1RH
  · exact case1RP1RI
  · exact case1RP1RJ
  · exact case1RP1RK
  · exact case1RP1RL
  · exact case1RP1RM
  · exact case1RP1RN
  · exact case1RP1RO
  · exact case1RP1RP
  · exact case1RP1RQ

theorem line1RQ (q : Slot) : Answer (some (true,true,16),q) (clock (some (true,true,16),q)) := by
  rcases q with _|⟨w,d,⟨s,h⟩⟩
  · exact case1RQH
  have e : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 := by omega
  cases w <;> cases d <;> rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case1RQ0LA
  · exact case1RQ0LB
  · exact case1RQ0LC
  · exact case1RQ0LD
  · exact case1RQ0LE
  · exact case1RQ0LF
  · exact case1RQ0LG
  · exact case1RQ0LH
  · exact case1RQ0LI
  · exact case1RQ0LJ
  · exact case1RQ0LK
  · exact case1RQ0LL
  · exact case1RQ0LM
  · exact case1RQ0LN
  · exact case1RQ0LO
  · exact case1RQ0LP
  · exact case1RQ0LQ
  · exact case1RQ0RA
  · exact case1RQ0RB
  · exact case1RQ0RC
  · exact case1RQ0RD
  · exact case1RQ0RE
  · exact case1RQ0RF
  · exact case1RQ0RG
  · exact case1RQ0RH
  · exact case1RQ0RI
  · exact case1RQ0RJ
  · exact case1RQ0RK
  · exact case1RQ0RL
  · exact case1RQ0RM
  · exact case1RQ0RN
  · exact case1RQ0RO
  · exact case1RQ0RP
  · exact case1RQ0RQ
  · exact case1RQ1LA
  · exact case1RQ1LB
  · exact case1RQ1LC
  · exact case1RQ1LD
  · exact case1RQ1LE
  · exact case1RQ1LF
  · exact case1RQ1LG
  · exact case1RQ1LH
  · exact case1RQ1LI
  · exact case1RQ1LJ
  · exact case1RQ1LK
  · exact case1RQ1LL
  · exact case1RQ1LM
  · exact case1RQ1LN
  · exact case1RQ1LO
  · exact case1RQ1LP
  · exact case1RQ1LQ
  · exact case1RQ1RA
  · exact case1RQ1RB
  · exact case1RQ1RC
  · exact case1RQ1RD
  · exact case1RQ1RE
  · exact case1RQ1RF
  · exact case1RQ1RG
  · exact case1RQ1RH
  · exact case1RQ1RI
  · exact case1RQ1RJ
  · exact case1RQ1RK
  · exact case1RQ1RL
  · exact case1RQ1RM
  · exact case1RQ1RN
  · exact case1RQ1RO
  · exact case1RQ1RP
  · exact case1RQ1RQ

theorem verdict (o : Hole) : Answer o (clock o) := by
  obtain ⟨j,q⟩ := o
  rcases j with _|⟨w,d,⟨s,h⟩⟩
  · exact caseHX q
  have e : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 := by omega
  cases w <;> cases d <;> rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case0LAX q
  · exact case0LBX q
  · exact case0LCX q
  · exact case0LDX q
  · exact case0LEX q
  · exact case0LFX q
  · exact case0LGX q
  · exact case0LHX q
  · exact case0LIX q
  · exact line0LJ q
  · exact case0LKX q
  · exact case0LLX q
  · exact case0LMX q
  · exact case0LNX q
  · exact case0LOX q
  · exact case0LPX q
  · exact line0LQ q
  · exact case0RAX q
  · exact case0RBX q
  · exact case0RCX q
  · exact case0RDX q
  · exact case0REX q
  · exact case0RFX q
  · exact case0RGX q
  · exact case0RHX q
  · exact case0RIX q
  · exact case0RJX q
  · exact case0RKX q
  · exact case0RLX q
  · exact case0RMX q
  · exact case0RNX q
  · exact case0ROX q
  · exact case0RPX q
  · exact line0RQ q
  · exact case1LAX q
  · exact case1LBX q
  · exact case1LCX q
  · exact case1LDX q
  · exact case1LEX q
  · exact case1LFX q
  · exact case1LGX q
  · exact case1LHX q
  · exact case1LIX q
  · exact case1LJX q
  · exact case1LKX q
  · exact case1LLX q
  · exact case1LMX q
  · exact case1LNX q
  · exact line1LO q
  · exact line1LP q
  · exact line1LQ q
  · exact case1RAX q
  · exact case1RBX q
  · exact case1RCX q
  · exact case1RDX q
  · exact case1REX q
  · exact case1RFX q
  · exact case1RGX q
  · exact case1RHX q
  · exact case1RIX q
  · exact case1RJX q
  · exact case1RKX q
  · exact case1RLX q
  · exact case1RMX q
  · exact case1RNX q
  · exact case1ROX q
  · exact line1RP q
  · exact line1RQ q
theorem total (o : Hole) : Outcome o (clock o) := (verdict o).forget

end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.verdict
