import BirthWays
import BirthSmall0
import BirthSmall1
import BirthSmall2
import BirthSmall3
-- Generated trace certificates. Every transition is checked in Lean.
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
namespace TM17.Stride.Birth
open Dual (Slot counter)


def index : Slot → ℕ
  | none => 0
  | some (w,d,s) => (if w then 34 else 0)+(if d then 17 else 0)+s.val+1

def lookup0 : ℕ → Option ℕ
  | 0 => some 0
  | 53 => some 2
  | _ => none

theorem all0 (o : Slot) : From o 0 (lookup0 (index o)) := by
  rcases o with _|⟨w,d,⟨s,h⟩⟩
  · exact waystop0
  have e : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 := by omega
  cases w <;> cases d <;> rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact way0LA0
  · exact way0LB0
  · exact way0LC0
  · exact way0LD0
  · exact way0LE0
  · exact way0LF0
  · exact way0LG0
  · exact way0LH0
  · exact way0LI0
  · exact way0LJ0
  · exact way0LK0
  · exact way0LL0
  · exact way0LM0
  · exact way0LN0
  · exact way0LO0
  · exact way0LP0
  · exact way0LQ0
  · exact way0RA0
  · exact way0RB0
  · exact way0RC0
  · exact way0RD0
  · exact way0RE0
  · exact way0RF0
  · exact way0RG0
  · exact way0RH0
  · exact way0RI0
  · exact way0RJ0
  · exact way0RK0
  · exact way0RL0
  · exact way0RM0
  · exact way0RN0
  · exact way0RO0
  · exact way0RP0
  · exact way0RQ0
  · exact way1LA0
  · exact way1LB0
  · exact way1LC0
  · exact way1LD0
  · exact way1LE0
  · exact way1LF0
  · exact way1LG0
  · exact way1LH0
  · exact way1LI0
  · exact way1LJ0
  · exact way1LK0
  · exact way1LL0
  · exact way1LM0
  · exact way1LN0
  · exact way1LO0
  · exact way1LP0
  · exact way1LQ0
  · exact way1RA0
  · exact way1RB0
  · exact way1RC0
  · exact way1RD0
  · exact way1RE0
  · exact way1RF0
  · exact way1RG0
  · exact way1RH0
  · exact way1RI0
  · exact way1RJ0
  · exact way1RK0
  · exact way1RL0
  · exact way1RM0
  · exact way1RN0
  · exact way1RO0
  · exact way1RP0
  · exact way1RQ0

def lookup1 : ℕ → Option ℕ
  | 0 => some 0
  | 17 => some 3
  | 44 => some 10
  | 46 => some 40
  | 51 => some 3
  | 53 => some 2
  | _ => none

theorem all1 (o : Slot) : From o 1 (lookup1 (index o)) := by
  rcases o with _|⟨w,d,⟨s,h⟩⟩
  · exact waystop1
  have e : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 := by omega
  cases w <;> cases d <;> rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact way0LA1
  · exact way0LB1
  · exact way0LC1
  · exact way0LD1
  · exact way0LE1
  · exact way0LF1
  · exact way0LG1
  · exact way0LH1
  · exact way0LI1
  · exact way0LJ1
  · exact way0LK1
  · exact way0LL1
  · exact way0LM1
  · exact way0LN1
  · exact way0LO1
  · exact way0LP1
  · exact way0LQ1
  · exact way0RA1
  · exact way0RB1
  · exact way0RC1
  · exact way0RD1
  · exact way0RE1
  · exact way0RF1
  · exact way0RG1
  · exact way0RH1
  · exact way0RI1
  · exact way0RJ1
  · exact way0RK1
  · exact way0RL1
  · exact way0RM1
  · exact way0RN1
  · exact way0RO1
  · exact way0RP1
  · exact way0RQ1
  · exact way1LA1
  · exact way1LB1
  · exact way1LC1
  · exact way1LD1
  · exact way1LE1
  · exact way1LF1
  · exact way1LG1
  · exact way1LH1
  · exact way1LI1
  · exact way1LJ1
  · exact way1LK1
  · exact way1LL1
  · exact way1LM1
  · exact way1LN1
  · exact way1LO1
  · exact way1LP1
  · exact way1LQ1
  · exact way1RA1
  · exact way1RB1
  · exact way1RC1
  · exact way1RD1
  · exact way1RE1
  · exact way1RF1
  · exact way1RG1
  · exact way1RH1
  · exact way1RI1
  · exact way1RJ1
  · exact way1RK1
  · exact way1RL1
  · exact way1RM1
  · exact way1RN1
  · exact way1RO1
  · exact way1RP1
  · exact way1RQ1

def lookup2 : ℕ → Option ℕ
  | 0 => some 0
  | 6 => some 23
  | 7 => some 57
  | 17 => some 3
  | 19 => some 59
  | 20 => some 15
  | 22 => some 630
  | 23 => some 630
  | 30 => some 630
  | 31 => some 634
  | 39 => some 57
  | 40 => some 35
  | 41 => some 626
  | 44 => some 10
  | 45 => some 31
  | 47 => some 57
  | 48 => some 61
  | 49 => some 642
  | 50 => some 646
  | 51 => some 3
  | 53 => some 2
  | 67 => some 650
  | 68 => some 638
  | _ => none

theorem all2 (o : Slot) : From o 2 (lookup2 (index o)) := by
  rcases o with _|⟨w,d,⟨s,h⟩⟩
  · exact waystop2
  have e : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 := by omega
  cases w <;> cases d <;> rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact way0LA2
  · exact way0LB2
  · exact way0LC2
  · exact way0LD2
  · exact way0LE2
  · exact way0LF2
  · exact way0LG2
  · exact way0LH2
  · exact way0LI2
  · exact way0LJ2
  · exact way0LK2
  · exact way0LL2
  · exact way0LM2
  · exact way0LN2
  · exact way0LO2
  · exact way0LP2
  · exact way0LQ2
  · exact way0RA2
  · exact way0RB2
  · exact way0RC2
  · exact way0RD2
  · exact way0RE2
  · exact way0RF2
  · exact way0RG2
  · exact way0RH2
  · exact way0RI2
  · exact way0RJ2
  · exact way0RK2
  · exact way0RL2
  · exact way0RM2
  · exact way0RN2
  · exact way0RO2
  · exact way0RP2
  · exact way0RQ2
  · exact way1LA2
  · exact way1LB2
  · exact way1LC2
  · exact way1LD2
  · exact way1LE2
  · exact way1LF2
  · exact way1LG2
  · exact way1LH2
  · exact way1LI2
  · exact way1LJ2
  · exact way1LK2
  · exact way1LL2
  · exact way1LM2
  · exact way1LN2
  · exact way1LO2
  · exact way1LP2
  · exact way1LQ2
  · exact way1RA2
  · exact way1RB2
  · exact way1RC2
  · exact way1RD2
  · exact way1RE2
  · exact way1RF2
  · exact way1RG2
  · exact way1RH2
  · exact way1RI2
  · exact way1RJ2
  · exact way1RK2
  · exact way1RL2
  · exact way1RM2
  · exact way1RN2
  · exact way1RO2
  · exact way1RP2
  · exact way1RQ2


/-- Each blank start either reaches one of the three seeds or drifts left. -/
def clock (o : Slot) : Fin 17 → Option ℕ
  | 0 => (lookup2 (index o)).map (4+·)
  | 3 => (lookup0 (index o)).map (2+·)
  | 8 => (lookup2 (index o)).map (5+·)
  | 9 => (lookup0 (index o)).map (0+·)
  | 10 => (lookup1 (index o)).map (3+·)
  | 14 => (lookup0 (index o)).map (1+·)
  | 15 => (lookup0 (index o)).map (3+·)
  | _ => none

theorem startView (s : Fin 17) (k n : ℕ) :
    view (R (k:=17) s (zero k []) (zero (n+1) [])) = blank s := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => exact allZero_zero k allZero_nil j
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => exact allZero_zero n allZero_nil j

theorem total (o : Slot) (s : Fin 17) :
    Result o (blank s) (clock o s) := by
  obtain ⟨s,h⟩ := s
  have e : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [←startView _ 7 28]
    exact (cert o 4 (R 0 (zero 7 []) (zero 29 [])) (block 0 2 24) rfl).prefixDone (all2 o)
  · rw [←startView _ 9 24]
    exact (cert o 2 (R 1 (zero 9 []) (zero 25 [])) (R 6 (zero 7 []) (false::(zero 26 []))) rfl).lift
      (leftForever 6 true 7 (zero 26 []) rfl (fun _ => rfl))
  · rw [←startView _ 9 24]
    exact (cert o 4 (R 2 (zero 9 []) (zero 25 [])) (R 6 (zero 5 []) (false::(zero 2 (one 2 (zero 24 []))))) rfl).lift
      (leftForever 6 true 5 (zero 2 (one 2 (zero 24 []))) rfl (fun _ => rfl))
  · rw [←startView _ 7 26]
    exact (cert o 2 (R 3 (zero 7 []) (zero 27 [])) (block 0 0 24) rfl).prefixDone (all0 o)
  · rw [←startView _ 9 24]
    exact (cert o 1 (R 4 (zero 9 []) (zero 25 [])) (R 6 (zero 8 []) (false::(zero 25 []))) rfl).lift
      (leftForever 6 true 8 (zero 25 []) rfl (fun _ => rfl))
  · rw [←startView _ 9 24]
    exact (cert o 2 (R 5 (zero 9 []) (zero 25 [])) (R 6 (zero 7 []) (false::(zero 1 (one 1 (zero 24 []))))) rfl).lift
      (leftForever 6 true 7 (zero 1 (one 1 (zero 24 []))) rfl (fun _ => rfl))
  · rw [←startView _ 9 24]
    exact (cert o 0 (R 6 (zero 9 []) (zero 25 [])) (R 6 (zero 9 []) (false::(zero 24 []))) rfl).lift
      (leftForever 6 true 9 (zero 24 []) rfl (fun _ => rfl))
  · rw [←startView _ 9 24]
    exact (cert o 0 (R 7 (zero 9 []) (zero 25 [])) (R 7 (zero 9 []) (false::(zero 24 []))) rfl).lift
      (leftForever 7 true 9 (zero 24 []) rfl (fun _ => rfl))
  · rw [←startView _ 6 29]
    exact (cert o 5 (R 8 (zero 6 []) (zero 30 [])) (block 0 2 24) rfl).prefixDone (all2 o)
  · rw [←startView _ 9 24]
    exact (cert o 0 (R 9 (zero 9 []) (zero 25 [])) (block 0 0 24) rfl).prefixDone (all0 o)
  · rw [←startView _ 7 27]
    exact (cert o 3 (R 10 (zero 7 []) (zero 28 [])) (block 0 1 24) rfl).prefixDone (all1 o)
  · rw [←startView _ 9 24]
    exact (cert o 7 (R 11 (zero 9 []) (zero 25 [])) (R 7 (zero 8 []) (false::(zero 25 []))) rfl).lift
      (leftForever 7 true 8 (zero 25 []) rfl (fun _ => rfl))
  · rw [←startView _ 9 24]
    exact (cert o 1 (R 12 (zero 9 []) (zero 25 [])) (R 6 (zero 8 []) (false::(zero 25 []))) rfl).lift
      (leftForever 6 true 8 (zero 25 []) rfl (fun _ => rfl))
  · rw [←startView _ 9 24]
    exact (cert o 3 (R 13 (zero 9 []) (zero 25 [])) (R 6 (zero 8 []) (false::(zero 25 []))) rfl).lift
      (leftForever 6 true 8 (zero 25 []) rfl (fun _ => rfl))
  · rw [←startView _ 8 25]
    exact (cert o 1 (R 14 (zero 8 []) (zero 26 [])) (block 0 0 24) rfl).prefixDone (all0 o)
  · rw [←startView _ 8 25]
    exact (cert o 3 (R 15 (zero 8 []) (zero 26 [])) (block 0 0 24) rfl).prefixDone (all0 o)
  · rw [←startView _ 9 24]
    exact (cert o 3 (R 16 (zero 9 []) (zero 25 [])) (R 6 (zero 6 []) (false::(zero 2 (one 1 (zero 24 []))))) rfl).lift
      (leftForever 6 true 6 (zero 2 (one 1 (zero 24 []))) rfl (fun _ => rfl))

theorem impossible (o : Slot) (s : Fin 17) {p q : ℕ} (hp : 3≤p) (op : p%2=1)
    (hq : 3≤q) (oq : q%2=1) (t : ℕ) :
    run (board o) (blank s) t ≠ some (Dual.pair' p q) :=
  noInput (total o s) hp op hq oq

theorem noEvenRow (o : Slot) (s : Fin 17) {n : ℕ} (hn : 6≤n) (ev : n%2=0) (t : ℕ) :
    run (board o) (blank s) t ≠ some (input n) :=
  impossible o s (by omega : 3≤n-3) (by omega) (by decide : 3≤3) (by decide) t


end TM17.Stride.Birth
#print axioms TM17.Stride.Birth.impossible
