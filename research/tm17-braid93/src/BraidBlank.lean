import BraidRow
/-! Exact 17-state blank prefix. Each certificate states the whole
relative binary tape at a checkpoint, with no compressed time steps. -/
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 40000
namespace TM17.Braid.Blank
local notation "M" => table launchWord
def init : Tape 17 := ⟨0,[false,false],false,zero 26 []⟩
theorem start : view init=blank 0 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | ofNat j => cases j with
    | zero => rfl
    | succ j => exact allZero_zero 26 allZero_nil j
  | negSucc j => exact allZero_zero 2 allZero_nil j

def s1150 : Tape 17 := ⟨1,
  [false,true,false,false,true,true,false,true,true,true,true,false,true,true,true,true,true,true,false,false], false,
  [false,false,false,false,false,false,false,false]⟩
theorem g1150 : Go M 1150 init s1150 := by
  unfold Go
  decide +kernel

def s2300 : Tape 17 := ⟨11,
  [false,false,false,false,false,false,false,true,false,false], true,
  [true,true,false,true,true,true,true,true,true,false,true,false,false,false,false,false,false,false]⟩
theorem g2300 : Go M 1150 s1150 s2300 := by
  unfold Go
  decide +kernel

def s3450 : Tape 17 := ⟨11,
  [false,false,false,false,false,true,true,true,true,true,true,true,true,true,false,false], true,
  [false,true,true,false,true,false,false,false,false,false,false,false]⟩
theorem g3450 : Go M 1150 s2300 s3450 := by
  unfold Go
  decide +kernel

def s4600 : Tape 17 := ⟨12,
  [false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false], true,
  [true,false,false,false,false,false,false,false]⟩
theorem g4600 : Go M 1150 s3450 s4600 := by
  unfold Go
  decide +kernel

def s5750 : Tape 17 := ⟨8,
  [true,true,false,false], true,
  [true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false,false,false,false,false]⟩
theorem g5750 : Go M 1150 s4600 s5750 := by
  unfold Go
  decide +kernel

def s6900 : Tape 17 := ⟨6,
  [true,false,false,false,false,false,true,true,true,true,true,true,false,false], false,
  [true,false,true,true,true,true,true,false,true,false,false,false,false,false]⟩
theorem g6900 : Go M 1150 s5750 s6900 := by
  unfold Go
  decide +kernel

def s8050 : Tape 17 := ⟨12,
  [false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false], false,
  [true,true,true,false,true,false,false,false,false,false]⟩
theorem g8050 : Go M 1150 s6900 s8050 := by
  unfold Go
  decide +kernel

def s9200 : Tape 17 := ⟨11,
  [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false], true,
  [false,false,true,false,true,false,false,false,false,false]⟩
theorem g9200 : Go M 1150 s8050 s9200 := by
  unfold Go
  decide +kernel

def s10350 : Tape 17 := ⟨7,
  [false,false,false,false,true,true,false,false], false,
  [true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false]⟩
theorem g10350 : Go M 1150 s9200 s10350 := by
  unfold Go
  decide +kernel

def s11500 : Tape 17 := ⟨6,
  [true,false,false,false,false,true,true,true,false,false], false,
  [true,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false]⟩
theorem g11500 : Go M 1150 s10350 s11500 := by
  unfold Go
  decide +kernel

def s12650 : Tape 17 := ⟨5,
  [false,false,false,false,true,false,false,false,false,false,false,false,true,true,true,true,false,false], false,
  [true,true,true,true,true,true,false,true,false,false]⟩
theorem g12650 : Go M 1150 s11500 s12650 := by
  unfold Go
  decide +kernel

def s13800 : Tape 17 := ⟨11,
  [false,false,true,true,false,false], true,
  [true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,false,false]⟩
theorem g13800 : Go M 1150 s12650 s13800 := by
  unfold Go
  decide +kernel

def s14950 : Tape 17 := ⟨1,
  [false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false], true,
  [true,true,true,false,true,true,false,false]⟩
theorem g14950 : Go M 1150 s13800 s14950 := by
  unfold Go
  decide +kernel

def s16099 := pair 20 2 [] []
theorem g16099 : Go M 1149 s14950 s16099 := by
  unfold Go
  decide +kernel

theorem path : Go M 16099 init (pair 20 2 [] []) :=
  (((((((((((((g1150.plus g2300).plus g3450).plus g4600).plus g5750).plus g6900).plus g8050).plus g9200).plus g10350).plus g11500).plus g12650).plus g13800).plus g14950).plus g16099).time (by decide +kernel)


theorem boot : run M (blank 0) 16099=some (view (pair 20 2 [] [])) := by
  rw [←start]
  exact iterate_sound path

theorem move (w : Wiring) : Go (table w) 1811 (pair 20 2 [] []) (pair 19 3 [] []) :=
  (badLeft w (p:=20) (by decide) (by decide) 2 [] []).time (by decide +kernel)

theorem success (w : Wiring) : Go (table w) 4767 (pair 19 3 [] []) (tag 19 3 [] []) :=
  (planted w (p:=19) (q:=3) (by decide) (by decide) [] []).time (by decide +kernel)

theorem accepted : run M (blank 0) 22677=some (view (tag 19 3 [] [])) := by
  rw [←start]
  exact iterate_sound (((path.plus (move launchWord)).plus (success launchWord)).time (m:=22677) (by decide +kernel))

theorem early : run (table stopWord) (blank 0) 13=none := rfl
end TM17.Braid.Blank
#print axioms TM17.Braid.Blank.boot
#print axioms TM17.Braid.Blank.accepted
#print axioms TM17.Braid.Blank.early
