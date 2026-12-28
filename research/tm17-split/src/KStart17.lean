import SplitFirst
import Driver17
/-! Concrete first boot and a criterion for any completion of the free instruction. -/
set_option autoImplicit false
set_option maxRecDepth 70000
set_option maxHeartbeats 10000000
namespace TM17.Split

theorem scanRules (o : Hole) : Rows.Scan (table o) pair' signal where
  boundary q _ := Rows.stopped (boundary o q)
  reject _ _ hp hq bad := failure o hp hq bad
  accept _ _ hp hq := success o hp hq

theorem upToTen : ∀ n : ℕ, 4≤n → n<10 → n%2=0 → Rows.Has n := by
  intro n lo hi ev
  have : n=4 ∨ n=6 ∨ n=8 := by omega
  rcases this with rfl|rfl|rfl
  · exact ⟨2,2,by decide,by decide,rfl⟩
  · exact ⟨3,3,by decide,by decide,rfl⟩
  · exact ⟨5,3,by decide,by decide,rfl⟩

theorem sufficient {o : Hole} {start : Fin 17} {a : Config 17}
    (boot : reaches (table o) (blank start) a)
    (entry : Rows.Row pair' 10 a) (reset : Rows.Reset (table o) pair' signal 10) :
    Rows.Halt (table o) (blank start) ↔ Rows.Failure :=
  Rows.criterion (scanRules o) reset (by decide) (by decide) upToTen boot entry

def hook : Hole := some (true,false,11)
def cold : Tape 17 := R 10 (zero 10 []) (zero 40 [])
def init8 : Tape 17 := pairZ 8 2 (zero 7 []) (zero 25 [])
def out7 : Tape 17 := signalZ 7 3 (zero 7 []) (zero 25 [])

theorem coldView : view cold = blank 10 := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => exact allZero_zero 10 allZero_nil j
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => exact allZero_zero 39 allZero_nil j

theorem init8View : view init8 = pair' 8 2 :=
  viewPair 8 2 (by decide) (allZero_zero 7 allZero_nil) (allZero_zero 25 allZero_nil)
theorem out7View : view out7 = signal 7 3 :=
  viewSignal 7 3 (allZero_zero 7 allZero_nil) (allZero_zero 25 allZero_nil)

theorem coldPath : Go (table hook) 1143 cold init8 := by
  unfold Go
  decide +kernel
theorem coldBoot : run (table hook) (blank 10) 1143 = some (pair' 8 2) := by
  rw [← coldView, ← init8View]
  exact iterate_sound coldPath
theorem coldSecond : run (table hook) (blank 10) 1320 = some (pair' 7 3) := by
  rw [show 1320=1143+177 by decide,run_add,coldBoot]
  exact leftComposite hook (p:=8) (by decide) (by decide) 2
theorem coldSignal : run (table hook) (blank 10) 1662 = some (signal 7 3) := by
  rw [show 1662=1320+342 by decide,run_add,coldSecond]
  exact doublePrime hook (p:=7) (q:=3) (by decide) (by decide)

end TM17.Split
#print axioms TM17.Split.scanRules
#print axioms TM17.Split.sufficient
#print axioms TM17.Split.coldBoot
#print axioms TM17.Split.coldSecond
#print axioms TM17.Split.coldSignal
