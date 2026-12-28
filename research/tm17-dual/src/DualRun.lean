import DualLine
import Start17
/-! This family solves each individual row. The example wiring starts
from a blank tape but has an incorrect reset. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace TM17.Dual

theorem row98 (o : Hole) :
    FirstSlot o (pair' 89 9) (lineTime 89 9) (signal 79 19) := by
  apply (firstSlotIff o (by decide : 1≤89) (by decide : 2≤9) _ _).mpr
  refine ⟨rfl,79,19,⟨⟨by decide,by decide,rfl,by decide⟩,?_⟩,rfl⟩
  rintro a b ⟨ha,hb,h,lo⟩
  by_contra! lt
  have all : ∀ z : Fin 19, 9≤z.val → ¬((98-z.val).Prime ∧ z.val.Prime) := by
    decide +kernel
  exact all ⟨b,lt⟩ lo ⟨by change (98-b).Prime; rwa [show 98-b=a by omega],hb⟩

def quick : Hole := (some (true,false,10),some (true,true,0))
def start0 := Label.number (table quick) 10
def initial : Tape 17 := R 10 (zero 3 []) (zero 11 [])

theorem entryBlank : view initial = blank 10 := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => exact allZero_zero 3 allZero_nil j
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => exact allZero_zero 10 allZero_nil j

theorem boot : run start0 (blank 0) 41=some (pair' 4 2) := by
  have start : Go (table quick) 41 initial (pairZ 4 2 [] []) := by rfl
  have a := iterate_sound start
  rw [entryBlank, viewPair 4 2 (by decide) allZero_nil allZero_nil] at a
  unfold start0
  rw [Label.trace,a]
  rfl

theorem halt : Rows.HaltAt start0 (blank 0) 237 := by
  let stop : Tape 17 :=
    ⟨4,[true,false,false,false],true,
      [false,true,true,true,true,true,true,false,true,true]⟩
  have stopStep : Go (table quick) 237 initial stop := by rfl
  have a := iterate_sound stopStep
  rw [entryBlank] at a
  exact (Label.halted _ 10 237).mpr ⟨view stop,a,rfl⟩

/-- Base 32 digits give possible smaller primes for the finite interval. -/
def part (i : ℕ) : ℕ :=
  5997273710881910361635995946631808240629601191652362598154903344800181341875957357373904422867894998768280368271555354800341818140485294799622524460162983198271694108320998019019708736504583893642034634942484672525797810642907527605633339299569446063818176349431855293613554540422835387216887440871876265408289340913041544248017574390103779766538327286713442 / (32^i) % 32

theorem small (n : ℕ) (lo : 4≤n) (hi : n≤478) (ev : n%2=0) : Rows.Has n := by
  have comp : ∀ i : Fin 238, (part i.val).Prime ∧ (2*i.val+4-part i.val).Prime ∧
      part i.val≤2*i.val+4 := by decide +kernel
  let i := (n-4)/2
  have h := comp ⟨i,by unfold i;omega⟩
  change (part i).Prime ∧ (2*i+4-part i).Prime ∧ part i≤2*i+4 at h
  rw [show 2*i+4=n by unfold i;omega] at h
  obtain ⟨a,b,c⟩ := h
  exact ⟨part i,n-part i,a,b,by omega⟩

theorem refuted : ¬ Rows.BlankSpec start0 0 := by
  intro h
  obtain ⟨n,bd,hi⟩ := h.2 _ halt
  obtain ⟨lo,ev,absent⟩ := (Rows.badIff n).mp bd
  exact absent (small n lo hi ev)
end TM17.Dual
#print axioms TM17.Dual.row98
#print axioms TM17.Dual.boot
#print axioms TM17.Dual.halt
#print axioms TM17.Dual.refuted
