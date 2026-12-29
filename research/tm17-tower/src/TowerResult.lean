import TowerStack
/-! A concrete halting 17-state program on the two-way blank tape.
The public goal remains conditional. No finite numerical verification
of Goldbach implies an unbounded result here. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Tower
open Rows Budget

theorem missing : ∀ s : Fin 17, ∀ b : Bool,
    act program s b=none ↔ s=14 ∧ b=true := by decide +kernel

theorem outputCells (d y : ℕ) (i : ℤ) :
    (view (inspect 0 d y)).2 i=true ↔ i=0 ∨ ((d:ℤ)<i ∧ i≤(d:ℤ)+y) := by
  cases i with
  | negSucc n =>
    change ([] : Bits)[n]?.getD false=true ↔ _
    simp
    omega
  | ofNat i =>
    cases i with
    | zero => exact iff_of_true rfl (Or.inl rfl)
    | succ i =>
      change (zero d (one y []))[i]?.getD false=true ↔ _
      simp only [zero,one,read_rep]
      simp
      omega

def fullTime (s k : ℕ) := s+2+elapsed k 1 0

theorem finish {s k : ℕ} (p : Go program s (vacant 0) (gateway k)) :
    Go program (fullTime s k) (vacant 0) (inspect 0 (finalGap k 1 0) (height (k+1))) :=
  (p.plus (enter k)).plus (stack k 1 0)

theorem fullBound (s k : ℕ) :
    height (k+1)*height (k+1)+3*height (k+1)+2*(s+2)≤2*fullTime s k := by
  have h : height (k+1)*height (k+1)+3*height (k+1) ≤ 2*elapsed k 1 0 := stackBound k 1 0
  unfold fullTime
  omega

theorem exactHalt {s k : ℕ} (p : Go program s (vacant 0) (gateway k)) :
    HaltAt program (blank 0) (fullTime s k) := by
  have g := iterate_sound (finish p)
  rw [view_vacant] at g
  exact ⟨_,g,done _ _⟩

def duration := fullTime 47176869 4094
def magnitude := height (4094+1)
def threshold := 2*duration+4

/-- The step count is an exact expression, without any expansion
of the exponent tower. -/
theorem halts : HaltAt program (blank 0) duration := exactHalt boot

theorem onlyTime (t : ℕ) : HaltAt program (blank 0) t ↔ t=duration := by
  exact ⟨fun h => uniqueStop h halts,fun e => e.symm ▸ halts⟩

theorem anyOutput {s k : ℕ} (p : Go program s (vacant 0) (gateway k)) : ∃ d : ℕ, ∃ c : Config 17,
    run program (blank 0) (fullTime s k)=some c ∧ c.1=14 ∧ step program c=none ∧
    ∀ i : ℤ, c.2 i=true ↔ i=0 ∨ ((d:ℤ)<i ∧ i≤(d:ℤ)+height (k+1)) := by
  have g := iterate_sound (finish p)
  rw [view_vacant] at g
  exact ⟨finalGap k 1 0,_,g,rfl,done _ _,outputCells _ _⟩

theorem exactOutput : ∃ d : ℕ, ∃ c : Config 17,
    run program (blank 0) duration=some c ∧ c.1=14 ∧ step program c=none ∧
    ∀ i : ℤ, c.2 i=true ↔ i=0 ∨ ((d:ℤ)<i ∧ i≤(d:ℤ)+magnitude) := anyOutput boot

theorem longHalt :
    height (4094+1)*height (4094+1)+3*height (4094+1)+2*(47176869+2)
      ≤ 2*fullTime 47176869 4094 :=
  fullBound 47176869 4094

theorem anyBusy {s k : ℕ} (p : Go program s (vacant 0) (gateway k)) :
    height (k+1)*height (k+1)+3*height (k+1)+2*(s+2) ≤ 2*busy 17 :=
  (fullBound s k).trans (Nat.mul_le_mul_left _ (capped (exactHalt p)))

theorem busyWitness :
    height (4094+1)*height (4094+1)+3*height (4094+1)+2*(47176869+2) ≤ 2*busy 17 :=
  anyBusy boot

theorem anyThreshold (s k : ℕ) :
    height (k+1)*height (k+1)+3*height (k+1)+2*(s+2)+4 ≤ 2*fullTime s k+4 :=
  Nat.add_le_add_right (fullBound s k) _

theorem finiteThreshold :
    height (4094+1)*height (4094+1)+3*height (4094+1)+2*(47176869+2)+4
      ≤ 2*fullTime 47176869 4094+4 := anyThreshold 47176869 4094

theorem coversFor {m t : ℕ} (stop : HaltAt program (blank 0) t) (h : m≤2*t+4) :
    Delay m := ⟨program,t,stop,h⟩

theorem covers {m : ℕ} (h : m≤2*duration+4) : Delay m := coversFor halts h

theorem fixedFor {t : ℕ} (stop : HaltAt program (blank 0) t) :
    BlankSpec program 0 ↔ ∃ n, Bad n ∧ n≤2*t+4 := by
  constructor
  · exact fun spec => spec.2 t stop
  rintro ⟨n,b,le⟩
  refine ⟨iff_of_true ⟨t,stop⟩ ⟨n,b⟩,?_⟩
  intro u h
  rw [uniqueStop h stop]
  exact ⟨n,b,le⟩

/-- This particular, always-halting program can itself meet the public
specification precisely when a bad even number occurs within its budget. -/
theorem fixedSpec : BlankSpec program 0 ↔ ∃ n, Bad n ∧ n≤2*duration+4 :=
  fixedFor halts

theorem remainingFor {t : ℕ} (stop : HaltAt program (blank 0) t) :
    PublicGoal ↔ ∀ m, Least m → 2*t+4<m → Delay m := by
  rw [leastCriterion]
  constructor
  · exact fun h m b _ => h m b
  intro h m b
  rcases le_or_gt m (2*t+4) with le|gt
  · exact coversFor stop le
  exact h m b gt

/-- The cases still needing a separate halting witness are exactly the
hypothetical least counterexamples beyond the coverage of this program. -/
theorem remaining : PublicGoal ↔ ∀ m, Least m → 2*duration+4<m → Delay m :=
  remainingFor halts

theorem sufficientFor {t : ℕ} (stop : HaltAt program (blank 0) t)
    (h : (∃ n, Bad n) → ∃ n, Bad n ∧ n≤2*t+4) : PublicGoal := by
  apply leastCriterion.mpr
  intro m least
  obtain ⟨n,b,le⟩ := h ⟨m,least.1⟩
  exact coversFor stop ((least.2 n b).trans le)

theorem sufficient (h : (∃ n, Bad n) → ∃ n, Bad n ∧ n≤2*duration+4) : PublicGoal :=
  sufficientFor halts h

end TM17.Tower
#print axioms TM17.Tower.missing
#print axioms TM17.Tower.halts
#print axioms TM17.Tower.exactOutput
#print axioms TM17.Tower.longHalt
#print axioms TM17.Tower.busyWitness
#print axioms TM17.Tower.finiteThreshold
#print axioms TM17.Tower.fixedSpec
#print axioms TM17.Tower.remaining
#print axioms TM17.Tower.sufficient
