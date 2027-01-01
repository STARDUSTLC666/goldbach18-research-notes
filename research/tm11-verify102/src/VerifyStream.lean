import VerifyMotion
import Mathlib.Data.Nat.Find
/-! Infinite input. The first composite is identified with exact halting
time and position. The head is mark n cells to the left of its delimiter,
where mark n + 1 is the largest proper divisor. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace TM17.Verify
open Split (mark Marker)
variable {f : ℕ → ℕ} {k t : ℕ}

def Legal (f : ℕ → ℕ) := ∀ i, 2≤f i
def First (f : ℕ → ℕ) (k : ℕ) := Ready f k ∧ ¬(f k).Prime
def Stops (f : ℕ → ℕ) := ∃ t, run table (stream f) t=none

theorem firstOf (fail : ∃ i, ¬(f i).Prime) : ∃ k, First f k := by
  exact ⟨Nat.find fail,fun j lt => by_contra (fun h => Nat.find_min fail lt h),
    Nat.find_spec fail⟩

theorem clockLower (f : ℕ → ℕ) (k : ℕ) : base f k+2*k≤clock f k := by
  have h := ticksLength (batches f k)
  rw [blockLength] at h
  unfold base clock
  omega

theorem atGate (v : 2≤f k) (i : ℕ) (hi : i≤mark (f k)) :
    (shifted f 3 (offset f k)).2 i=true ↔ i=mark (f k) := by
  have lo := (test v [] []).1.proper
  let j := f k-mark (f k)+1+i
  have e : (i:ℤ)+offset f k=((base f k+j:ℕ):ℤ) := by unfold j offset;omega
  change (stream f).2 ((i:ℤ)+offset f k)=true ↔ _
  rw [e]
  change bit f (base f k+j)=true ↔ _
  rw [marks f k j (by unfold j;omega)]
  unfold j
  omega

theorem outputAt (v : 2≤f k) (h : First f k) :
    let n := f k
    let t := elapsed f k
    let z := shifted f 3 (offset f k)
    Marker n (mark n) ∧ 0<mark n ∧
    (∀ i : ℕ, i≤mark n → (z.2 i=true ↔ i=mark n)) ∧
    run table (stream f) t=some z ∧ step table z=none ∧
    ∀ u, run table (stream f) u=none ↔ t<u := by
  have m := (test v [] []).1
  have nz : mark (f k)≠0 := fun e => h.2 (m.zero.mp e)
  have path := inspected h.1 v
  have bit0 : (shifted f 3 (offset f k)).2 0=false := by
    apply Bool.eq_false_iff.mpr
    exact fun e => nz ((atGate v 0 (by omega)).mp e).symm
  have dead : step table (shifted f 3 (offset f k))=none := by
    unfold step
    rw [bit0]
    rfl
  exact ⟨m,by omega,atGate v,path,dead,fun _ => afterStop path dead⟩

theorem fullStream (v : Legal f) :
    Stops f ↔ ∃ k, ¬(f k).Prime := by
  constructor
  · rintro ⟨t,b⟩
    have validBatch : valid (batches f t) := by
      intro n hn
      obtain ⟨j,_,rfl⟩ := (blockMember f t n).mp hn
      exact v j
    obtain ⟨n,mem,no⟩ := (finiteQueue validBatch).mp
      ⟨t,(transfer (baseLarge f t)).mp b⟩
    obtain ⟨j,_,rfl⟩ := (blockMember f t n).mp mem
    exact ⟨j,no⟩
  intro bad
  obtain ⟨i,h⟩ := firstOf bad
  obtain ⟨_,_,_,_,_,when⟩ := outputAt (v i) h
  exact ⟨elapsed f i+1,(when _).mpr (by omega)⟩

theorem timed (v : Legal f) (dead : run table (stream f) t=none) :
    ∃ k, First f k ∧ elapsed f k<t ∧ base f k+2*k+f k+4≤t := by
  obtain ⟨i,h⟩ := firstOf ((fullStream v).mp ⟨t,dead⟩)
  obtain ⟨_,_,_,_,_,when⟩ := outputAt (v i) h
  have lt := (when t).mp dead
  have lo := clockLower f i
  refine ⟨i,h,lt,?_⟩
  unfold elapsed cost at lt
  omega

theorem allPrime (v : Legal f) : ¬Stops f ↔ ∀ k, (f k).Prime := by
  rw [fullStream v]
  simp

end TM17.Verify
#print axioms TM17.Verify.outputAt
#print axioms TM17.Verify.fullStream
#print axioms TM17.Verify.timed
#print axioms TM17.Verify.allPrime
