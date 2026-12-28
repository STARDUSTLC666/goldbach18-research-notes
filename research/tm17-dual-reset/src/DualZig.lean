import DualLoop
import DualStop3
/-! Two remaining transitions repeatedly lengthen an alternating word.
The sweeps are proved by induction in each direction. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Dual.Reset

def zig (dir : Bool) : Hole := (some (true,dir,15),some (false,true,9))
def stack : ℕ → Bits
  | 0 => false::false::one 6 (false::one 8 (zero 3 []))
  | n+1 => false::true::stack n
def queue : ℕ → Bits
  | 0 => []
  | n+1 => true::false::queue n

def backAt (i j : ℕ) : Tape 17 := L 15 (stack i) (queue (j+1))
def forthAt (i j : ℕ) : Tape 17 := R 9 (stack i) (queue j)
def node (i : ℕ) := view (forthAt i 0)

theorem swing (d : Bool) (i j : ℕ) :
    ∃ t, Path (zig d) t (view (forthAt i j)) (node (i+j)) := by
  induction j generalizing i with
  | zero => exact ⟨0,Path.empty _ _⟩
  | succ j ih =>
    obtain ⟨t,g⟩ := ih (i+1)
    rw [show i+(j+1)=i+1+j by omega]
    exact ⟨2+t,(cert (zig d) 2 (forthAt i (j+1)) (forthAt (i+1) j) rfl).join g⟩

theorem returnLeft (d : Bool) (i j : ℕ) :
    ∃ t, Path (zig d) t (view (backAt i j)) (node (i+j+1)) := by
  induction i generalizing j with
  | zero =>
    obtain ⟨t,g⟩ := swing d 0 (j+1)
    rw [show 0+j+1=0+(j+1) by omega]
    exact ⟨3+t,(cert (zig d) 3 (backAt 0 j) (forthAt 0 (j+1)) rfl).join g⟩
  | succ i ih =>
    obtain ⟨t,g⟩ := ih (j+1)
    rw [show i+1+j+1=i+(j+1)+1 by omega]
    exact ⟨2+t,(cert (zig d) 2 (backAt (i+1) j) (backAt i (j+1)) rfl).join g⟩

theorem first (d : Bool) (i : ℕ) :
    ∃ t, 0<t ∧ Path (zig d) t (node i) (view (backAt i 0)) := by
  cases d
  · have e : view (window 9 (stack i) false 1) = node i := trim 9 (stack i) false 1
    rw [←e]
    refine ⟨1,by decide,cert (zig false) 1 _ _ ?_⟩
    cases i <;> rfl
  · refine ⟨3,by decide,cert (zig true) 3 (forthAt i 0) _ ?_⟩
    cases i <;> rfl

theorem every (d : Bool) : Outcome (zig d) none := by
  unfold Outcome
  have e : node 0 = signal 7 5 := viewSignal 7 5 allZero_nil allZero_nil
  rw [←e]
  apply forever (P := fun c => ∃ i, c=node i) _ ⟨0,rfl⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨t,pos,g⟩ := first d i
  obtain ⟨u,h⟩ := returnLeft d i 0
  exact ⟨_,t+u,by omega,g.join h,i+1,rfl⟩

theorem case1LP0RJ : Outcome (zig false) none := every false
theorem case1RP0RJ : Outcome (zig true) none := every true

theorem case1LQ0LP : Outcome (some (true,false,16),some (false,false,15)) none := by
  unfold Outcome
  exact pump 16 false (fun w => (one 1 (zero 2 w))) (one 8 (zero 1 (one 6 (zero 6 [])))) 40 6 0
    (fun w => w) precase1LQ0LP (by decide) (fun _ => rfl)

end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.every
