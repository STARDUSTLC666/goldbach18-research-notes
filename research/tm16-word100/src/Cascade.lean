import Unary
import Starts
import Prune
/-! Slots around Q. Times are on the uninterrupted, total 16-state run. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace TM16.Bridge
open ZeroStart S

def slot (t : ℕ) : S × Bool :=
  ((trace t).map fun x => (x.1,x.2 0)).getD (D,false)

theorem viewSlot {z : Zipper S} {t : ℕ} (h : trace t=some (view z)) :
    slot t=(z.state,front z.fore) := by
  rw [slot,h]
  change (z.state,z.fore.getD 0 false)=(z.state,front z.fore)
  rw [←List.headD_eq_getD]
  rfl

def atZip (t : ℕ) (z : Zipper S) := iter observe blank t=some (view z)
theorem atZip.raw {z : Zipper S} {t : ℕ} (h : atZip t z) :
    trace t=some (view z) := ((agrees _ _).mp h).1
theorem atZip.go {z w : Zipper S} {t k : ℕ} (h : atZip t z)
    (move : iter watch z k=some w) : atZip (t+k) w := by
  apply followed h
  rw [iterObserve,move]
  rfl

theorem rawGo {z w : Zipper S} {t k : ℕ} (h : trace t=some (view z))
    (move : iter (tick prog) z k=some w) : trace (t+k)=some (view w) := by
  apply followed h
  rw [iterView,move]
  rfl

theorem pRun (t m : ℕ) (l r : Bits) (h : atZip t ⟨P,l,pad true m r⟩) :
    atZip (t+m) ⟨P,pad true m l,r⟩ ∧
    ∀ i, i < m → slot (t+i)=(P,true) := by
  induction m generalizing t l with
  | zero => exact ⟨h,fun i _ => by omega⟩
  | succ m ih =>
    rw [pad_s] at h
    have hp : atZip (t+1) ⟨P,true::l,pad true m r⟩ := h.go rfl
    obtain ⟨next,read⟩ := ih (t+1) (true::l) hp
    rw [pad_append,show t+1+m=t+(m+1) by omega] at next
    refine ⟨next,?_⟩
    rintro (_|i) le
    · exact viewSlot h.raw
    · rw [show t+(i+1)=t+1+i by omega]
      exact read i (by omega)

theorem gRun (t m : ℕ) (r : Bits)
    (h : trace t=some (view (Lpos G (pad true m [false,false,false,false]) r))) :
    (∀ i, i < m → slot (t+i)=(G,true)) ∧
      slot (t+m)=(G,false) ∧ slot (t+m+1)=(H,false) := by
  induction m generalizing t r with
  | zero =>
    have a : trace (t+1)=some (view (Lpos H [false,false,false] (false::r))) := rawGo h rfl
    exact ⟨fun i _ => by omega,viewSlot h,viewSlot a⟩
  | succ m ih =>
    rw [pad_s] at h
    have hp : trace (t+1)=some (view (Lpos G (pad true m [false,false,false,false])
        (false::r))) := rawGo h rfl
    obtain ⟨read,fin,last⟩ := ih _ _ hp
    rw [show t+1+m=t+(m+1) by omega] at fin last
    refine ⟨?_,fin,last⟩
    rintro (_|i) le
    · exact viewSlot h
    · rw [show t+(i+1)=t+1+i by omega]
      exact read i (by omega)

structure Cascade (u k : ℕ) : Prop where
  enough : k+3 ≤ u
  before : slot (u-(k+3))=(J,true)
  p : ∀ i, 2 ≤ i → i ≤ k+2 → slot (u-i)=(P,true)
  turn : slot (u-1)=(P,false)
  q : slot u=(Q,true)
  m : slot (u+1)=(M,true)
  g : ∀ i, 2 ≤ i → i ≤ k → slot (u+i)=(G,true)
  endG : slot (u+(k+1))=(G,false)
  h : slot (u+(k+2))=(H,false)

theorem cascadeFrom (t k : ℕ) (r : Bits) (pos : 1 ≤ k)
    (a : atZip t (settle 0 (k-1) [] r)) :
    atZip (t+k+11) (strip k [] r) ∧ Cascade (t+k+11) k := by
  obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩
  let l := [false,false,false,false]
  let b := j+1
  have start : atZip (t+8) ⟨J,[false,false,false],true::true::block b r⟩ :=
    a.go (k:=8) rfl
  have run : atZip (t+8+1) ⟨P,l,pad true (b+1) (false::r)⟩ := by
    rw [pad_s true b]
    exact start.go rfl
  obtain ⟨endP,reads⟩ := pRun _ _ _ _ run
  have turn := viewSlot endP.raw
  rw [pad_s true b] at endP
  have dest : atZip (t+8+1+(b+1)+1) (strip b [] r) := endP.go rfl
  rw [show t+8+1+(b+1)+1=t+b+11 by omega] at dest
  let u := t+b+11
  have m : trace (u+1)=some (view (Lpos M (pad true b l) (false::true::r))) :=
    rawGo dest.raw rfl
  change trace (u+1)=some (view (Lpos M (pad true (j+1) l) _)) at m
  rw [pad_s] at m
  have g : trace (u+1+1)=some (view (Lpos G (pad true j l) (true::false::true::r))) :=
    rawGo m rfl
  obtain ⟨gr,eg,eh⟩ := gRun (u+1+1) j _ g
  change atZip u (strip b [] r) ∧ Cascade u b
  refine ⟨dest,by omega,?_,?_,?_,viewSlot dest.raw,viewSlot m,?_,?_,?_⟩
  · rw [show u-(b+3)=t+8 by omega]
    exact viewSlot start.raw
  · intro i lo hi
    rw [show u-i=t+8+1+(b+2-i) by omega]
    exact reads _ (by omega)
  · rw [show u-1=t+8+1+(b+1) by omega]
    exact turn
  · intro i lo hi
    rw [show u+i=u+1+1+(i-2) by omega]
    exact gr _ (by omega)
  · rwa [show u+(b+1)=u+1+1+j by omega]
  · rwa [show u+(b+2)=u+1+1+j+1 by omega]

end TM16.Bridge
#print axioms TM16.Bridge.cascadeFrom
