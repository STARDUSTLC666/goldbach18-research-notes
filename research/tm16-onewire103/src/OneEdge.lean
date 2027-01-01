import OneCodec
/-! Tag three action labels. Consecutive zero tags suffice, one tag
cannot be a bounded sound positive criterion. No change to the transition
function, and the observer receives one bit per executed transition. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace QuickStream.Wire
open ZeroStart

def edgeTag (q : Q) (b : Bool) : Bool :=
  !((q==0 && b) || (q==12 && !b) || (q==15 && b))
def edge (t : Nat) := edgeTag (trace t).1 ((trace t).2 0)

theorem pairCheck : ∀ (q : Q) (b c : Bool),
    let r := (table q b).2.2
    (edgeTag q b=false ∧ edgeTag r c=false) ↔ trig (q,b) (r,c)=true :=
  by decide +kernel

theorem edgeHeader (t : Nat) :
    sample edge t 2=[false,false] ↔ alarm (trace (t+1)) := by
  rw [←trigIff]
  change [edge t,edge (t+1)]=[false,false] ↔ _
  simp only [List.cons.injEq,and_true]
  unfold edge point
  rw [next]
  exact pairCheck _ _ _

theorem edgeScan {t : Nat} (k : Nat) (l r : Bits)
    (e : trace t=frame ⟨2,l,pad true (k+1) (false::r)⟩) :
    block edge t (k+2) := by
  have sn : ∀ i, i ≤ k+1 →
      trace (t+i)=frame ⟨2,pad true i l,pad true (k+1-i) (false::r)⟩ := by
    intro i
    induction i with
    | zero => intro;rw [Nat.sub_zero];exact e
    | succ i ih =>
      intro h
      have a := ih (by omega)
      rw [show k+1-i=k+1-(i+1)+1 by omega,pad_s true (k+1-(i+1))] at a
      rw [pad_s true i]
      exact moveBy a 1 rfl
  constructor
  · intro j h
    unfold edge
    rw [sn j (by omega)]
    rfl
  have last := sn (k+1) le_rfl
  rw [Nat.sub_self,pad_s] at last
  unfold edge
  rw [show t+(k+2)=t+(k+1)+1 by omega,next,last]
  rfl

theorem edgeValue (t n : Nat) (big : 4 ≤ n) (e : trace t=output n) :
    block edge (t+35) n := by
  have h := path35 (eventChunk big e)
  have s : trace (t+35)=frame
      ⟨2,[false,false,false,true,false,false],pad true (n-2+1) [false,false,false]⟩ := by
    rw [show n-2=n-3+1 by omega,pad_s true (n-3+1)]
    exact h
  have a := edgeScan (n-2) _ [false,false] s
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at a

def tagReader : Decoder :=
  ⟨edge,[false,false],1,0,by decide,by decide,edgeHeader,edgeValue⟩

theorem noAction (f : Q → Bool → Prop)
    (h : ∀ t, f (trace t).1 ((trace t).2 0) → ∃ n, BadEven n ∧ n ≤ 2*t+4) :
    ∀ q b, ¬f q b := by
  intro q b y
  obtain ⟨i,l,a,c⟩ := Deletion.coverage q b
  obtain ⟨n,bad,le⟩ := h i (by rwa [a,c])
  have := Deletion.lower bad
  omega

end QuickStream.Wire
#print axioms QuickStream.Wire.edgeHeader
#print axioms QuickStream.Wire.edgeValue
#print axioms QuickStream.Wire.noAction
