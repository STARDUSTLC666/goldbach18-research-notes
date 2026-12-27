import MovePhase
/-! Both observed alphabets consist of pairs (bit,direction).
Exactly fifteen of the sixteen adjacent words occur before step 108;
the remaining word certifies the corresponding cycle phase. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 26000000
namespace New18.Motion

def bitDir (w : Bool) (t : ℕ) : Bool × Bool :=
  let x := run step blank t
  let u := action x.s x.h
  (if w then u.1 else x.h,u.2.1)

def aMark (w : Bool) := (w,w)
def bMark (w : Bool) := (!w,!w)
def exactWord (w : Bool) (a b : Bool × Bool) := a=aMark w ∧ b=bMark w

instance (w : Bool) (a b : Bool × Bool) : Decidable (exactWord w a b) := by
  unfold exactWord
  infer_instance

def idx2 (a : Bool × Bool) := 2*a.1.toNat+a.2.toNat

def sample (w : Bool) (a b : Bool × Bool) : ℕ :=
  let xs := if w then [5,6,17,86,28,12,13,1,4,23,3,20,0,0,2,8]
            else [14,106,3,0,2,0,21,9,4,6,17,86,28,11,100,10]
  xs[4*idx2 a+idx2 b]?.getD 0

theorem exactWord_ok (w : Bool) (t : ℕ) :
    exactWord w (bitDir w t) (bitDir w (t+1)) ↔
      (if w then writing t else reading t) := by
  unfold exactWord aMark bMark writing reading
  rw [full_run]
  cases w <;>
    simp only [bitDir,run,Prod.mk.injEq,Bool.not_true,Bool.not_false,ite_true,
      Bool.false_eq_true,ite_false,rise,drop,← readout_step] <;>
    exact and_assoc

theorem samples : ∀ w : Bool, ∀ a b : Bool × Bool,
    ¬exactWord w a b →
    let t := sample w a b
    t≤106 ∧ bitDir w t=a ∧ bitDir w (t+1)=b := by
  have h : ∀ w i j k l : Bool, ¬exactWord w (i,j) (k,l) →
      let t := sample w (i,j) (k,l)
      t≤106 ∧ bitDir w t=(i,j) ∧ bitDir w (t+1)=(k,l) := by decide +kernel
  exact fun w a b => h w a.1 a.2 b.1 b.2

theorem off_cycle_iff (w : Bool) (a b : Bool × Bool) :
    (∃ t, ¬alarm t ∧ bitDir w t=a ∧ bitDir w (t+1)=b) ↔ ¬exactWord w a b := by
  constructor
  · rintro ⟨t,f,rfl,rfl⟩ g
    apply f
    rw [pair_iff]
    have h := (exactWord_ok w t).mp g
    cases w
    · exact .inl h
    exact .inr h
  intro no
  obtain ⟨l,x,y⟩ := samples w a b no
  exact ⟨_,initial (l.trans (by decide)),x,y⟩

theorem binary_loss (w : Bool) (f : Bool × Bool → Bool) :
    ∃ t, ¬alarm t ∧ f (bitDir w t)=f (aMark w) ∧ f (bitDir w (t+1))=f (bMark w) := by
  let z := (true,false)
  have h : ∃ a b, ¬exactWord w a b ∧ f a=f (aMark w) ∧ f b=f (bMark w) := by
    by_cases s : f (aMark w) = f (bMark w)
    · exact ⟨aMark w,aMark w,by cases w <;> decide,rfl,s⟩
    by_cases t : f z=f (aMark w)
    · exact ⟨z,bMark w,by unfold z;cases w <;> decide,t,rfl⟩
    have e : f z=f (bMark w) := by
      cases h : f (aMark w) <;> cases k : f (bMark w) <;>
        cases j : f z <;> simp [h,k,j] at s t ⊢
    exact ⟨aMark w,z,by unfold z;cases w <;> decide,rfl,e⟩
  obtain ⟨a,b,q,r,s⟩ := h
  obtain ⟨t,u,v,g⟩ := (off_cycle_iff w a b).mpr q
  exact ⟨t,u,congrArg f v |>.trans r,congrArg f g |>.trans s⟩
end New18.Motion
#print axioms New18.Motion.samples
#print axioms New18.Motion.exactWord_ok
#print axioms New18.Motion.off_cycle_iff
#print axioms New18.Motion.binary_loss
