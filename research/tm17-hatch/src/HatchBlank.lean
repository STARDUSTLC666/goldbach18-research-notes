import HatchLive
/-! Blank initializations A and D. A moves into a rightward N scan.
D visits every finite binary word on odd positions starting with +3. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Hatch

theorem drift (t : ℕ) :
    run machine (blank 0) (2+t) = some (view (R 13 (one t [false,true]) [])) := by
  have g : Go machine (2+t) (vacant 0) (R 13 (one t [false,true]) []) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have a : Go machine 1 (R 13 (one t [false,true]) [])
          (R 13 (one (t+1) [false,true]) []) := rfl
      exact ih.plus a
  rw [←view_vacant]
  exact iterate_sound g

def digits : Bits → Bits → Bits
  | [],r => r
  | b::w,r => b::false::digits w r

def value : Bits → ℕ
  | [] => 0
  | b::w => 2*value w+b.toNat

def weight : Bits → ℕ
  | [] => 0
  | b::w => weight w+b.toNat

def writeTime : ℕ → Bits → ℕ
  | _,[] => 0
  | k,b::w => writeTime (k+1) w + if b then fillTime k+6*(k+1) else 0

theorem buildWord (k : ℕ) (w l r : Bits) :
    Go machine (writeTime k w) (ctr l (zero (2*(k+w.length)) r))
      (ctr l (zero (2*k) (digits w r))) := by
  induction w generalizing k with
  | nil => rfl
  | cons b w ih =>
    have a := ih (k+1)
    rw [List.length_cons,show k+(w.length+1)=k+1+w.length by omega]
    cases b
    · unfold zero at *
      rw [digits,rep_push,rep_push,show 2*k+1+1=2*(k+1) by omega]
      exact a
    have path := (fill k l (false::false::digits w r)).plus (carry k _ _)
    unfold zero at path
    rw [rep_push,rep_push,show 2*k+1+1=2*(k+1) by omega] at path
    exact a.plus path

theorem writeCost (k : ℕ) (w : Bits) :
    writeTime k w+6*weight w=12*(2^k*value w) := by
  induction w generalizing k with
  | nil => simp [writeTime,weight,value]
  | cons b w ih =>
    have g := ih (k+1)
    rw [Nat.pow_succ,Nat.mul_assoc] at g
    rw [writeTime,weight,value,Nat.mul_add (2^k)]
    cases b
    · simp only [Bool.toNat_false,Nat.mul_zero,ite_false,Bool.false_eq_true]
      omega
    simp only [Bool.toNat_true,Nat.mul_one,ite_true]
    have := fillExact k
    omega

theorem mask (w l : Bits) :
    run machine (view (dock l [])) (12*value w-6*weight w) =
      some (view (ctr l (digits w []))) := by
  have h := iterate_sound (buildWord 0 w l [])
  rw [dockZero _ (allZero_zero _ allZero_nil)] at h
  have eq := writeCost 0 w
  rw [Nat.pow_zero,Nat.one_mul] at eq
  rw [show 12*value w-6*weight w=writeTime 0 w by omega]
  exact h

theorem blankMask (w : Bits) :
    run machine (blank 3) (12*value w-6*weight w) = some (view (ctr [] (digits w []))) := by
  rw [←view_vacant]
  exact mask w []

end TM17.Hatch
#print axioms TM17.Hatch.drift
#print axioms TM17.Hatch.mask
#print axioms TM17.Hatch.blankMask
