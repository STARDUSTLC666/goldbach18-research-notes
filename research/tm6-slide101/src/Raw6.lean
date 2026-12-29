import Decision8
/-! Integer coordinates and the exact six-state output. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
namespace Slide6.Raw
open SixTape

abbrev C (σ : Type) := σ × (ℤ → Bool)
variable {σ : Type}
def step (m : Rules σ) (x : C σ) : Option (C σ) :=
  (m x.1 (x.2 0)).map fun (w,d,q) =>
    let a : ℤ := if d then 1 else -1
    (q,fun i => let j := i+a; if j=0 then w else x.2 j)
def view (x : Zipper σ) : C σ := (x.state,cells x.back x.fore)

theorem stepView (m : Rules σ) (x : Zipper σ) :
    step m (view x)=(tick m x).map view := by
  obtain ⟨s,l,r⟩ := x
  have e : cells l r 0=front r := List.headD_eq_getD.symm
  simp only [step,view,tick,e]
  cases m s (front r) with
  | none => rfl
  | some a =>
    obtain ⟨w,d,q⟩ := a
    cases d
    · exact congrArg some (Prod.ext rfl (funext fun i => (move_l l r w i).symm))
    · exact congrArg some (Prod.ext rfl (funext fun i => (move_r l r w i).symm))

theorem runView (m : Rules σ) (x : Zipper σ) (n : ℕ) :
    iter (step m) (view x) n = (iter (tick m) x n).map view := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (iter _ _ n).bind _ = ((iter _ _ n).bind _).map _
    rw [ih]
    cases iter (tick m) x n with
    | none => rfl
    | some w => exact stepView m w

theorem stopsView (m : Rules σ) (x : Zipper σ) (n : ℕ) :
    Stops (step m) (view x) n ↔ Stops (tick m) x n := by
  unfold Stops
  rw [runView]
  cases iter (tick m) x n with
  | none => simp
  | some z => simp [stepView]

theorem readPad (n i : ℕ) (v : Bool) (r : Bits) :
    (pad v n r).getD i false=true ↔
      (i<n ∧ v=true) ∨ (n≤i ∧ r.getD (i-n) false=true) := by
  induction n generalizing i with
  | zero => simp [pad]
  | succ n ih =>
    rw [pad_s]
    cases i with
    | zero => simp
    | succ j =>
      change (pad v n r).getD j false=true ↔ _
      simpa using ih j

theorem readCons (i : ℕ) (v : Bool) (r : Bits) :
    (v::r).getD i false=true ↔ (i=0 ∧ v=true) ∨ (0<i ∧ r.getD (i-1) false=true) := by
  cases i <;> simp

theorem readNil (i : ℕ) : ([] : Bits).getD i false=false := by cases i <;> rfl

def input (d t : ℕ) (i : ℤ) :=
  decide ((1-(t:ℤ)≤i ∧ i≤(d:ℤ)) ∨ i=(d:ℤ)+2)
def output (d t : ℕ) (i : ℤ) :=
  let k : ℤ := (t:ℤ)+↑(t/d)
  decide (k<i ∧ i≤k+d+2 ∧ i≠k+d-↑(t%d)+1)

theorem rawStart (d t : ℕ) (h : 0<d) : view (before 0 d t [false] [])=(I,input d t) := by
  refine Prod.ext rfl (funext fun i => ?_)
  apply Bool.eq_iff_iff.mpr
  cases i with
  | negSucc j =>
    change (pad true t [false]).tail.getD j false=true ↔ input d t (.negSucc j)=true
    rw [after_tail]
    simp only [readPad,readCons,readNil,input,decide_eq_true_eq]; simp [Int.negSucc_eq]; omega
  | ofNat j =>
    cases j with
    | zero =>
      change front (pad true t [false])=true ↔ input d t 0=true
      rw [front,List.headD_eq_getD]
      simp only [readPad,readCons,readNil,input,decide_eq_true_eq]; simp; omega
    | succ j =>
      change (true::pad true (d-1) (false::pad true 1 (pad false (t/d) []))).getD j false=true ↔
        input d t (.ofNat (j+1))=true
      simp only [readPad,readCons,readNil,input,decide_eq_true_eq]; simp [Int.ofNat_eq_natCast]; omega

theorem rawEnd (d t : ℕ) (h : 0<d) : view (after 0 d t [false] [])=(I,output d t) := by
  have lt := Nat.mod_lt t h
  have qpos : (0:ℤ) ≤ (t:ℤ) / (d:ℤ) := Int.ediv_nonneg (by omega) (by omega)
  refine Prod.ext rfl (funext fun i => ?_)
  apply Bool.eq_iff_iff.mpr
  cases i with
  | negSucc j =>
    change ([] : Bits).getD j false=true ↔ output d t (.negSucc j)=true
    simp only [readNil,output,decide_eq_true_eq]; simp [Int.negSucc_eq]; omega
  | ofNat j =>
    change (false::pad false (0+t+t/d)
      (true::pad true (d-1-t%d) (false::pad true (t%d+1) []))).getD j false=true ↔
      output d t (.ofNat j)=true
    simp only [readPad,readCons,readNil,output,decide_eq_true_eq]; simp [Int.ofNat_eq_natCast]; omega

theorem quotientRemainder (d t : ℕ) (h : 0<d) :
    iter (step prog) (I,input d t) (time 0 d t) = some (I,output d t) ∧
    Stops (step prog) (I,input d t) (time 0 d t) := by
  rw [←rawStart d t h,runView,stopsView]
  have z := divide 0 d t h [false] []
  unfold Run go at z
  rw [z,Option.map_some,rawEnd d t h]
  exact ⟨rfl,halt _ _ _ h _ _⟩

theorem exactTest (c : Bool) (d t k : ℕ) (h : 0<d) :
    Stops (step (Sense.table c)) (0,input d t) k ↔
      Sense.Accepts c d t ∧ k=Sense.clock d t := by
  have start : view (Sense.start d t)=(0,input d t) :=
    Prod.ext rfl (show (view (before 0 d t [false] [])).2=input d t from congrArg Prod.snd (rawStart d t h))
  rw [←start,stopsView]
  exact Sense.exactDecision c d t k h
end Slide6.Raw
#print axioms Slide6.Raw.quotientRemainder
#print axioms Slide6.Raw.exactTest
