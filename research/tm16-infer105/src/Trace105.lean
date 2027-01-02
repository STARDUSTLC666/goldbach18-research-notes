import Run105
import Sample11
/-! One row on the actual tape. Each digit records a read, a write
and a direction, without recording any control state. -/
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 90000
namespace Infer105
open ZeroStart

def initial : Zip := ⟨0,[],pad false 7 [true,false,true]⟩
def whole : Sample := ⟨1434,actions + (8 <<< (4*1433)),0⟩
def selected (k : ℕ) : Bool := decide
    (k<72 ∨ 350≤k ∧ k<398 ∨ 880≤k ∧ k<896 ∨
     1207≤k ∧ k<1234 ∨ 1376≤k ∧ k<1434)
def testSubset (k : ℕ) : Bool :=
  digit sample (16+k) == (if selected k then digit whole (16+k) else 9)

theorem subsetChecked : ((List.range 1434).all testSubset)=true := by decide +kernel

def Follows (m : Table) (z : Zip) (i : ℕ) : ℕ → Bool
  | 0 => (front z.fore == readBit whole i) && (digit whole i == 8) &&
           (m z.state (front z.fore)).isNone
  | k+1 =>
    match m z.state (front z.fore) with
    | none => false
    | some (w,d,q) => (front z.fore == readBit whole i) && (digit whole i != 8) &&
        (w == writeBit whole i) && (d == direction whole i) &&
        Follows m (swing z.back z.fore (w,d,q)) (i+1) k

theorem extracts (m : Table) (z : Zip) (i k : ℕ) (ok : Follows m z i k=true) :
    ∃ u : Q, u i=z.state ∧ ∀ j, i ≤ j → j ≤ i + k →
      m (u j) (readBit whole j)=answer whole j (u (j+1)) := by
  induction k generalizing z i with
  | zero =>
    simp only [Follows,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at ok
    refine ⟨fun _ => z.state,rfl,?_⟩
    intro j a b
    have e : j=i := by omega
    subst j
    simp only [answer,ok.1.2,ite_true,←ok.1.1,ok.2]
  | succ k ih =>
    rw [Follows] at ok
    cases d : m z.state (front z.fore) with
    | none => simp [d] at ok
    | some a =>
      obtain ⟨w,r,s⟩ := a
      simp only [d,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
      obtain ⟨⟨⟨⟨b,h⟩,a⟩,c⟩,run⟩ := ok
      obtain ⟨u,g,f⟩ := ih _ _ run
      refine ⟨fun j => if j=i then z.state else u j,by simp,?_⟩
      intro j l t
      by_cases x : j=i
      · subst j
        have first : u (i+1)=s := by rw [g];cases r <;> rfl
        simp [answer,←b,d,h,first,←a,←c]
      · simp only [ite_eq_right x,ite_eq_right (by omega : j+1≠i)]
        exact f _ (by omega) (by omega)

theorem sparsen {m : Table} {u : Q} (h : Consistent whole m u) :
    Consistent sample m u := by
  intro j a
  have ⟨l,r,b⟩ := of_decide_eq_true a
  change j<16+1434 at r
  have t := List.all_eq_true.mp subsetChecked (j-16) (List.mem_range.mpr (by omega))
  rw [testSubset,show 16+(j-16)=j by omega,beq_iff_eq] at t
  have eq : digit sample j=digit whole j := by
    split at t
    · exact t
    · omega
  have f := h j (decide_eq_true ⟨l,r,eq ▸ b⟩)
  simpa only [readBit,answer,writeBit,direction,eq] using f

theorem records {m : Table} (h : Follows m initial 16 1433=true) :
    ∃ q : Q, Consistent sample m q := by
  obtain ⟨u,_,f⟩ := extracts _ _ _ _ h
  refine ⟨u,sparsen ?_⟩
  intro j a
  obtain ⟨l,r,_⟩ := of_decide_eq_true a
  change j<16+1434 at r
  exact f _ l (by omega)

theorem recordStop {m : Table} {z : Zip} {i k : ℕ} (h : Follows m z i k=true) :
    Stops (tick m) z k := by
  induction k generalizing z i with
  | zero =>
    simp only [Follows,Bool.and_eq_true,Option.isNone_iff_eq_none] at h
    exact ⟨_,rfl,by simp [tick,h.2]⟩
  | succ k ih =>
    rw [Follows] at h
    cases d : m z.state (front z.fore) with
    | none => simp [d] at h
    | some a =>
      obtain ⟨w,r,s⟩ := a
      simp only [d,Bool.and_eq_true] at h
      have g : iter (tick m) z 1=some (swing z.back z.fore (w,r,s)) := by
        change tick m z=_
        rw [tick,d];rfl
      rw [Nat.add_comm]
      exact stop_join g (ih h.2)

theorem examples : (digits.all fun v => Follows (table v) initial 16 1433)=true := by
  decide +kernel
end Infer105
#print axioms Infer105.examples
#print axioms Infer105.records
