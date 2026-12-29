import DenseStream
/-! Exchange the two tape symbols.  In this convention all negative
coordinates are zero, and exactly three marks suffice per new row.
The three arithmetic offsets use the same square. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Dense.Queue

def flip (x : Config 17) : Config 17 := (x.1, fun i => !(x.2 i))
def invert (a : Move 17) : Move 17 := (!a.1,a.2)
def sparse : Machine 17 :=
  fun q => ((machine q).2.map invert,(machine q).1.map invert)

def tape := flip stream

theorem conjugate (x : Config 17) :
    step sparse (flip x)=(step machine x).map flip := by
  unfold step sparse flip
  cases b : x.2 0
  · simp only [b,Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
    cases (machine x.1).1 with
    | none => rfl
    | some a =>
      apply congrArg some
      refine Prod.ext rfl ?_
      funext i
      dsimp only [invert]
      by_cases h : i + (if a.2.1 then (1:ℤ) else -1)=0 <;> simp only [h,ite_true,ite_false]
      · exact ite_eq_left h
      · exact ite_eq_right h
  · simp only [b,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
    cases (machine x.1).2 with
    | none => rfl
    | some a =>
      apply congrArg some
      refine Prod.ext rfl ?_
      funext i
      dsimp only [invert]
      by_cases h : i + (if a.2.1 then (1:ℤ) else -1)=0 <;> simp only [h,ite_true,ite_false]
      · exact ite_eq_left h
      · exact ite_eq_right h

theorem transfer (t : ℕ) :
    run sparse tape t=(run machine stream t).map flip := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add,run_add machine,ih]
    cases run machine stream t with
    | none => rfl
    | some x => exact conjugate x

theorem endTransfer (t : ℕ) : EndAt sparse tape t ↔ EndAt machine stream t := by
  rw [endIff,endIff,transfer,transfer]
  simp

def offset (k : ℕ) := k*(k+8)

theorem offsetNext (k : ℕ) :
    offset (k+1)=offset k+(4+2*k)+5 := by
  simp only [offset,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

theorem square (k : ℕ) : offset (k+1)+16=(k+5)^2 := by
  simp only [offset,pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

theorem shift (k i : ℕ) : letter 4 (offset k+i)=letter (4+2*k) i := by
  induction k generalizing i with
  | zero => rw [show offset 0=0 by rfl,Nat.zero_add]
  | succ k ih =>
    rw [offsetNext,show offset k+(4+2*k)+5+i=offset k+(4+2*k+5+i) by omega,ih,
      letter,ite_eq_right (by omega),Nat.add_sub_cancel_left,
      show 4+2*k+2=4+2*(k+1) by omega]

theorem zeros (i : ℕ) :
    letter 4 i=false ↔ ∃ k, i+5=offset (k+1) ∨ i+2=offset (k+1) ∨ i+1=offset (k+1) := by
  constructor
  · intro h
    have ex : ∃ k, i<offset (k+1) := ⟨i,by rw [offsetNext];omega⟩
    let k := Nat.find ex
    have lt : i<offset (k+1) := Nat.find_spec ex
    have le : offset k≤i := by
      by_contra! g
      have hk : 1≤k := by
        by_contra! small
        rw [show k=0 by omega,show offset 0=0 by rfl] at g
        omega
      exact Nat.find_min ex (show k-1<k by omega) (by rwa [Nat.sub_add_cancel hk])
    rw [offsetNext] at lt
    rw [show i=offset k+(i-offset k) by omega,shift,letter,ite_eq_left (by omega)] at h
    rw [decide_eq_false_iff_not] at h
    refine ⟨k,?_⟩
    rw [offsetNext]
    omega
  · rintro ⟨k,h⟩
    rw [offsetNext] at h
    rw [show i=offset k+(i-offset k) by omega,shift,letter,ite_eq_left (by omega),
      decide_eq_false_iff_not]
    omega

theorem marks (x : ℤ) :
    tape.2 x=true ↔ (0≤x ∧ x<4) ∨ ∃ k : ℕ,
      x+17=↑((k+5)^2 : ℕ) ∨ x+14=↑((k+5)^2 : ℕ) ∨ x+13=↑((k+5)^2 : ℕ) := by
  have late (k : ℕ) : 25≤(k+5)^2 := by rw [←square,offsetNext];omega
  change (!(stream.2 x))=true ↔ _
  simp only [stream,Bool.not_eq_true']
  by_cases small : x<4
  · have no : ¬∃ k : ℕ,
        x+17=↑((k+5)^2 : ℕ) ∨ x+14=↑((k+5)^2 : ℕ) ∨ x+13=↑((k+5)^2 : ℕ) := by
      rintro ⟨k,h⟩
      have := late k
      omega
    rw [or_iff_left no,ite_eq_left small]
    split <;> simp <;> omega
  rw [ite_eq_right (show ¬x<0 by omega),ite_eq_right small,zeros,or_iff_right (by omega)]
  exact exists_congr fun k => by rw [←square];omega

theorem accurate (t : ℕ) :
    EndAt sparse tape t ↔ ∃ k, FirstBad k ∧ t=stamp k := by
  rw [endTransfer,exactTime]

theorem reduction :
    ((∃ t, EndAt sparse tape t) ↔ ∃ n, 4≤n ∧ n%2=0 ∧ ¬Has n) ∧
    (∀ t, EndAt sparse tape t → ∃ n, 4≤n ∧ n%2=0 ∧ ¬Has n ∧ n≤t) := by
  simp only [endTransfer]
  exact ⟨haltIff,fun _ => timed⟩

end TM17.Dense.Queue
#print axioms TM17.Dense.Queue.conjugate
#print axioms TM17.Dense.Queue.marks
#print axioms TM17.Dense.Queue.accurate
#print axioms TM17.Dense.Queue.reduction
