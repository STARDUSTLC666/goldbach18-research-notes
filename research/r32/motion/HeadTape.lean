import HeadCone
/-! Pointwise stabilization of the *absolute* tape. The head-relative
tape is the same one used in full_equivalence; only the observer changes. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace New18.Head
open Tick (schedule Prior bad_before at_bad increasing)
variable {k t i j : ℕ} {z : ℤ}

/-- The bit at a cell labeled once at time 0. -/
def ink (i : ℕ) (z : ℤ) : Bool := (run fullStep fullBlank i).2 (z-pos i)

lemma ink_step (i : ℕ) (z : ℤ) :
    ink (i+1) z = if z=pos i then (Motion.code (run fullStep fullBlank i)).1 else ink i z := by
  rw [ink,pos_step,run]
  change (let j := z - (pos i+(if Motion.move i then 1 else -1))+
      (if Motion.move i then 1 else -1)
    if j=0 then (Motion.code (run fullStep fullBlank i)).1 else
      (run fullStep fullBlank i).2 j) = _
  let d : ℤ := if Motion.move i then 1 else -1
  change (if z-(pos i+d)+d=0 then _ else (run fullStep fullBlank i).2 (z-(pos i+d)+d)) = _
  simp only [show z-(pos i+d)+d=z-pos i by omega,sub_eq_zero]
  rfl

lemma stays (l : i≤j) (p : ∀ m, i≤m → m<j → z≠pos m) : ink j z=ink i z := by
  induction j, l using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    rw [ink_step,ite_eq_right (p j h (by omega))]
    exact ih (fun m a b => p m a (by omega))

theorem blank_left (h : Prior k) (l : schedule k≤i) (a : z<(k:ℤ)-2) : ink i z=false := by
  have b : ink i z=ink (schedule k) z := stays l (fun m u _ => ne_of_lt (a.trans_le (future h u)))
  rw [b,ink,origin h,(full_pair_iff _ _ _).mpr (Tick.arrive h)]
  simp only [fullPair,decide_eq_false_iff_not]
  omega

lemma unchanged (w : (Motion.code (run fullStep fullBlank i)).1=(run fullStep fullBlank i).2 0) :
    ink (i+1) z=ink i z := by
  rw [ink_step]
  split
  · rename_i a
    rw [w,ink,a,sub_self]
  rfl

lemma fixed_step (f : FirstBad (2*k+4)) (l : schedule (k+1)≤i) :
    ink (i+1) z=ink i z := by
  apply unchanged
  rw [full_run]
  by_cases eq : schedule (k+1)=i
  · rw [←eq,at_bad f];rfl
  rw [show i=schedule (k+1)+(i-schedule (k+1)-1+1) by omega,run_add,at_bad f]
  rcases unit_tail (2*k+3) (i-schedule (k+1)-1) with u|u <;> rw [u] <;> rfl

def Pattern (k : ℕ) (z : ℤ) := (k:ℤ)≤z ∧ z≤3*(k:ℤ)+6 ∧ z≠(k:ℤ)+2

theorem frozen (f : FirstBad (2*k+4)) (l : schedule (k+1)≤i) :
    ink i z=true ↔ Pattern k z := by
  induction i, l using Nat.le_induction with
  | base =>
    rw [ink,stop_origin f,(full_pair_iff _ _ _).mpr (at_bad f)]
    simp only [fullPair,decide_eq_true_eq,Pattern]
    omega
  | succ i l ih => rwa [fixed_step f l]

lemma only_bad {j k : ℕ} (f : FirstBad (2*j+4)) (g : FirstBad (2*k+4)) : j=k := by
  rcases lt_trichotomy j k with b|b|b
  · exact False.elim (f.2.2.1 (g.2.2.2 _ (by omega) f.1 f.2.1))
  · exact b
  exact False.elim (g.2.2.1 (f.2.2.2 _ (by omega) g.1 g.2.1))

theorem late_cell (a : z<(k:ℤ)-2) (l : schedule k≤i) :
    ink i z=true ↔ ∃ r : ℕ, FirstBad (2*r+4) ∧ Pattern r z := by
  by_cases p : Prior k
  · rw [blank_left p l a]
    constructor
    · intro b;cases b
    rintro ⟨r,f,w⟩
    exact False.elim (f.2.2.1 (p _ (by have := w.1;omega) f.1 f.2.1))
  obtain ⟨r,v,f⟩ := bad_before p
  rw [frozen f ((increasing.monotone v).trans l)]
  refine ⟨fun w => ⟨r,f,w⟩,?_⟩
  rintro ⟨j,g,w⟩
  rwa [only_bad f g]

/-- A computable time bound independent of which layers succeed. -/
def settle (z : ℤ) := ((2*z.toNat+8)^5)/10
def endBit (z : ℤ) := ink (settle z) z

theorem after_settle (l : settle z≤i) :
    ink i z=true ↔ ∃ r : ℕ, FirstBad (2*r+4) ∧ Pattern r z := by
  have u := Checkpoint.fifth (z.toNat+2)
  rw [show 2*(z.toNat+2)+4=2*z.toNat+8 by omega] at u
  unfold settle at l
  exact late_cell (k:=z.toNat+2+1) (by omega) (by omega)

theorem end_iff (z : ℤ) :
    endBit z=true ↔ ∃ r : ℕ, FirstBad (2*r+4) ∧ Pattern r z :=
  after_settle le_rfl

theorem stable (l : settle z≤i) : ink i z=endBit z :=
  Bool.eq_iff_iff.mpr ((after_settle l).trans (end_iff z).symm)

theorem empty_end : GB ↔ ∀ z : ℤ, endBit z=false := by
  constructor
  · intro g z
    by_contra! e
    obtain ⟨_,f,_⟩ := (end_iff z).mp (by cases a : endBit z <;> simp_all)
    exact f.2.2.1 (g _ f.1 f.2.1)
  intro b
  by_contra n
  obtain ⟨m,f⟩ := exists_first_bad n
  have := f.1
  have := f.2.1
  obtain ⟨k,rfl⟩ : ∃ k,m=2*k+4 := ⟨(m-4)/2,by omega⟩
  have w := (end_iff k).mpr ⟨k,f,by unfold Pattern;omega⟩
  rw [b] at w
  contradiction
end New18.Head
#print axioms New18.Head.ink_step
#print axioms New18.Head.frozen
#print axioms New18.Head.stable
#print axioms New18.Head.end_iff
#print axioms New18.Head.empty_end
