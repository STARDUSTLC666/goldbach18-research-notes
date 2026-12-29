import PulseTape
import BeaconDensity
/-! R83. Exact placement of the pulses. Adapted from BeaconPositions;
the R81 skip count bounds apply to the even positions without change. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Beacon.Pulse
open Plan (line growth linear stepLine wide Chosen chosenNext span misses marked)
variable (f : ℕ → Bool) {k i j m d : ℕ}

theorem prefixAppend (i k : ℕ) (r : Bits) :
    prefixAt f i k r=prefixAt f i k [] ++ r := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [prefixAt,prefixAt,ih,block,block]
    split <;> rfl

theorem bitAfter (k d : ℕ) (small : d < if wide f (line f k) then 4 else 2) :
    (input f).2 (↑(line f k+1+d : ℕ))=(block f k [])[d]?.getD false := by
  obtain ⟨lo,hi,_⟩ := linear f k
  have less : d<4 := by split at small <;> omega
  have e := prefixLength f 0 k
  rw [Nat.zero_add] at e
  change (prefixAt f 0 k []).length+6=line f k at e
  rw [agree f (k+(k+2)) _ (by omega),prefixAdd,Nat.zero_add,prefixAppend f 0 k]
  rw [show line f k+1+d = (prefixAt f 0 k []).length+d+7 by omega]
  change ((prefixAt f 0 k [] ++ prefixAt f k (k+2) [])[((prefixAt f 0 k []).length+d)]?).getD false=_
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,prefixAt,block,block]
  split <;> rename_i h
  · rw [ite_eq_left h] at small
    have cases : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> rfl
  rw [ite_eq_right h] at small
  have cases : d=0 ∨ d=1 := by omega
  rcases cases with rfl|rfl <;> rfl

theorem chosenCells (k : ℕ) :
    (input f).2 (↑(line f k-1 : ℕ))=true ∧ (input f).2 (↑(line f k))=true := by
  cases k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k =>
    rw [stepLine]
    by_cases h : wide f (line f k)=true
    · rw [ite_eq_left h]
      have a := bitAfter f k 2 (by rw [ite_eq_left h];decide)
      have b := bitAfter f k 3 (by rw [ite_eq_left h];decide)
      rw [block,ite_eq_left h] at a b
      exact ⟨a,b⟩
    rw [ite_eq_right h]
    have a := bitAfter f k 0 (by rw [ite_eq_right h];decide)
    have b := bitAfter f k 1 (by rw [ite_eq_right h];decide)
    rw [block,ite_eq_right h] at a b
    exact ⟨a,b⟩


theorem pairCells (lo : 6≤m) (ev : 2∣m) :
    ((initial f).2 (↑m)=true ↔ ¬ Chosen f m) ∧
    ((initial f).2 (↑(m-1 : ℕ))=true ↔ ¬ Chosen f m ∧ ¬(m-1).Prime) := by
  change ((!(input f).2 (↑m))=true ↔ _) ∧ ((!(input f).2 (↑(m-1:ℕ)))=true ↔ _)
  rcases span f lo ev with ⟨k,rfl⟩|⟨k,e,h,_⟩
  · have w : Chosen f (line f k) := ⟨k,rfl⟩
    rw [(chosenCells f k).1,(chosenCells f k).2]
    simp [w]
  subst m
  have no : ¬Chosen f (line f k+2) := fun g => (chosenNext f k).mp g h
  have a := bitAfter f k 0 (by rw [ite_eq_left h];decide)
  have b := bitAfter f k 1 (by rw [ite_eq_left h];decide)
  rw [block,ite_eq_left h] at a b
  have a' : (input f).2 (↑(line f k+2-1:ℕ))=decide (line f k+1).Prime := a
  have b' : (input f).2 (↑(line f k+2:ℕ))=false := b
  rw [a',b']
  simp [no]

def rightMarks (x : ℕ) := (Finset.range (x+1)).filter (fun n : ℕ =>
  6≤n ∧ 2∣n ∧ (initial f).2 (↑n)=true)

def leftMarks (x : ℕ) := (Finset.range (x+1)).filter (fun n : ℕ =>
  6≤n ∧ 2∣n ∧ (initial f).2 (↑(n-1:ℕ))=true)

def mass (x : ℕ) := (rightMarks f x).card + (leftMarks f x).card

theorem exactSets (x : ℕ) :
    rightMarks f x = misses f x ∧
    leftMarks f x = (misses f x).filter (fun m => ¬(m-1).Prime) := by
  constructor
  · ext m
    constructor
    · intro h
      obtain ⟨lt,lo,ev,y⟩ := Finset.mem_filter.mp h
      exact Plan.isMissed f lo (Nat.le_of_lt_succ (Finset.mem_range.mp lt)) ev
        ((pairCells f lo ev).1.mp y)
    intro h
    obtain ⟨lt,lo,ev,_⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨lt,lo,ev,(pairCells f lo ev).1.mpr (Plan.missFacts f h).2.1⟩
  ext m
  constructor
  · intro h
    obtain ⟨lt,lo,ev,y⟩ := Finset.mem_filter.mp h
    obtain ⟨no,p⟩ := (pairCells f lo ev).2.mp y
    exact Finset.mem_filter.mpr ⟨Plan.isMissed f lo
      (Nat.le_of_lt_succ (Finset.mem_range.mp lt)) ev no,p⟩
  intro h
  obtain ⟨miss,p⟩ := Finset.mem_filter.mp h
  obtain ⟨lt,lo,ev,_⟩ := Finset.mem_filter.mp miss
  exact Finset.mem_filter.mpr ⟨lt,lo,ev,(pairCells f lo ev).2.mpr
    ⟨(Plan.missFacts f miss).2.1,p⟩⟩

theorem massBounds (x : ℕ) :
    (misses f x).card ≤ mass f x ∧ mass f x ≤ 2*(misses f x).card := by
  rw [mass,(exactSets f x).1,(exactSets f x).2]
  have h := Finset.card_filter_le (misses f x) (fun m => ¬(m-1).Prime)
  omega


theorem saving {x : ℕ} (hx : 8≤x) : mass f x < 2*(misses f x).card := by
  have p : (8-1 : ℕ).Prime := by decide
  have w : wide f (line f 0)=true := (Plan.wideIff f _).mpr (Or.inl p)
  have no : ¬Chosen f 8 := fun h => (chosenNext f 0).mp h w
  have v := Plan.isMissed f (by decide : 6≤8) hx (by decide) no
  have small : (misses f x).filter (fun m => ¬(m-1).Prime) ⊂ misses f x := by
    exact ⟨Finset.filter_subset _ _,fun g => (Finset.mem_filter.mp (g v)).2 p⟩
  rw [mass,(exactSets f x).1,(exactSets f x).2]
  have h := Finset.card_lt_card small
  omega

theorem singles (x : ℕ) :
    mass (fun _ => false) x = (misses (fun _ => false) x).card := by
  let g : ℕ → Bool := fun _ => false
  change mass g x = (misses g x).card
  rw [mass,(exactSets g x).1,(exactSets g x).2]
  have h : (misses g x).filter (fun m => ¬(m-1).Prime) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro m hm
    obtain ⟨miss,p⟩ := Finset.mem_filter.mp hm
    obtain ⟨_,lo,ev,_⟩ := Finset.mem_filter.mp miss
    obtain ⟨k,e,w,_⟩ := (span g lo ev).resolve_left (Plan.missFacts g miss).2.1
    have prime := ((Plan.wideIff g _).mp w).resolve_right (fun z => Bool.false_ne_true z.2)
    apply p
    rw [show m-1=line g k+1 by omega]
    exact prime
  rw [h,Finset.card_empty,Nat.add_zero]

theorem unbounded (limit : ℕ) :
    ∃ m : ℕ, limit<m ∧ (initial f).2 (↑m)=true := by
  obtain ⟨m,lt,lo,ev,no⟩ := Plan.unboundedGaps f limit
  exact ⟨m,lt,(pairCells f lo ev).1.mpr no⟩

theorem aperiodic (limit period : ℕ) (pos : 0<period) :
    ¬∀ i : ℕ, limit ≤ i → (initial f).2 (↑(i+period : ℕ))=(initial f).2 (↑i) := by
  intro repeats
  obtain ⟨a,lt,large,ev,all⟩ := Plan.fullIntervals f limit period
  have goal (n : ℕ) (hn : a≤n) (he : 2∣n) : (initial f).2 (↑n)=false := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases low : n≤a+2*period
      · exact Bool.eq_false_iff.mpr (fun b => ((pairCells f (by omega : 6≤n) he).1.mp b)
          (all n hn low he))
      have early := ih (n-2*period) (by omega) (by omega) (by omega)
      have g := repeats (n-2*period) (by omega)
      have h := repeats (n-2*period+period) (by omega)
      rw [show n-2*period+period+period=n by omega] at h
      exact h.trans (g.trans early)
  obtain ⟨m,big,lo,even,no⟩ := Plan.unboundedGaps f a
  exact Bool.false_ne_true ((goal m (by omega) even).symm.trans ((pairCells f lo even).1.mpr no))

open Filter Topology

theorem zeroDensity :
    Tendsto (fun x : ℕ => ((mass f x) : ℝ) / ((x+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have r := (Plan.zeroMissDensity f).const_mul (2:ℝ)
  rw [mul_zero] at r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r ?_ ?_
  · exact Eventually.of_forall (fun x => by positivity)
  apply Eventually.of_forall
  intro x
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (massBounds f x).2) (by positivity)

end TM17.Beacon.Pulse
#print axioms TM17.Beacon.Pulse.pairCells
#print axioms TM17.Beacon.Pulse.exactSets
#print axioms TM17.Beacon.Pulse.saving
#print axioms TM17.Beacon.Pulse.singles
#print axioms TM17.Beacon.Pulse.unbounded
#print axioms TM17.Beacon.Pulse.aperiodic
#print axioms TM17.Beacon.Pulse.zeroDensity
