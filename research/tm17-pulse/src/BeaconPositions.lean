import BeaconSingle
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.PrimeCounting
/-! Where the bits lie, and limitations of every adaptive Beacon17 schedule.
There are infinitely many omitted even rows. Up to X, their number is
bounded by the number of primes up to X+1. The word is not eventually periodic.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Beacon.Plan
variable (f : ℕ → Bool) {i j k m d : ℕ}

theorem prefixLength (i k : ℕ) :
    (prefixAt f i k []).length + line f i = line f (i+k) := by
  induction k generalizing i with
  | zero => simp [prefixAt]
  | succ k ih =>
    have h := ih (i+1)
    rw [show i+1+k=i+(k+1) by omega,stepLine f i] at h
    rw [prefixAt,block]
    split <;> rename_i e
    · rw [ite_eq_left e] at h
      simp only [more,List.length_cons]
      omega
    rw [ite_eq_right e] at h
    simp only [short,List.length_cons]
    omega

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
    ((input f).2 (↑(m-1 : ℕ))=true ↔ Chosen f m) ∧
    ((input f).2 (↑m)=true ↔ Chosen f m) := by
  rcases span f lo ev with ⟨k,rfl⟩|⟨k,e,h,_⟩
  · exact ⟨iff_of_true (chosenCells f k).1 ⟨k,rfl⟩,iff_of_true (chosenCells f k).2 ⟨k,rfl⟩⟩
  subst m
  have no : ¬Chosen f (line f k+2) := fun g => (chosenNext f k).mp g h
  have a := bitAfter f k 0 (by rw [ite_eq_left h];decide)
  have b := bitAfter f k 1 (by rw [ite_eq_left h];decide)
  rw [block,ite_eq_left h] at a b
  have a' : (input f).2 (↑(line f k+2-1 : ℕ))=false := a
  have b' : (input f).2 (↑(line f k+2 : ℕ))=false := b
  rw [a',b']
  exact ⟨iff_of_false (by decide) no,iff_of_false (by decide) no⟩

/-- A prime p forces an omission at p−1 or p+1. -/
theorem unboundedGaps (limit : ℕ) : ∃ m, limit<m ∧ 6≤m ∧ 2∣m ∧ ¬Chosen f m := by
  obtain ⟨p,hp,q⟩ := Nat.exists_infinite_primes (limit+8)
  have odd := q.eq_two_or_odd
  by_cases h : Chosen f (p-1)
  · obtain ⟨k,e⟩ := h
    have w := (wideIff f (line f k)).mpr (Or.inl (by rw [show line f k+1=p by omega];exact q))
    exact ⟨line f k+2,by omega,by omega,by omega,fun g => (chosenNext f k).mp g w⟩
  exact ⟨p-1,by omega,by omega,by omega,h⟩

/-- All even rows in these arbitrarily long intervals are on the schedule. -/
theorem fullIntervals (limit k : ℕ) : ∃ a, limit<a ∧ 6≤a ∧ 2∣a ∧
    ∀ m, a≤m → m≤a+2*k → 2∣m → Chosen f m := by
  obtain ⟨n,lt,hn,he,g,_⟩ := longTwo limit (k+2)
  refine ⟨n+2,by omega,by omega,by omega,?_⟩
  intro m low high ev
  rcases span f (by omega : 6≤m) ev with h|⟨i,e,w,_⟩
  · exact h
  let d := (m-n-2)/2
  have a := g d (by unfold d;omega)
  have b := g (d+1) (by unfold d;omega)
  rw [show n+2*d+1=line f i+1 by unfold d;omega] at a
  rw [show n+2*(d+1)+1=line f i+3 by unfold d;omega] at b
  exact (b (((wideIff f _).mp w).resolve_left a).1).elim

theorem aperiodic (limit period : ℕ) (pos : 0<period) :
    ¬∀ i : ℕ, limit ≤ i → (input f).2 (↑(i+period : ℕ))=(input f).2 (↑i) := by
  intro repeats
  obtain ⟨a,lt,large,ev,all⟩ := fullIntervals f limit period
  have goal (n : ℕ) (hn : a≤n) (he : 2∣n) : (input f).2 (↑n)=true := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases low : n≤a+2*period
      · exact (pairCells f (by omega : 6≤n) he).2.mpr (all n hn low he)
      have early := ih (n-2*period) (by omega) (by omega) (by omega)
      have g := repeats (n-2*period) (by omega)
      have h := repeats (n-2*period+period) (by omega)
      rw [show n-2*period+period+period=n by omega] at h
      exact h.trans (g.trans early)
  obtain ⟨m,big,lo,even,no⟩ := unboundedGaps f a
  exact no ((pairCells f lo even).2.mp (goal m (by omega) even))

def misses (x : ℕ) : Finset ℕ :=
  (Finset.range (x+1)).filter (fun n => 6≤n ∧ 2∣n ∧ (input f).2 (↑n)=false)

def charge (m : ℕ) : ℕ := if (m-1).Prime then m-1 else m+1

theorem missFacts {x : ℕ} (h : m ∈ misses f x) :
    m≤x ∧ ¬Chosen f m ∧ Chosen f (m+2) ∧ (charge m).Prime := by
  obtain ⟨lt,lo,ev,b⟩ := Finset.mem_filter.mp h
  rw [Finset.mem_range] at lt
  have no : ¬Chosen f m := by
    intro g
    have := (pairCells f lo ev).2.mpr g
    rw [b] at this
    contradiction
  obtain ⟨i,e,w,u⟩ := (span f lo ev).resolve_left no
  refine ⟨by omega,no,⟨i+1,u⟩,?_⟩
  have hw := (wideIff f _).mp w
  rw [show line f i+1=m-1 by omega,show line f i+3=m+1 by omega] at hw
  unfold charge
  split <;> rename_i p
  · exact p
  exact (hw.resolve_left p).1

/-- Every omitted even number can be charged to an adjacent prime.
Two omissions cannot share one prime, since they are never consecutive. -/
theorem missBound (x : ℕ) : (misses f x).card ≤ Nat.primeCounting (x+1) := by
  rw [←Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card_of_injOn charge
  · intro m h
    obtain ⟨le,_,_,p⟩ := missFacts f h
    exact Nat.mem_primesLE.mpr ⟨by unfold charge;split <;> omega,p⟩
  intro m hm n hn eq
  obtain ⟨_,a,b,_⟩ := missFacts f hm
  obtain ⟨_,c,d,_⟩ := missFacts f hn
  obtain ⟨_,lo,_,_⟩ := Finset.mem_filter.mp hm
  obtain ⟨_,lo',_,_⟩ := Finset.mem_filter.mp hn
  have ne : n≠m+2 := fun e => c (e.symm ▸ b)
  have ne' : m≠n+2 := fun e => a (e.symm ▸ d)
  unfold charge at eq
  split at eq <;> split at eq <;> omega

end TM17.Beacon.Plan
#print axioms TM17.Beacon.Plan.pairCells
#print axioms TM17.Beacon.Plan.unboundedGaps
#print axioms TM17.Beacon.Plan.fullIntervals
#print axioms TM17.Beacon.Plan.aperiodic

#print axioms TM17.Beacon.Plan.missBound
