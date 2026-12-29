import BeaconLine
import BeaconBudget
/-! The two right-periodic input tapes. The finite-prefix argument
adapts PeriodTail and RelayInfinite to a real missing C1 instruction.
Each completed row pays at least the length of its first left scan. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace TM17.Beacon
def stream (n : ℕ) : Config 17 := (1,fun i =>
  if i≤6 then (view (entry n [])).2 i else decide (2≤(i.toNat-7)%4))

theorem periodic (n : ℕ) (i : ℤ) (hi : 7≤i) :
    (stream n).2 i=true ↔ i%4=1 ∨ i%4=2 := by
  simp only [stream,ite_eq_right (show ¬i≤6 by omega),decide_eq_true_eq]
  omega

theorem fuelBit {k j : ℕ} (h : j<4*k) :
    (fuel k [])[j]?.getD false=decide (2≤j%4) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    by_cases lt : j<4
    · have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
      rcases cases with rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨u,rfl⟩ : ∃ u,j=u+4 := ⟨j-4,by omega⟩
    rw [show (u+4)%4=u%4 by omega]
    exact ih (by omega : u<4*k)

theorem agrees (n k : ℕ) (i : ℤ) (hi : i≤6+4*(k:ℤ)) :
    (stream n).2 i=(view (entry n (fuel k []))).2 i := by
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    change (j:ℤ)≤_ at hi
    by_cases small : j≤6
    · have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨d,rfl⟩ : ∃ d,j=d+7 := ⟨j-7,by omega⟩
    change (if (↑(d+7:ℕ):ℤ)≤6 then (view (entry n [])).2 (↑(d+7:ℕ):ℤ) else decide (2≤(d+7-7)%4))=
      (fuel k [])[d]?.getD false
    rw [ite_eq_right (show ¬(↑(d+7:ℕ):ℤ)≤6 by omega),Nat.add_sub_cancel]
    exact (fuelBit (by omega : d<4*k)).symm

theorem cells {n : ℕ} (hn : 6≤n) (i : ℤ) :
    (stream n).2 i=true ↔ i= -(n:ℤ) ∨ i=1-(n:ℤ) ∨ i=3-(n:ℤ) ∨ i=0 ∨
      (5≤i ∧ (i%4=1 ∨ i%4=2)) := by
  by_cases hi : 7≤i
  · rw [periodic n i hi];omega
  rw [agrees n 0 i (by omega)]
  cases i with
  | negSucc j =>
    change (zero (n-3-1) (one 1 (zero 1 (one 2 []))))[j]?.getD false=true ↔ _
    simp [zero,one,read_rep]
    omega
  | ofNat j =>
    rw [show Int.ofNat j=(j:ℤ) from rfl] at hi ⊢
    have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact iff_of_true rfl (by omega) | exact iff_of_false (show ¬false=true by decide) (by omega)

def advanceView (x : Config 17) (a : Move 17) : Config 17 :=
  (a.2.2, fun i =>
    let j := i + (if a.2.1 then (1 : ℤ) else -1)
    if j=0 then a.1 else x.2 j)

theorem stepView (x : Config 17) :
    step machine x=(act machine x.1 (x.2 0)).map (advanceView x) := rfl

/-- Before time t, cells to the right of t cannot affect halting. -/
theorem locality {x y : Config 17} {t : ℕ}
    (hs : x.1=y.1) (h : ∀ i : ℤ, i≤(t:ℤ) → x.2 i=y.2 i) :
    run machine x t=none ↔ run machine y t=none := by
  induction t generalizing x y with
  | zero => simp [run]
  | succ t ih =>
    rw [Nat.add_comm t 1,run_add,run_add machine y]
    change (step machine x).bind _=none ↔ (step machine y).bind _=none
    rw [stepView,stepView,hs,h 0 (by omega)]
    cases act machine y.1 (y.2 0) with
    | none => exact Iff.rfl
    | some a =>
      change run machine (advanceView x a) t=none ↔ run machine (advanceView y a) t=none
      apply ih (x:=advanceView x a) (y:=advanceView y a) rfl
      intro i hi
      dsimp only [advanceView]
      split
      · rw [h (i+1) (by omega)]
      · rw [h (i + -1) (by omega)]

theorem fuelAdd (k d : ℕ) : fuel (k+d) []=fuel k (fuel d []) := by
  induction k with
  | zero => rw [Nat.zero_add];rfl
  | succ k ih => rw [Nat.succ_add,fuel,fuel,ih]

variable {n k t : ℕ}

theorem same (n : ℕ) (h : t≤4*k+6) :
    run machine (stream n) t=none ↔ run machine (view (entry n (fuel k []))) t=none :=
  locality rfl (fun i hi => agrees n k i (by omega))

theorem haltIff {x : Config 17} :
    HaltAt x t ↔ run machine x t≠none ∧ run machine x (t+1)=none := by
  change (∃ y, run machine x t=some y ∧ step machine y=none) ↔
      _ ∧ (run machine x t).bind (step machine)=none
  cases run machine x t <;> simp

/-- A successful prefix forces this many transitions, including the
first scan of the row immediately beyond the prefix. -/
def window (n k : ℕ) := n*(k+1) + 2*k*k

theorem safeWindow (hn : 6≤n) (he : 2∣n) (yes : ∀ j<k, Has (n+4*j)) (r : Bits) :
    run machine (view (entry n (fuel k r))) (window n k)≠none := by
  induction k generalizing n with
  | zero =>
    rw [show window n 0=n by simp [window]]
    exact entrySurvives hn r
  | succ k ih =>
    obtain ⟨i,hi,first⟩ := row hn he (yes 0 (by omega))
    have rest (j : ℕ) (hj : j<k) : Has (n+4+4*j) := by
      rw [show n+4+4*j=n+4*(j+1) by omega]
      exact yes (j+1) (by omega)
    have nextWindow := ih (n:=n+4) (by omega) (by omega) rest
    have early := entryDelay hn hi (first (fuel k r))
    have whole := afterSuccess (iterate_sound (first (fuel k r))) nextWindow
    apply earlier whole
    unfold window
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega

theorem within {t : ℕ} (hn : 6≤n) (he : 2∣n) (yes : ∀ j<k, Has (n+4*j))
    (le : t≤window n k) : run machine (stream n) t≠none := by
  intro stop
  have dead := (same n (k:=k+t) (by omega)).mp stop
  rw [fuelAdd] at dead
  exact earlier (safeWindow hn he yes _) le dead

theorem noEarlier (hn : 6≤n) (he : 2∣n) (yes : ∀ j<k, Has (n+4*j))
    (h : HaltAt (stream n) t) : window n k≤t := by
  by_contra! early
  exact within hn he yes (by omega : t+1≤window n k) (haltIff.mp h).2

theorem windowLower (hn : 6≤n) : n+4*k≤window n k := by
  unfold window
  rw [Nat.mul_add,Nat.mul_one]
  have h := Nat.mul_le_mul_right k (show 4≤n by omega)
  omega

/-- The finite prefix can be extended arbitrarily far without changing the
time of the halt. The infinite right-periodic word therefore halts too. -/
theorem haltOnFailure (hn : 6≤n) (he : 2∣n) (bad : ¬Has (n+4*k)) :
    ∃ t, HaltAt (stream n) t := by
  obtain ⟨t,stop⟩ := unsafeRows hn he bad
  have h := haltIff.mp (stop (fuel t []))
  rw [←fuelAdd] at h
  exact ⟨t,haltIff.mpr ⟨fun dead => h.1 ((same n (k:=k+t) (by omega)).mp dead),
    (same n (k:=k+t) (by omega)).mpr h.2⟩⟩

theorem streamIff (hn : 6≤n) (he : 2∣n) :
    (∃ t, HaltAt (stream n) t) ↔ ∃ j, ¬Has (n+4*j) := by
  constructor
  · rintro ⟨t,hit⟩
    by_contra! good
    have late := noEarlier hn he (k:=t+1) (fun j _ => good j) hit
    have lower := windowLower (k:=t+1) hn
    omega
  · rintro ⟨j,bad⟩
    exact haltOnFailure hn he bad

def Bad (n : ℕ) : Prop :=
  4≤n ∧ Even n ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p+q≠n

private theorem selectFirst {j : ℕ} (h : ¬Has (n+4*j)) :
    ∃ k, ¬Has (n+4*k) ∧ ∀ i<k, Has (n+4*i) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases ok : ∀ i<j, Has (n+4*i)
    · exact ⟨j,h,ok⟩
    push Not at ok
    obtain ⟨i,lt,bad⟩ := ok
    exact ih i lt bad

theorem timedFirst (hn : 6≤n) (he : 2∣n) (h : HaltAt (stream n) t) :
    ∃ k, Bad (n+4*k) ∧ (∀ i<k, Has (n+4*i)) ∧ n*(k+1)+2*k*k≤t ∧ n+4*k≤t := by
  obtain ⟨j,bad⟩ := (streamIff hn he).mp ⟨t,h⟩
  obtain ⟨k,w,past⟩ := selectFirst bad
  have lower := noEarlier hn he past h
  refine ⟨k,⟨by omega,⟨n/2+2*k,by omega⟩,?_⟩,past,lower,(windowLower hn).trans lower⟩
  exact fun p q hp hq eq => w ⟨p,q,hp,hq,eq⟩

theorem budget (hn : 6≤n) (he : 2∣n) (h : HaltAt (stream n) t) :
    ∃ m, Bad m ∧ m≤t := by
  obtain ⟨j,b,_,_,small⟩ := timedFirst hn he h
  exact ⟨_,b,small⟩

theorem twoStreams :
    (∃ t, HaltAt (stream 6) t ∨ HaltAt (stream 8) t) ↔ ∃ m, Bad m := by
  constructor
  · rintro ⟨t,h|h⟩
    · obtain ⟨m,b,_⟩ := budget (by decide) (by decide) h
      exact ⟨m,b⟩
    · obtain ⟨m,b,_⟩ := budget (by decide) (by decide) h
      exact ⟨m,b⟩
  · rintro ⟨m,large,⟨j,h⟩,no⟩
    have neq : m≠4 := fun eq => no 2 2 (by decide) (by decide) (by omega)
    by_cases even : j%2=0
    · have bad : ¬Has (8+4*(j/2-2)) := by
        rintro ⟨p,q,hp,hq,eq⟩
        exact no p q hp hq (by omega)
      obtain ⟨t,hit⟩ := haltOnFailure (by decide) (by decide) bad
      exact ⟨t,Or.inr hit⟩
    have bad : ¬Has (6+4*(j/2-1)) := by
      rintro ⟨p,q,hp,hq,eq⟩
      exact no p q hp hq (by omega)
    obtain ⟨t,hit⟩ := haltOnFailure (by decide) (by decide) bad
    exact ⟨t,Or.inl hit⟩

end TM17.Beacon
#print axioms TM17.Beacon.cells
#print axioms TM17.Beacon.safeWindow
#print axioms TM17.Beacon.timedFirst
#print axioms TM17.Beacon.streamIff
#print axioms TM17.Beacon.twoStreams
