import PeriodRows
/-! Two ultimately periodic inputs with a common right tail.
The locality argument adapts RelayInfinite to a three-cell look-ahead. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Period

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

def shift (x : Config 17) (a : Move 17) : Config 17 :=
  (a.2.2, fun i =>
    let j := i + (if a.2.1 then (1 : ℤ) else -1)
    if j=0 then a.1 else x.2 j)

theorem stepView (x : Config 17) :
    step machine x=(act machine x.1 (x.2 0)).map (shift x) := rfl

theorem advanceSignal (x : Config 17) (t : ℕ) :
    Signal x (t+1) ↔ ∃ y, step machine x=some y ∧ Signal y t := by
  unfold Signal
  rw [Nat.add_comm t 1,run_add]
  change (∃ y, (step machine x).bind (fun z => run machine z t)=some y ∧ Alarm y) ↔ _
  cases step machine x <;> simp

theorem locality {x y : Config 17} {t : ℕ}
    (hs : x.1=y.1) (h : ∀ i : ℤ, i≤(t:ℤ)+3 → x.2 i=y.2 i) :
    Signal x t ↔ Signal y t := by
  induction t generalizing x y with
  | zero =>
    have base (c : Config 17) : Signal c 0 ↔ Alarm c := by
      change (∃ z, some c=some z ∧ Alarm z) ↔ _
      simp
    rw [base,base]
    unfold Alarm
    rw [hs,h 0 (by omega),h 3 (by omega)]
  | succ t ih =>
    rw [advanceSignal,advanceSignal,stepView,stepView,hs,h 0 (by omega)]
    cases act machine y.1 (y.2 0) with
    | none => simp
    | some a =>
      simp
      apply ih (x:=shift x a) (y:=shift y a) rfl
      intro i hi
      dsimp only [shift]
      split
      · rw [h (i+1) (by omega)]
      · rw [h (i + -1) (by omega)]

theorem same (n : ℕ) {k t : ℕ} (hle : t≤k) :
    Signal (stream n) t ↔ Signal (view (entry n (fuel k []))) t :=
  locality rfl (fun i hi => agrees n k i (by omega))

theorem fuelAdd (k d : ℕ) : fuel (k+d) []=fuel k (fuel d []) := by
  induction k with
  | zero => rw [Nat.zero_add];rfl
  | succ k ih => rw [Nat.succ_add,fuel,fuel,ih]

def Silent (x : Config 17) : Prop := ∀ t, ¬Signal x t

theorem oneStream {n : ℕ} (hn : 6≤n) (he : 2∣n) :
    Silent (stream n) ↔ ∀ j, Has (n+4*j) := by
  constructor
  · intro silent k
    by_contra bad
    obtain ⟨t,hit⟩ := unsafeRows hn he bad
    apply silent t
    apply (same n (k:=k+t) (by omega)).mpr
    rw [fuelAdd]
    exact hit _
  · intro yes t alarm
    obtain ⟨d,hd,g⟩ := rows hn he (k:=t+1) (fun j _ => yes j)
    exact (g []).2 t (by omega) ((same n (k:=t+1) (by omega)).mp alarm)

theorem twoStreams :
    Silent (stream 6) ∧ Silent (stream 8) ↔
      ∀ n : ℕ, 4≤n → Even n → Has n := by
  rw [oneStream (by decide : 6≤6) (by decide),oneStream (by decide : 6≤8) (by decide)]
  constructor
  · rintro ⟨a,b⟩ n large ⟨j,h⟩
    by_cases small : n=4
    · exact ⟨2,2,by decide,by decide,by omega⟩
    by_cases even : j%2=0
    · rw [show n=8+4*(j/2-2) by omega]
      exact b _
    rw [show n=6+4*(j/2-1) by omega]
    exact a _
  · intro good
    exact ⟨fun j => good _ (by omega) ⟨3+2*j,by omega⟩,
      fun j => good _ (by omega) ⟨4+2*j,by omega⟩⟩

end TM17.Period
#print axioms TM17.Period.periodic
#print axioms TM17.Period.oneStream
#print axioms TM17.Period.twoStreams
