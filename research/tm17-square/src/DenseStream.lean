import DensePrefix
import Mathlib.Data.Nat.Find
/-! The same fixed stream supplies every even row beginning with four.
Finite-prefix comparisons account for displacements in both directions.
The finite locality argument adapts BeaconInfinite and RelayInfinite. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Dense.Queue

def letter (n i : ℕ) : Bool :=
  if i<n+5 then decide (i<n ∨ i=n+1 ∨ i=n+2)
  else letter (n+2) (i-(n+5))
termination_by i
decreasing_by omega

def stream : Config 17 := (0,fun i =>
  if i<0 then true else if i<4 then false else letter 4 (i.toNat-4))

variable {k i t u n : ℕ}

theorem prefixBit (n : ℕ) (lt : i<k) (r : Bits) :
    (record n k r)[i]?.getD false=letter n i := by
  induction k generalizing n i with
  | zero => omega
  | succ k ih =>
    rw [record,block,one,letter]
    apply Bool.eq_iff_iff.mpr
    rw [read_rep]
    by_cases small : i<n+5
    · rw [ite_eq_left small,decide_eq_true_eq]
      by_cases tiny : i<n
      · exact iff_of_true (.inl ⟨tiny,rfl⟩) (.inl tiny)
      have cases : i=n ∨ i=n+1 ∨ i=n+2 ∨ i=n+3 ∨ i=n+4 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp
    rw [ite_eq_right small]
    have le : n≤i := by omega
    rw [or_iff_right (by omega : ¬(i<n ∧ true=true)),and_iff_right le,
      show i-n=i-(n+5)+5 by omega]
    change (record (n+2) k r)[i-(n+5)]?.getD false=true ↔ _
    rw [ih _ (by omega)]

theorem sameCells (u k : ℕ) (r : Bits) (i : ℤ) (lo : -(u:ℤ)≤i) (hi : i≤k) :
    stream.2 i=(view (init u (record 4 k r))).2 i := by
  cases i with
  | negSucc j =>
    simp only [stream,ite_eq_left (show Int.negSucc j<0 by omega)]
    change true=(one u [])[j]?.getD false
    exact ((read_rep true u j []).mpr (.inl ⟨by omega,rfl⟩)).symm
  | ofNat j =>
    rw [show Int.ofNat j=(j:ℤ) from rfl] at hi ⊢
    by_cases small : j<4
    · have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
      rcases cases with rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨v,rfl⟩ : ∃ v,j=v+4 := ⟨j-4,by omega⟩
    change (if (↑(v+4:ℕ):ℤ)<0 then true else if (↑(v+4:ℕ):ℤ)<4 then false
      else letter 4 (v+4-4)) = (record 4 k r)[v]?.getD false
    rw [ite_eq_right (show ¬(↑(v+4:ℕ):ℤ)<0 by omega),
      ite_eq_right (show ¬(↑(v+4:ℕ):ℤ)<4 by omega),Nat.add_sub_cancel]
    exact (prefixBit _ (by omega : v<k) r).symm

def update (x : Config 17) (a : Move 17) : Config 17 :=
  (a.2.2,fun i =>
    let j := i + (if a.2.1 then (1:ℤ) else -1)
    if j=0 then a.1 else x.2 j)

theorem stepView (x : Config 17) :
    step machine x=(act machine x.1 (x.2 0)).map (update x) := rfl

theorem locality {x y : Config 17} (hs : x.1=y.1)
    (eq : ∀ i : ℤ, -(t:ℤ)≤i → i≤t → x.2 i=y.2 i) :
    run machine x t=none ↔ run machine y t=none := by
  induction t generalizing x y with
  | zero => simp [run]
  | succ t ih =>
    rw [Nat.add_comm t 1,run_add,run_add machine y]
    change (step machine x).bind _=none ↔ (step machine y).bind _=none
    rw [stepView,stepView,hs,eq 0 (by omega) (by omega)]
    cases act machine y.1 (y.2 0) with
    | none => exact Iff.rfl
    | some a =>
      change run machine (update x a) t=none ↔ run machine (update y a) t=none
      apply ih (x:=update x a) (y:=update y a) rfl
      intro i lo hi
      dsimp only [update]
      split
      · rw [eq (i+1) (by omega) (by omega)]
      · rw [eq (i + -1) (by omega) (by omega)]

theorem same (r : Bits) (left : t≤u) (right : t≤k) :
    run machine stream t=none ↔ run machine (view (init u (record 4 k r))) t=none :=
  locality rfl (fun i lo hi => sameCells u k r i (by omega) (by omega))

theorem whenBad (h : FirstBad k) : EndAt machine stream (stamp k) := by
  let t := stamp k+1
  have dead := prefixEnd h t (record (4+2*(k+1)) t [])
  rw [←recordAdd] at dead
  have g := endIff.mp dead
  exact endIff.mpr
    ⟨fun low => g.1 ((same [] (show stamp k≤t by unfold t;omega)
      (show stamp k≤k+1+t by unfold t;omega)).mp low),
     (same [] (le_refl t) (show t≤k+1+t by omega)).mpr g.2⟩

theorem running (ok : Good 4 k) (le : t≤3+elapsed 4 k) :
    run machine stream t≠none := by
  intro dead
  have f := (same [] (le_refl t) (show t≤k+t by omega)).mp dead
  rw [recordAdd] at f
  exact prefixSafe ok t _ le f

theorem exactTime :
    EndAt machine stream t ↔ ∃ k, FirstBad k ∧ t=stamp k := by
  constructor
  · intro h
    classical
    have ex : ∃ k, ¬Has (4+2*k) := by
      by_contra! all
      have ok : Good 4 t := fun i _ => all i
      have := lower 4 t
      exact running ok (by omega : t+1≤3+elapsed 4 t) (endIff.mp h).2
    let k := Nat.find ex
    have bad : FirstBad k := ⟨fun i hi => by
      by_contra g
      exact Nat.find_min ex hi g, Nat.find_spec ex⟩
    exact ⟨k,bad,unique h (whenBad bad)⟩
  · rintro ⟨k,bad,rfl⟩
    exact whenBad bad

theorem haltIff :
    (∃ t, EndAt machine stream t) ↔ ∃ n, 4≤n ∧ n%2=0 ∧ ¬Has n := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨k,bad,_⟩ := exactTime.mp h
    exact ⟨_,by omega,by omega,bad.2⟩
  rintro ⟨n,lo,ev,bad⟩
  classical
  have ex : ∃ k, ¬Has (4+2*k) := ⟨(n-4)/2,by rwa [show 4+2*((n-4)/2)=n by omega]⟩
  exact ⟨_,whenBad (k:=Nat.find ex) ⟨fun i hi => by
    by_contra g
    exact Nat.find_min ex hi g,Nat.find_spec ex⟩⟩

theorem timed (h : EndAt machine stream t) :
    ∃ n, 4≤n ∧ n%2=0 ∧ ¬Has n ∧ n≤t := by
  obtain ⟨k,bad,rfl⟩ := exactTime.mp h
  have := lower 4 (k+1)
  exact ⟨4+2*k,by omega,by omega,bad.2,by unfold stamp;omega⟩

end TM17.Dense.Queue
#print axioms TM17.Dense.Queue.same
#print axioms TM17.Dense.Queue.exactTime
#print axioms TM17.Dense.Queue.haltIff
#print axioms TM17.Dense.Queue.timed
