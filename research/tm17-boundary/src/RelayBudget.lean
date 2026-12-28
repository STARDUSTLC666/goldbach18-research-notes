import RelayInfinite
/-! A halt at time t forces a small counterexample. The local comparison
uses the actual length of a finite input, including its five-bit stem. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Relay

def Bad (n : ℕ) : Prop :=
  4≤n ∧ Even n ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p+q≠n

theorem scheduleSize (n k : ℕ) : (more n k []).length=k*k+k*n+12*k := by
  induction k generalizing n with
  | zero => simp [more]
  | succ k ih =>
    rw [more]
    simp only [load,zero,zerosLen,List.length_cons,ih,Nat.mul_add,Nat.add_mul,
      Nat.one_mul,Nat.mul_one]
    omega

theorem sameBit {k j : ℕ} {i : ℤ} (le : k≤j)
    (bound : i≤((more 4 k []).length:ℤ)+5) :
    (finite k).2 i=(finite j).2 i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨r,eq⟩ := extend 4 k d
  cases i with
  | negSucc => rfl
  | ofNat i =>
    cases i with
    | zero => rfl
    | succ z =>
      change ((z+1:ℕ):ℤ)≤((more 4 k []).length:ℤ)+5 at bound
      let stem := [false,false,false,true,true]
      change (stem ++ more 4 k [])[z]?.getD false =
        (stem ++ more 4 (k+d) [])[z]?.getD false
      rw [eq,appendMore 4 k r,←List.append_assoc]
      have small : z<(stem ++ more 4 k []).length := by
        rw [List.length_append,show stem.length=5 from rfl]
        omega
      rw [List.getElem?_append_left small]

theorem withinInput {t k : ℕ} (bound : t≤k*k+16*k+5) :
    run machine stream t=none ↔ run machine (finite k) t=none := by
  apply locality (x:=stream) (y:=finite k) rfl
  intro i hi
  change (finite i.toNat).2 i=(finite k).2 i
  by_cases le : i.toNat≤k
  · exact initial (by omega) le
  · apply Eq.symm
    apply sameBit (by omega)
    rw [scheduleSize]
    omega

private theorem firstBad {j : ℕ} (h : ¬Has (4+2*j)) :
    ∃ k, ¬Has (4+2*k) ∧ ∀ i<k, Has (4+2*i) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases ok : ∀ i<j, Has (4+2*i)
    · exact ⟨j,h,ok⟩
    push Not at ok
    obtain ⟨i,lt,bad⟩ := ok
    exact ih i lt bad

theorem timedFirst {t : ℕ} (h : HaltAt stream t) :
    ∃ k, Bad (4+2*k) ∧ (∀ i<k, Has (4+2*i)) ∧ k*k+14*k≤t+10 ∧ k≤t := by
  obtain ⟨j,bad⟩ := streamIff.mp ⟨t,h⟩
  obtain ⟨k,w,past⟩ := firstBad bad
  have b : Bad (4+2*k) := ⟨by omega,⟨k+2,by omega⟩,
    fun p q hp hq eq => w ⟨p,q,hp,hq,eq⟩⟩
  refine ⟨k,b,past,?_⟩
  cases k with
  | zero => simp
  | succ k =>
    have lower : k*k+16*k+5≤t := by
      by_contra! lt
      have dead := (withinInput (k:=k) (t:=t+1) (by omega)).mp (haltDead h)
      have live : Live (finite k) :=
        safe (n:=4) (k:=k) (by decide) (fun i le => past i (by omega)) []
      exact live (t+1) dead
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    omega

theorem budget {t : ℕ} (h : HaltAt stream t) :
    ∃ n : ℕ, Bad n ∧ n≤2*t+4 := by
  obtain ⟨k,b,_,_,bound⟩ := timedFirst h
  exact ⟨4+2*k,b,by omega⟩

theorem haltBad : Halts stream ↔ ∃ n : ℕ, Bad n := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨n,b,_⟩ := budget h
    exact ⟨n,b⟩
  · rintro ⟨n,lo,⟨m,eq⟩,bad⟩
    apply streamIff.mpr
    refine ⟨m-2,?_⟩
    rintro ⟨p,q,hp,hq,sum⟩
    exact bad p q hp hq (by omega)

end TM17.Relay
#print axioms TM17.Relay.withinInput
#print axioms TM17.Relay.timedFirst
#print axioms TM17.Relay.budget
#print axioms TM17.Relay.haltBad
