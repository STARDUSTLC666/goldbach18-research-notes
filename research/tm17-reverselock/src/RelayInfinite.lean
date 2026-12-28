import RelayBatch
/-! A single computable infinite input. It contains just the successive
even integers in unary blocks, not primality information. No initialization
of this infinite tape from a blank tape is asserted. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Relay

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

theorem zerosAppend (n : ℕ) (u v : Bits) :
    rep false n (u++v)=rep false n u ++ v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,rep,ih];rfl

theorem zerosLen (n : ℕ) (u : Bits) :
    (rep false n u).length = n+u.length := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep,List.length_cons,ih];omega

theorem appendMore (n k : ℕ) (r : Bits) : more n k r = more n k [] ++ r := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [more,more,ih]
    simp only [load,zero,rep,List.cons_append]
    exact congrArg (fun xs : Bits =>
      false::false::false::true::false::true::false::false::xs)
      (zerosAppend n (true::false::false::true::true::more (n+2) k []) r)

theorem lengthMore (n k : ℕ) : k≤(more n k []).length := by
  induction k generalizing n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have bound := ih (n+2)
    rw [more]
    simp only [load,zero,rep,List.length_cons,zerosLen]
    omega

theorem extend (n a b : ℕ) : ∃ r, more n (a+b) [] = more n a r := by
  induction a generalizing n with
  | zero => exact ⟨more n (0+b) [],rfl⟩
  | succ a ih =>
    obtain ⟨r,g⟩ := ih (n+2)
    exact ⟨r,by rw [Nat.succ_add,more,more,g]⟩

def finite (k : ℕ) := view (block 4 k [] [])

theorem initial {i : ℤ} {j k : ℕ} (hi : i≤(j:ℤ)) (le : j≤k) :
    (finite j).2 i=(finite k).2 i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨r,eq⟩ := extend 4 j d
  cases i with
  | negSucc => rfl
  | ofNat i =>
    cases i with
    | zero => rfl
    | succ z =>
      change ((z+1:ℕ):ℤ)≤(j:ℤ) at hi
      let stem := [false,false,false,true,true]
      change (stem ++ more 4 j [])[z]?.getD false =
        (stem ++ more 4 (j+d) [])[z]?.getD false
      rw [eq,appendMore 4 j r,←List.append_assoc]
      have small : z < (stem ++ more 4 j []).length := by
        rw [List.length_append]
        have := lengthMore 4 j
        omega
      rw [List.getElem?_append_left small]

/-- At coordinate i it suffices to produce the finite list ending at
4 + 2 max(i,0). A computable but nonblank initial configuration. -/
def stream : Config 17 := (1,fun i => (finite i.toNat).2 i)

theorem agrees {t k : ℕ} (le : t≤k) :
    run machine stream t=none ↔ run machine (finite k) t=none := by
  apply locality (x:=stream) (y:=finite k) rfl
  intro i hi
  exact initial (j:=i.toNat) (by omega) (by omega)

theorem moreAfter (n k w : ℕ) :
    ∃ r, more n (k+(w+1)) [] = more n k (false::false::false::true::r) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.zero_add,more]
    exact ⟨false::true::zero (n+2) (true::false::false::true::true::more (n+2) w []),rfl⟩
  | succ k ih =>
    obtain ⟨r,h⟩ := ih (n+2)
    exact ⟨r,by rw [Nat.succ_add,more,more,h]⟩

theorem unboundedSupport (k : ℕ) : ∃ j : ℕ, k<j ∧ stream.2 (j:ℤ)=true := by
  let m := (more 4 k []).length
  let d := m+8
  have lower : k≤m := lengthMore _ _
  refine ⟨d+1,by dsimp [d];omega,?_⟩
  have eq : stream.2 ((d+1:ℕ):ℤ)=(finite (k+(d+1))).2 ((d+1:ℕ):ℤ) :=
    initial (i:=((d+1:ℕ):ℤ)) (k:=k+(d+1)) (j:=((d+1:ℕ):ℤ).toNat) (by omega) (by omega)
  rw [eq]
  obtain ⟨r,hr⟩ := moreAfter 4 k d
  let stem := [false,false,false,true,true]
  change (stem ++ more 4 (k+(d+1)) [])[d]?.getD false=true
  rw [hr,appendMore,←List.append_assoc]
  have len : (stem ++ more 4 k []).length = m+5 := by
    rw [List.length_append]
    change 5+m=m+5
    omega
  rw [List.getElem?_append_right (by rw [len];unfold d;omega),len,show d-(m+5)=3 by unfold d;omega]
  rfl

def AllEven : Prop := ∀ j : ℕ, Has (4+2*j)

theorem liveStream : Live stream ↔ AllEven := by
  constructor
  · intro alive j
    by_contra bad
    have fails : ∃ i≤j, ¬Has (4+2*i) := ⟨j,le_rfl,bad⟩
    obtain ⟨t,hit⟩ := unsafeBlock (by decide : 4≤4) fails []
    obtain ⟨r,eq⟩ := extend 4 j (t+1)
    have same : finite (j+(t+1))=view (block 4 j [] r) := by
      unfold finite block
      rw [eq]
    apply alive (t+1)
    apply (agrees (show t+1≤j+(t+1) by omega)).mpr
    rw [same]
    exact haltDead (hit r)
  · intro good t dead
    exact safe (by decide : 4≤4) (k:=t) (fun i _ => good i) [] t ((agrees le_rfl).mp dead)

theorem streamIff : Halts stream ↔ ∃ j : ℕ, ¬Has (4+2*j) := by
  constructor
  · intro halted
    by_contra! good
    exact notHalt (liveStream.mpr good) halted
  · rintro ⟨j,bad⟩
    by_contra no
    have well : Live stream := fun _ h => no (deadHalts h)
    exact bad (liveStream.mp well j)

theorem evenIff :
    Live stream ↔ ∀ n : ℕ, 4≤n → Even n → Has n := by
  rw [liveStream]
  constructor
  · rintro h n bound ⟨m,e⟩
    rw [show n=4+2*(m-2) by omega]
    exact h _
  · intro h j
    exact h _ (by omega) ⟨j+2,by omega⟩

end TM17.Relay
#print axioms TM17.Relay.locality
#print axioms TM17.Relay.liveStream
#print axioms TM17.Relay.streamIff
#print axioms TM17.Relay.evenIff
#print axioms TM17.Relay.unboundedSupport
