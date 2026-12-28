import FlowPrefix62
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
namespace New18.Room.Flow62
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58 Flow59 Flow60
variable {i j k t u a b n m s p q : ℕ} {c d : ℤ}


lemma first_rise (z : Flow41.square t c=false)
    (one : Flow41.square (t+i) c=true) :
    ∃ n, t≤n ∧ n < t+i ∧ Rise c n := by
  induction i with
  | zero => rw [add_zero,z] at one; contradiction
  | succ i ih =>
    cases u : Flow41.square (t+i) c with
    | false => exact ⟨_,by omega,by omega,u,one⟩
    | true =>
      obtain ⟨n,h,y,u⟩ := ih u
      exact ⟨n,h,by omega,u⟩

lemma odd_after (h : Rise c t) : Flow41.square (t+6) c = Flow41.square (t+5) c := by
  have x := (rises h).1
  have a := turn t
  have b := turn (t+1)
  have d := turn (t+2)
  have e := turn (t+3)
  have f := turn (t+4)
  rw [show t+1+1=t+2 by omega] at b
  rw [show t+2+1=t+3 by omega] at d
  rw [show t+3+1=t+4 by omega] at e
  rw [show t+4+1=t+5 by omega] at f
  exact Blink46.stays (t:=t+5) (show pos (t+5)≠c by omega)

theorem choose (a : 1 ≤ i) (b : i≤4) (l : 5≤j) (r : j≤6)
    (z : Flow41.square t c=false) (one : Flow41.square (t+i) c=true)
    (off : Flow41.square (t+j) c=false) (last : Flow41.square (t+61) c=true) :
    Trigger c t := by
  obtain ⟨n,h,k,u⟩ := first_rise z one
  have short : n+4 < t+j := by
    by_contra! o
    rw [hold_four u _ (by omega) o] at off
    contradiction
  rcases eq_or_lt_of_le h with e|v
  · subst n
    refine ⟨u,?_,last⟩
    rcases l.eq_or_lt with e|v
    · rwa [←e] at off
    rwa [show j=6 by omega,odd_after u] at off
  have y : Burst c n := burst_iff.mpr ⟨u,by rw [show n+5=t+j by omega]; exact off⟩
  rw [silence y (by omega) (by omega)] at last
  contradiction

theorem agreeOn : Trigger c t ↔ ∀ i, i ≤ 61 → agrees c t i := by
  constructor
  · intro g i hi
    obtain ⟨a,b,d,e⟩ := word.mp g
    rw [agrees,sample_ok,target]
    rcases Nat.eq_zero_or_pos i with rfl|v
    · exact a
    by_cases h : i≤4
    · rw [decide_eq_true (by omega)]
      exact b _ (by omega) (by omega)
    rcases hi.eq_or_lt with rfl|f
    · exact e
    rw [decide_eq_false (by omega)]
    exact d _ (by omega) (by omega)
  intro w
  have b (i) (h : i≤61) : Flow41.square (t+i) c=target i := by rw [←sample_ok];exact w i h
  exact ⟨⟨b 0 (by decide),b 1 (by decide)⟩,b 5 (by decide),b 61 le_rfl⟩

end New18.Room.Flow62
#print axioms New18.Room.Flow62.choose
#print axioms New18.Room.Flow62.agreeOn
