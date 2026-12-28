import FlowGap60
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow60
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58 Flow59
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}



lemma two_table (s : State) (b : Bool) :
    (action s false).1=true →
    (action (afterBit (afterBit s false) b) true).1=false →
    driftBit s false + driftBit (afterBit s false) b ≠ 0 := by
  cases s <;> cases b <;> decide +kernel

lemma turn (t : ℕ) : pos (t+1)=pos t+1 ∨ pos (t+1)=pos t-1 := by
  rw [Blink46.move];split <;> omega

theorem hold_four (g : Rise c t) : ∀ i, t < i → i ≤ t+4 → Flow41.square i c=true := by
  obtain ⟨p,u,z⟩ := rises g
  have a := turn t
  have b := turn (t+1)
  have h := turn (t+2)
  rw [show t+1+1=t+2 by omega] at b
  rw [show t+2+1=t+3 by omega] at h
  have r : Flow41.square (t+2) c=true :=
    (Blink46.stays (t:=t+1) (show pos (t+1)≠c by omega)).trans g.2
  have s : Flow41.square (t+3) c=true := by
    by_contra! v
    obtain ⟨q,_,w⟩ := Blink46.falls
      (show Blink46.Drop c (t+2) from ⟨r,(Bool.not_eq_true _).mp v⟩)
    have m := two_table (mark t).1 (mark (t+1)).2
    have e : afterBit (mark t).1 false=(mark (t+1)).1 := by rw [←u]; exact (Blink46.state _).symm
    have f : afterBit (mark (t+1)).1 (mark (t+1)).2=(mark (t+2)).1 := (Blink46.state _).symm
    rw [e,f] at m
    rw [moves (t+1),moves t,u] at q
    exact m z w (by omega)
  have x : Flow41.square (t+4) c=true :=
    (Blink46.stays (t:=t+3) (show pos (t+3)≠c by omega)).trans s
  intro i l y
  have d : i=t+1 ∨ i=t+2 ∨ i=t+3 ∨ i=t+4 := by omega
  rcases d with rfl|rfl|rfl|rfl
  · exact g.2
  · exact r
  · exact s
  exact x

lemma burst_iff : Burst c t ↔ Rise c t ∧ Flow41.square (t+5) c=false :=
  ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hold_four h.1 _ (by omega) le_rfl,h.2⟩⟩

/-- Every 011110 on the original blank run is followed by silence
through sample 60. No earlier history is required. -/
theorem silence (g : Burst c t) (a : t+5 ≤ i) (b : i ≤ t+60) :
    Flow41.square i c=false := by
  obtain ⟨k,p,q,e,v,_,l,r⟩ := locate g
  induction i,a using Nat.le_induction with
  | base => exact g.2.2
  | succ i a ih =>
    by_contra! h
    have w : Rise ((k:ℤ)-1) i := by
      rw [show (k:ℤ)-1=c by omega]
      exact ⟨ih (by omega),(Bool.not_eq_false _).mp h⟩
    have := (gap v l r a w).1
    omega

def Trigger (c : ℤ) (t : ℕ) := Rise c t ∧ Flow41.square (t+5) c=false ∧
  Flow41.square (t+61) c=true

/-- Four isolated samples and an exact length 62 factor are equivalent. -/
theorem word : Trigger c t ↔
    Flow41.square t c=false ∧
    (∀ i, t < i → i ≤ t+4 → Flow41.square i c=true) ∧
    (∀ i, t+5 ≤ i → i ≤ t+60 → Flow41.square i c=false) ∧
    Flow41.square (t+61) c=true := by
  constructor
  · rintro ⟨v,w,u⟩
    exact ⟨v.1,hold_four v,fun _ => silence (burst_iff.mpr ⟨v,w⟩),u⟩
  rintro ⟨y,v,w,u⟩
  exact ⟨⟨y,v _ (by omega) (by omega)⟩,w _ le_rfl (by omega),u⟩

theorem identifies (g : Trigger c t) :
    ∃ k q : ℕ, c+1=k ∧ Reached (t+5) (pair 4 q) k ∧ 4+q=2*k+4 ∧ 2≤q := by
  have z := burst_iff.mpr ⟨g.1,g.2.1⟩
  obtain ⟨k,p,q,e,v,a,l,r⟩ := locate z
  have w : Rise ((k:ℤ)-1) (t+60) := by
    rw [show (k:ℤ)-1=c by omega]
    exact ⟨silence z (by omega) le_rfl,g.2.2⟩
  have h := (gap v l r (by omega) w).2 (by omega)
  subst p
  exact ⟨k,q,e,v,a,r⟩
end New18.Room.Flow60

#print axioms New18.Room.Flow60.hold_four
#print axioms New18.Room.Flow60.silence
#print axioms New18.Room.Flow60.word
#print axioms New18.Room.Flow60.identifies
