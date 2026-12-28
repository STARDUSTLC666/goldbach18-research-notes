import FlowProof60
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow60
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58 Flow59
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}



def feed (s : ℕ) (b : Bool) : ℕ :=
  if b then
    if s=0 ∨ 5≤s ∧ s≤60 then 1
    else if s≤3 then s+1 else 61
  else if 4≤s ∧ s≤59 then s+1 else 0

/-- State 61 means no partial match. The other states indicate
the length already matched, minus one. -/
def reg (f : ℕ → Bool) : ℕ → ℕ
  | 0 => if f 0 then 61 else 0
  | n+1 => feed (reg f n) (f (n+1))

def hit (f : ℕ → Bool) (n : ℕ) := decide (reg f n=60) && f (n+1)
def wire (c : ℤ) := fun t => Flow41.square t c

variable (f : ℕ → Bool)

theorem bounded (n : ℕ) : reg f n ≤ 61 ∧ (reg f n=61 ∨ reg f n ≤ n) := by
  induction n with
  | zero => rw [reg];split <;> omega
  | succ n ih => rw [reg,feed];split_ifs <;> omega

lemma idle (n : ℕ) :
    (reg f n=0 ∨ 5≤reg f n ∧ reg f n≤60) ↔ f n=false := by
  cases n with
  | zero => rw [reg];cases f 0 <;> decide
  | succ n =>
    rw [reg,feed]
    cases f (n+1) <;> split_ifs <;> simp_all <;> omega

lemma onset (t : ℕ) : reg f (t+1)=1 ↔ f t=false ∧ f (t+1)=true := by
  rw [reg,feed,←idle f t]
  cases f (t+1) <;> split_ifs <;> simp_all; omega

lemma growth (h : 1≤a) (u : a<60) (s : ℕ) (b : Bool) :
    feed s b = a+1 ↔ s=a ∧ b=decide (a+1≤4) := by
  unfold feed
  cases b <;> by_cases e : a+1≤4 <;> split_ifs <;> simp_all <;> omega

theorem recognizes (t a : ℕ) (h : 1≤a) (u : a≤60) :
    reg f (t+a)=a ↔ f t=false ∧ ∀ j, 1≤j → j≤a → f (t+j)=decide (j≤4) := by
  induction a,h using Nat.le_induction with
  | base =>
    rw [onset]
    exact and_congr_right fun _ => ⟨fun y j l r => by rw [show j=1 by omega];exact y,
      fun v => v 1 le_rfl le_rfl⟩
  | succ a h ih =>
    rw [←Nat.add_assoc,reg,growth h (by omega),ih (by omega)]
    constructor
    · rintro ⟨⟨z,v⟩,d⟩
      refine ⟨z,fun j l b => ?_⟩
      rcases b.eq_or_lt with e|e
      · rw [e,←Nat.add_assoc];exact d
      exact v j l (by omega)
    rintro ⟨z,v⟩
    exact ⟨⟨z,fun j l r => v j l (by omega)⟩,by rw [Nat.add_assoc];exact v _ (by omega) le_rfl⟩

theorem correct (c : ℤ) (t : ℕ) :
    hit (wire c) (t+60)=true ↔ Trigger c t := by
  rw [hit,Bool.and_eq_true,decide_eq_true_eq,recognizes _ _ _ (by decide) le_rfl,word]
  unfold wire
  constructor
  · rintro ⟨⟨z,v⟩,y⟩
    refine ⟨z,?_,?_,y⟩
    · intro i a b
      have h := v (i-t) (by omega) (by omega)
      rwa [Nat.add_sub_of_le (by omega),decide_eq_true (by omega)] at h
    intro i a b
    have h := v (i-t) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (by omega),decide_eq_false (by omega)] at h
  rintro ⟨z,g,h,y⟩
  refine ⟨⟨z,?_⟩,y⟩
  intro j l r
  by_cases e : j≤4
  · rw [decide_eq_true e];exact g _ (by omega) (by omega)
  rw [decide_eq_false e];exact h _ (by omega) (by omega)

theorem uniform : FullNoRepeat ↔ ∀ c : ℤ, ∀ n, hit (wire c) n=false := by
  rw [forbidden]
  constructor
  · intro v c n
    apply (Bool.not_eq_true _).mp
    intro g
    have h := (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp g).1)
    have := (bounded (wire c) n).2
    rw [show n=n-60+60 by omega,correct] at g
    exact v c _ g
  intro h c t
  rw [←correct,h]
  decide
end New18.Room.Flow60

#print axioms New18.Room.Flow60.bounded
#print axioms New18.Room.Flow60.recognizes
#print axioms New18.Room.Flow60.correct
#print axioms New18.Room.Flow60.uniform
