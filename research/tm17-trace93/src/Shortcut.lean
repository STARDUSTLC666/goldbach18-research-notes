import Tape68
/-! Analysis of the 17-state "alt" table in cyanseek's discussion
comment 20861599, #15484, goldbach-proofs. The invariant and its proof
are independent of the prefix length. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7200
namespace TM17.Shortcut

def table : Machine 17
  | 0 => (some (true,true,6),some (true,true,0))
  | 1 => (some (false,false,15),some (true,false,1))
  | 2 => (some (true,false,2),some (true,false,7))
  | 3 => (some (true,false,4),some (true,true,8))
  | 4 => (some (true,true,3),some (true,false,16))
  | 5 => (some (true,false,1),some (true,true,9))
  | 6 => (some (false,true,4),some (true,true,13))
  | 7 => (some (false,true,0),some (true,true,11))
  | 8 => (some (false,false,14),some (true,true,12))
  | 9 => (some (true,false,12),some (false,true,9))
  | 10 => (some (true,false,8),some (false,true,10))
  | 11 => (some (true,true,10),some (false,true,11))
  | 12 => (some (false,false,8),some (false,true,12))
  | 13 => (some (false,true,12),some (false,true,13))
  | 14 => (some (true,false,14),some (false,false,2))
  | 15 => (some (false,true,15),some (true,true,5))
  | _ => (some (false,false,1),none)

/-- E always has a zero at −1, D has a zero at −2, and Q scans zero.
These are relative coordinates. No hypothesis on the starting tape is needed. -/
def Safe (c : Config 17) :=
  (c.1=4 → c.2 (-1)=false) ∧ (c.1=3 → c.2 (-2)=false) ∧ (c.1=16 → c.2 0=false)

def Law (s : Fin 17) (u : Option (Move 17)) : Prop :=
  match u with
  | none => False
  | some (v,d,r) =>
    (r=4 → (d=true ∧ v=false) ∨ (d=false ∧ s=3)) ∧
    (r=3 → d=true ∧ s=4) ∧ (r=16 → d=false ∧ s=4)

instance instLaw (s : Fin 17) (u : Option (Move 17)) : Decidable (Law s u) := by
  rcases u with _|⟨v,d,r⟩ <;> unfold Law <;> dsimp only <;> infer_instance

def Guard (m : Machine 17) := ∀ s b, (s=16 → b=false) → Law s (act m s b)

theorem guarded : Guard table := by unfold Guard; decide +kernel

variable {m : Machine 17} {c : Config 17}

theorem nextSafe (g : Guard m) (h : Safe c) :
    ∃ y, step m c=some y ∧ Safe y := by
  obtain ⟨s,w⟩ := c
  change (s=4 → w (-1)=false) ∧ (s=3 → w (-2)=false) ∧ (s=16 → w 0=false) at h
  have a := g s (w 0) h.2.2
  unfold Law at a
  unfold step
  change ∃ y, Option.map _ (act m s (w 0))=some y ∧ Safe y
  cases e : act m s (w 0) with
  | none => rw [e] at a; contradiction
  | some u =>
    obtain ⟨v,d,r⟩ := u
    rw [e] at a
    dsimp only at a
    refine ⟨_,rfl,?_,?_,?_⟩
    · intro k
      rcases a.1 k with ⟨rfl,rfl⟩|⟨rfl,e3⟩
      · rfl
      · exact h.2.1 e3
    · intro k
      obtain ⟨rfl,e4⟩ := a.2.1 k
      exact h.1 e4
    · intro k
      obtain ⟨rfl,e4⟩ := a.2.2 k
      exact h.1 e4

theorem always (g : Guard m) (h : Safe c) (t : ℕ) :
    ∃ y, run m c t=some y ∧ Safe y := by
  induction t with
  | zero => exact ⟨c,rfl,h⟩
  | succ t ih =>
    obtain ⟨y,r,a⟩ := ih
    obtain ⟨z,e,f⟩ := nextSafe g a
    refine ⟨z,?_,f⟩
    change (run m c t).bind (step m) = _
    rw [r,Option.bind_some,e]

def haltAt (m : Machine 17) (c : Config 17) (t : ℕ) :=
  ∃ y, run m c t=some y ∧ step m y=none

theorem never (g : Guard m) (h : Safe c) (t : ℕ) : ¬haltAt m c t := by
  rintro ⟨y,r,e⟩
  obtain ⟨z,r',f⟩ := always g h t
  rw [r] at r'
  cases r'
  obtain ⟨u,ea,_⟩ := nextSafe g f
  rw [e] at ea
  contradiction

theorem anyTape (w : ℤ → Bool) (t : ℕ) : ¬haltAt table (0,w) t :=
  never guarded (by simp [Safe]) t

theorem blankSafe (s : Fin 17) (t : ℕ) : ¬haltAt table (blank s) t :=
  never guarded ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩ t

end TM17.Shortcut
#print axioms TM17.Shortcut.anyTape
#print axioms TM17.Shortcut.blankSafe
