import MapRules
/-! Physical semantics. Heads use absolute integer coordinates (origin zero).
All cells, including unseen cells, may initially be arbitrary. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
namespace QuickMap
open ZeroStart QuickStream
variable {σ : Type}

def pos (i : ℕ) : Int := (place i:Int)-24
def rd (i : ℕ) : Bool := read0 i == 1
def ink (i : ℕ) : Bool := ink0 i == 1
def state (i : ℕ) := label (role i)
def cmd (q : Fin 16) (b : Bool) := table q b

theorem position : pos 0=0 ∧ state 0=0 ∧
    ∀ i : Fin 186, pos (i.val+1) = pos i.val + (if direction i.val then 1 else -1) ∧
      cmd (state i.val) (rd i.val) = (ink i.val,direction i.val,state (i.val+1)) :=
  by decide +kernel

/-- Fresh reads have indices 186+i. All other reads name the last write. -/
def history (i : ℕ) :=
  let j := prev i
  ((j=186+i ∧ rd i=false) ∨ (j < i ∧ pos j=pos i ∧ rd i=ink j)) ∧
    ∀ k : Fin i, pos k.val=pos i → k.val≤prev i ∧ prev i < i

instance (i : ℕ) : Decidable (history i) := by unfold history;infer_instance

theorem historyOK : ∀ i : Fin 186, history i.val := by decide +kernel

structure Walk (p : Rules σ) (f : Fin 16 → σ) where
  tape : ℕ → Int → Bool
  written : ℕ → Bool
  action : ∀ i, i<186 → p (f (state i)) (tape i (pos i)) =
      some (written i,direction i,f (state (i+1)))
  update : ∀ i, i<186 → ∀ x, tape (i+1) x=if x=pos i then written i else tape i x

variable {p : Rules σ} {f : Fin 16 → σ} (u : Walk p f)
def bit (i : ℕ) := if i<186 then u.written i else u.tape (i-186) (pos (i-186))

theorem lookup (i : ℕ) (h : i<186) : bit u (prev i)=u.tape i (pos i) := by
  obtain ⟨a,b⟩ := historyOK ⟨i,h⟩
  change ∀ k : Fin i, pos k.val=pos i → k.val≤prev i ∧ prev i < i at b
  change (prev i=186+i ∧ _) ∨ (prev i < i ∧ pos (prev i)=pos i ∧ _) at a
  rcases a with ⟨e,_⟩|⟨lt,e,_⟩
  · rw [e,bit,ite_eq_right (by omega : ¬186+i<186),Nat.add_sub_cancel_left]
  rw [bit,ite_eq_left (by omega : prev i<186)]
  suffices ∀ j, prev i < j → j ≤ i → u.written (prev i) = u.tape j (pos i) from this i lt le_rfl
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro lo hi
    rw [u.update j (by omega)]
    by_cases a : j=prev i
    · subst j;rw [e,ite_eq_left rfl]
    have ne : pos i≠pos j := fun bad =>
      (by have := (b ⟨j,by omega⟩ bad.symm).1; change j≤prev i at this;omega)
    rw [ite_eq_right ne]
    exact ih (by omega) (by omega)

def abstractCase : Case :=
  ⟨σ,p,f,bit u,fun i h => by
    rw [lookup u i h]
    simpa only [state,bit,ite_eq_left h] using u.action i h⟩

def source : Rules (Fin 16) := fun q b => some (cmd q b)

def referenceTape : ℕ → Int → Bool
  | 0,_ => false
  | i+1,x => if x=pos i then ink i else referenceTape i x

theorem readRef (i : ℕ) (h : i<186) : referenceTape i (pos i)=rd i := by
  obtain ⟨a,b⟩ := historyOK ⟨i,h⟩
  change ∀ k : Fin i, pos k.val=pos i → k.val≤prev i ∧ prev i < i at b
  change (prev i=186+i ∧ rd i=false) ∨ (prev i < i ∧ pos (prev i)=pos i ∧ rd i=ink (prev i)) at a
  suffices ∀ j, (prev i < j ∨ i≤prev i) → j ≤ i → referenceTape j (pos i)=rd i from
    this i (by omega) le_rfl
  intro j
  induction j with
  | zero =>
    intro g _
    rcases a with v|v
    · exact v.2.symm
    omega
  | succ j ih =>
    intro lo hi
    rw [referenceTape]
    by_cases e : pos i=pos j
    · have z := b ⟨j,by omega⟩ e.symm
      change j≤prev i ∧ prev i < i at z
      rw [ite_eq_left e,show j=prev i by omega]
      rcases a with v|v
      · omega
      exact v.2.2.symm
    rw [ite_eq_right e]
    apply ih _ (by omega)
    rcases a with v|⟨_,w,_⟩
    · omega
    have no : j≠prev i := fun d => e (by rw [d,w])
    omega

def reference : Walk source id where
  tape := referenceTape
  written := ink
  action i h := by
    simp only [source,id_eq,readRef i h]
    exact congrArg some (position.2.2 ⟨i,h⟩).2
  update _ _ _ := rfl

end QuickMap
#print axioms QuickMap.position
#print axioms QuickMap.abstractCase
#print axioms QuickMap.reference
