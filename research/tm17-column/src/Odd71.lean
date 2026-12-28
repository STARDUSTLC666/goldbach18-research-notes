import Gate71
/-! Minimal unary state counts on odd left inputs. The unary tester
need not be the entire machine. Its transition and output may depend
on the (fixed) right input. Adapted from R65 Unary65 and Tight65. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
namespace TM17.Column

def oddAt (i : ℕ) := 2*i+3
def Unary (r N : ℕ) (D : ℕ → Prop) :=
  ∃ (s : ℕ → Fin r) (next : Fin r → Fin r) (out : Fin r → Prop),
    (∀ i, i < N → s (i+1) = next (s i)) ∧ (∀ i, i ≤ N → (D i ↔ out (s i)))

def Separate (w N : ℕ) :=
  ∀ i j : Fin w, i.val < j.val →
    ∃ t ∈ List.range (N+1), j.val+t ≤ N ∧
      ¬ ((oddAt (i.val+t)).Prime ↔ (oddAt (j.val+t)).Prime)

instance (w N : ℕ) : Decidable (Separate w N) := by unfold Separate; infer_instance

variable {r w N i j t : ℕ} {D : ℕ → Prop}

lemma carry {s : ℕ → Fin r} {next : Fin r → Fin r}
    (step : ∀ a, a<N → s (a+1) = next (s a))
    (le : i ≤ j) (bound : j+t ≤ N) (e : s i = s j) :
    s (i+t) = s (j+t) := by
  induction t with
  | zero => exact e
  | succ t ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc,step _ (by omega),step (j+t) (by omega),ih (by omega)]

theorem need (a : Unary r N D) (spec : ∀ n, n ≤ N → (D n ↔ (oddAt n).Prime))
    (sep : Separate w N) : w ≤ r := by
  obtain ⟨s,next,out,step,read⟩ := a
  have ne (i j : Fin w) (lt : i.val < j.val) : s i.val ≠ s j.val := by
    intro eq
    obtain ⟨t,_,hi,bad⟩ := sep i j lt
    have same := carry step lt.le hi eq
    apply bad
    rw [←spec _ (by omega),←spec (j.val+t) hi,
      read _ (by omega),read _ hi,same]
  have inj : Function.Injective (fun i : Fin w => s i.val) := by
    intro i j h
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact (ne i j l h).elim
    · exact Fin.ext l
    exact (ne j i l h.symm).elim
  simpa using Fintype.card_le_of_injective _ inj

theorem sep53 : Separate 17 25 := by decide +kernel
theorem sep55 : Separate 22 26 := by decide +kernel

def oddPrime : ℕ → Prop := fun i => (oddAt i).Prime

/-- orbit with a prefix and a loop -/
def nxt {r : ℕ} (t : Fin r) (i : Fin r) :=
  if h : i.val+1 < r then (⟨i.val+1,h⟩ : Fin r) else t

def OrbitOK (r N : ℕ) (t : Fin r) (zero : Fin r) :=
  ∀ i : Fin (N+1), (oddAt i.val).Prime ↔
    (oddAt (((nxt t)^[i.val] zero).val)).Prime

instance (r N : ℕ) (t zero : Fin r) : Decidable (OrbitOK r N t zero) := by
  unfold OrbitOK;infer_instance

theorem enough (t zero : Fin r) (ok : OrbitOK r N t zero) : Unary r N oddPrime := by
  refine ⟨fun i => (nxt t)^[i] zero, nxt t, fun i => oddPrime i.val, ?_, ?_⟩
  · intro i _
    exact Function.iterate_succ_apply' _ _ _
  exact fun i le => ok ⟨i,by omega⟩

theorem exact53 : IsLeast {r | Unary r 25 oddPrime} 17 :=
  ⟨enough 5 0 (by decide +kernel),fun _ h => need h (fun _ _ => Iff.rfl) sep53⟩

theorem exact55 : IsLeast {r | Unary r 26 oddPrime} 22 :=
  ⟨enough 14 0 (by decide +kernel),fun _ h => need h (fun _ _ => Iff.rfl) sep55⟩

end TM17.Column
#print axioms TM17.Column.need
#print axioms TM17.Column.exact53
#print axioms TM17.Column.exact55
