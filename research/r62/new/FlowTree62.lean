import FlowCover62
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
namespace New18.Room.Flow62
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58 Flow59 Flow60
variable {i j k t u a b n m s p q : ℕ} {c d : ℤ}


open Finset
inductive Tree
  | out (b : Bool)
  | test (i : Fin 62) (l r : Tree)

def answer (f : ℕ → Bool) : Tree → Bool
  | .out b => b
  | .test i l r => if f i then answer f r else answer f l

def queries (f : ℕ → Bool) : Tree → Finset ℕ
  | .out _ => ∅
  | .test i l r => insert i.val (if f i then queries f r else queries f l)

lemma within (f : ℕ → Bool) (T : Tree) : queries f T ⊆ range 62 := by
  induction T with
  | out b => simp [queries]
  | test i l r a b =>
    rw [queries,insert_subset_iff]
    refine ⟨mem_range.mpr i.isLt,?_⟩
    split <;> assumption

lemma follows (f g : ℕ → Bool) (T : Tree)
    (h : ∀ i ∈ queries f T, g i=f i) : answer g T=answer f T := by
  induction T with
  | out b => rfl
  | test i l r a b =>
    rw [queries] at h
    rw [answer,answer,h i.val (mem_insert_self _ _)]
    split <;> rename_i e
    · rw [ite_eq_left e] at h
      exact b (fun _ x => h _ (mem_insert_of_mem x))
    rw [ite_eq_right e] at h
    exact a (fun _ x => h _ (mem_insert_of_mem x))

/-- Accept the reference word, rejecting all false alarms on the actual tape. -/
def Valid (T : Tree) :=
  answer target T=true ∧ ∀ c t, answer (fun i => sample c (t+i)) T=true → Trigger c t

lemma certificate {T : Tree} (h : Valid T) : Sufficient (queries target T) := by
  intro c t z
  exact h.2 c t ((follows target _ T z).trans h.1)

theorem adaptive {T : Tree} (h : Valid T) :
    0 ∈ queries target T ∧ 61 ∈ queries target T ∧ 4≤(queries target T).card :=
  lower (certificate h) (within _ _)

theorem adaptiveFour {T : Tree} (h : Valid T) (m : (queries target T).card≤4) :
    ∃ i j, 1 ≤ i ∧ i≤4 ∧ 5≤j ∧ j≤6 ∧ queries target T={0,i,j,61} :=
  (optimal (within _ _) m).mp (certificate h)

end New18.Room.Flow62
#print axioms New18.Room.Flow62.follows
#print axioms New18.Room.Flow62.adaptive
#print axioms New18.Room.Flow62.adaptiveFour
