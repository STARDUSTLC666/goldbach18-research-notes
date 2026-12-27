import SignalProbe42
/-! A matching sparse sample. The optimum applies to rejecting the direct
D word on all completions, with no reachability assumption on completions. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace New18.Room.Probe42
open Finset Fork41
variable {x y : FullConf} {k m j : ℕ}

def grid (k : ℕ) :=
  (range ((k+2)/3+1)).image (fun t => k+3-3*t)

def sample (k : ℕ) := insert (k+4) (insert (k+5) (grid k))

lemma size (k : ℕ) : (sample k).card≤(k+2)/3+3 := by
  have a : (grid k).card≤(k+2)/3+1 := by
    rw [grid]
    exact card_image_le.trans (le_of_eq (card_range _))
  exact (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ a)))

lemma picked (l : 0<j) (p : j≤k+3) (a : j%3=k%3) : j∈sample k := by
  have e : j ∈ grid k :=
    mem_image.mpr ⟨(k+3-j)/3,mem_range.mpr (by omega),by omega⟩
  exact mem_insert_of_mem (mem_insert_of_mem e)

lemma chosen (p : 0<m) (l : m≤k) :
    ∃ j∈sample k, j≤k+3 ∧ (j=m ∨ j=m+4 ∨ j=m+5) := by
  by_cases g : m%3=k%3
  · exact ⟨m,picked p (by omega) g,by omega,.inl rfl⟩
  by_cases e : (m+4)%3=k%3
  · exact ⟨m+4,picked (by omega) (by omega) e,by omega,.inr (.inl rfl)⟩
  exact ⟨m+5,picked (by omega) (by omega) (by omega),by omega,.inr (.inr rfl)⟩

lemma word_ones (a : Word y m) (e : j<m) : y.2 (-(j:ℤ))=true := by
  have b := a.2.1 (m-j) (by omega) (by omega)
  change y.2 (((m-j:ℕ):ℤ)-m)=true at b
  rw [show ((m-j:ℕ):ℤ)-m= -(j:ℤ) by omega] at b
  exact b

lemma cut (a : Word y m) :
    y.2 (-(m:ℤ))=false ∧ y.2 (-((m+1:ℕ):ℤ))=true ∧ y.2 (-((m+2:ℕ):ℤ))=true ∧
    y.2 (-((m+3:ℕ):ℤ))=true ∧ y.2 (-((m+4:ℕ):ℤ))=false ∧ y.2 (-((m+5:ℕ):ℤ))=false := by
  obtain ⟨_,a,b,c,d,e,f⟩ := a.2.2
  simp only [Landing] at a b c d e f
  rw [show 0-(m:ℤ)= -(m:ℤ) by omega] at a
  rw [show -1-(m:ℤ)= -((m+1:ℕ):ℤ) by omega] at b
  rw [show -2-(m:ℤ)= -((m+2:ℕ):ℤ) by omega] at c
  rw [show -3-(m:ℤ)= -((m+3:ℕ):ℤ) by omega] at d
  rw [show -4-(m:ℤ)= -((m+4:ℕ):ℤ) by omega] at e
  rw [show -5-(m:ℤ)= -((m+5:ℕ):ℤ) by omega] at f
  exact ⟨a,b,c,d,e,f⟩

theorem enough (h : corridor k x) : certificate x (sample k) := by
  intro y s m p a
  have r (j : ℕ) (u : j∈sample k) : y.2 (-(j:ℤ))=true ↔ j≤k+3 := by
    rw [s.2.2 j u,h.2]
  obtain ⟨z,b,c,d,e,f⟩ := cut a
  by_cases l : m≤k
  · obtain ⟨j,u,g,v⟩ := chosen p l
    have q := (r _ u).mpr g
    rcases v with rfl|rfl|rfl
    · exact Bool.false_ne_true (z.symm.trans q)
    · exact Bool.false_ne_true (e.symm.trans q)
    exact Bool.false_ne_true (f.symm.trans q)
  have i : y.2 (-((k+4:ℕ):ℤ))≠true := fun v =>
    (by have := (r _ (mem_insert_self _ _)).mp v;omega)
  have g : m≤k+4 := le_of_not_gt (fun v => i (word_ones a v))
  rcases (show m+3=k+4 ∨ m+2=k+4 ∨ m+1=k+4 ∨ m=k+4 by omega) with v|v|v|v
  · rw [v] at d;exact i d
  · rw [v] at c;exact i c
  · rw [v] at b;exact i b
  rw [v] at b
  have := (r (k+5) (mem_insert_of_mem (mem_insert_self _ _))).mp b
  omega

theorem exact_budget (h : corridor k x) (p : 8≤k) :
    certificate x (sample k) ∧ (sample k).card=(k+2)/3+3 ∧
      ∀ S, certificate x S → (sample k).card ≤ S.card := by
  have a := enough h
  exact ⟨a,le_antisymm (size k) (necessity h p a).2,
    fun S b => (size k).trans (necessity h p b).2⟩
end New18.Room.Probe42
#print axioms New18.Room.Probe42.enough
#print axioms New18.Room.Probe42.exact_budget
