import PowersRealize58
/-! One fixed endomorphism, all start states, arbitrary observation.
The budget certificate works for arbitrary labels and input domains. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Goldbach18.Powers58
open Finset Function
variable {k : ℕ} {D P : ℕ → Prop} {S : Finset ℕ}

def Classify (k : ℕ) (D P : ℕ → Prop) : Prop :=
  ∃ (f : Fin k → Fin k) (read : (Fin k → Fin k) → Bool),
    ∀ i, D i → (read (f^[i]) = true ↔ P i)

def Separates (k : ℕ) (S : Finset ℕ) (D P : ℕ → Prop) : Prop :=
  ∀ i j, D i → D j → linked k S i j → (P i ↔ P j)

theorem criterion (hk : 0 < k) :
    Classify k D P ↔ ∃ S, fits k S ∧ Separates k S D P := by
  classical
  constructor
  · rintro ⟨f,read,ok⟩
    obtain ⟨h,t⟩ := necessary hk f
    refine ⟨_,h,?_⟩
    intro i j hi hj e
    rw [← ok i hi,← ok j hj,t i j e]
  rintro ⟨S,h,ok⟩
  obtain ⟨f,a⟩ := realize h
  let accept (g : Fin k → Fin k) : Prop := ∃ i, D i ∧ P i ∧ f^[i] = g
  refine ⟨f,fun g => decide (accept g),?_⟩
  intro n dn
  rw [decide_eq_true_eq]
  refine ⟨?_,fun p => ⟨n,dn,p,rfl⟩⟩
  rintro ⟨i,di,pi,e⟩
  exact (ok i n di dn (a i n e)).mp pi

theorem more {l : ℕ} (h : Classify k D P) (hk : 0 < k) (le : k ≤ l) :
    Classify l D P := by
  obtain ⟨S,⟨ne,pos,u⟩,ok⟩ := (criterion hk).mp h
  refine (criterion (hk.trans_le le)).mpr ⟨S,⟨ne,pos,u.trans le⟩,?_⟩
  intro i j a b e
  apply ok i j a b
  rcases e with r|⟨x,y,v⟩
  · exact Or.inl r
  exact Or.inr ⟨by omega,by omega,v⟩

/-- Enumerate only distinct positive summands with affordable sum. -/
def parts : ℕ → ℕ → List (Finset ℕ)
  | 0, _ => [∅]
  | n+1, k => parts n k ++
    if n+1 ≤ k then (parts n (k-(n+1))).map (insert (n+1)) else []

theorem listed {n : ℕ} (sub : S ⊆ Icc 1 n) (h : cost S ≤ k) : S ∈ parts n k := by
  induction n generalizing S k with
  | zero =>
    have : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have := mem_Icc.mp (sub hi)
      omega
    simp [this,parts]
  | succ n ih =>
    rw [parts,List.mem_append]
    by_cases e : n+1 ∈ S
    · right
      have sc : cost (S.erase (n+1)) + (n+1) = cost S :=
        sum_erase_add _ (fun i => i) e
      rw [ite_eq_left (show n+1 ≤ k by omega)]
      apply List.mem_map.mpr
      refine ⟨S.erase (n+1), ih ?_ (by omega), insert_erase e⟩
      intro i hi
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      have := mem_Icc.mp (sub mem)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    left
    refine ih ?_ h
    intro i hi
    have a := mem_Icc.mp (sub hi)
    have ne : i ≠ n+1 := by rintro rfl;contradiction
    exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem full_list (h : fits k S) : S ∈ parts k k := by
  apply listed _ h.2.2
  intro p hp
  have l := show p ≤ cost S from single_le_sum (f:=fun n => n) (fun _ _ => Nat.zero_le _) hp
  exact mem_Icc.mpr ⟨h.2.1 p hp,l.trans h.2.2⟩

end Goldbach18.Powers58
#print axioms Goldbach18.Powers58.criterion
#print axioms Goldbach18.Powers58.full_list
