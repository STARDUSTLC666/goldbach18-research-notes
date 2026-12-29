import CutCheck
/-! The maximal feasible coordinate controls all the smaller choices. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Cut.Jump

def largest (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => if isPrime (b+1) && isPrime (n-(b+1)) then b+1 else largest n b

theorem largest_spec (n b : ℕ) :
    largest n b ≤ b ∧ (largest n b ≠ 0 → Valid n (largest n b)) ∧
    ∀ q, q ≤ b → Valid n q → q ≤ largest n b := by
  induction b with
  | zero =>
    rw [largest]
    exact ⟨le_rfl,fun h => (h rfl).elim,fun _ h _ => h⟩
  | succ b ih =>
    rw [largest]
    split
    · rename_i yes
      rw [Bool.and_eq_true,prime_spec,prime_spec] at yes
      exact ⟨le_rfl,fun _ => yes,fun _ h _ => h⟩
    rename_i no
    rw [Bool.and_eq_true,prime_spec,prime_spec] at no
    refine ⟨by omega,ih.2.1,?_⟩
    intro q le ok
    have ne : q ≠ b+1 := fun e => no (e ▸ ok : Valid n (b+1))
    exact ih.2.2 q (by omega) ok

def best (n c : ℕ) : ℕ → ℕ
  | 0 => largest n n
  | i+1 =>
    let prev := best n c i
    if prev=0 then 0 else largest (n+2*(i+1)) (prev+c)

def Feasible (n c i : ℕ) := ∃ q, Rows n i q ∧ Bounded c i q

variable {n c i : ℕ} {q : ℕ → ℕ}

theorem dominates (v : Rows n i q) (b : Bounded c i q) : q i ≤ best n c i := by
  induction i with
  | zero =>
    rw [best]
    exact (largest_spec n n).2.2 _ (v 0 le_rfl).le (v 0 le_rfl)
  | succ i ih =>
    have u := ih (fun j le => v j (by omega)) (fun j lt => b j (by omega))
    have h := (v i (by omega)).1.two_le
    have r := b i (by omega)
    rw [best,ite_eq_right (show best n c i ≠ 0 by omega)]
    exact (largest_spec _ _).2.2 _ (by omega) (v _ le_rfl)

theorem realizes (h : best n c i ≠ 0) : Rows n i (best n c) ∧ Bounded c i (best n c) := by
  induction i with
  | zero =>
    refine ⟨?_,fun j lt => by omega⟩
    intro j le
    rw [show j=0 by omega]
    exact (largest_spec n n).2.1 h
  | succ i ih =>
    have prev : best n c i ≠ 0 := by
      intro e
      apply h
      rw [best,ite_eq_left e]
    obtain ⟨v,b⟩ := ih prev
    have e : best n c (i+1)=largest (n+2*(i+1)) (best n c i+c) := by
      rw [best,ite_eq_right prev]
    constructor
    · intro j le
      by_cases eq : j=i+1
      · rw [eq,e]
        exact (largest_spec _ _).2.1 (e ▸ h)
      exact v _ (by omega)
    intro j lt
    by_cases eq : j=i
    · rw [eq,e]
      exact (largest_spec _ _).1
    exact b _ (by omega)

theorem feasible_iff : Feasible n c i ↔ best n c i ≠ 0 := by
  constructor
  · rintro ⟨q,v,b⟩
    have := dominates v b
    have h := (v i le_rfl).1.two_le
    omega
  exact fun h => ⟨_,realizes h⟩

theorem restrict {s : ℕ} (h : Feasible n c i) (le : s≤i) : Feasible n c s := by
  obtain ⟨q,v,b⟩ := h
  exact ⟨q,fun j u => v j (by omega),fun j u => b j (by omega)⟩

def FirstBlock (n c i : ℕ) :=
  (∀ j, Feasible n c j ↔ j<i) ∧ hasPair (n+2*i)

theorem first (a : best n c i ≠ 0) (z : best n c (i+1) = 0)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (e : p+q=n+2*(i+1)) :
    FirstBlock n c (i+1) := by
  refine ⟨?_,p,q,hp,hq,e⟩
  intro j
  constructor
  · intro h
    by_contra! le
    exact feasible_iff.mp (restrict h le) z
  exact fun le => restrict (feasible_iff.mpr a) (by omega)

end TM17.Cut.Jump
#print axioms TM17.Cut.Jump.dominates
#print axioms TM17.Cut.Jump.realizes
#print axioms TM17.Cut.Jump.feasible_iff
#print axioms TM17.Cut.Jump.first
