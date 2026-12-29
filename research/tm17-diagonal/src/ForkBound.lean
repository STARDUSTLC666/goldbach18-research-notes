import CutPair
/-! Termination of the diagonal update rule, independently of how many
positive even integers have prime decompositions. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Fork.Budget

def weight (p : ℕ) : ℕ :=
  if p≤3 then 4 else
  if p%6=0 then 1 else if p%6=1 then 2 else if p%6=2 then 0 else
  if p%6=3 then 1 else if p%6=4 then 2 else 3

theorem cap (p : ℕ) : weight p ≤ 4 ∧ (4≤p → weight p ≤ 3) := by
  unfold weight
  split_ifs <;> omega

theorem retry (p : ℕ) : weight (p+1) ≤ weight p+1 := by
  unfold weight
  split_ifs <;> omega

theorem drop {p : ℕ} (hp : p.Prime) (lo : 3≤p) : weight (p+1)+2 ≤ weight p := by
  by_cases h : p=3
  · subst p
    decide
  have ev := Cut.primeEven hp
  have nd := (Nat.prime_def_lt'.mp hp).2 3 (by omega) (by omega)
  unfold weight
  split_ifs <;> omega

/-- `d` counts updates of the pair, `k` counts increases of the sum.
The endpoint is the first pair with second coordinate one. -/
inductive Walk : ℕ → ℕ → ℕ → ℕ → Prop
  | finish (p : ℕ) : Walk p 1 0 0
  | pass {p q d k : ℕ} (hp : p.Prime) (hq : q.Prime) (big : 3≤q)
      (tail : Walk (p+1) (q+1) d k) : Walk p q (d+1) (k+1)
  | fail {p q d k : ℕ} (miss : ¬(p.Prime ∧ q.Prime)) (lo : 2≤q)
      (tail : Walk (p+1) (q-1) d k) : Walk p q (d+1) k

variable {p q d k : ℕ}

theorem existsWalk {p q : ℕ} (hp : 2≤p) (hq : 1≤q) (hn : 6≤p+q) (he : 2∣p+q) :
    ∃ d k, Walk p q d k := by
  by_cases e : q=1
  · subst q
    exact ⟨_,_,.finish _⟩
  by_cases test : p.Prime ∧ q.Prime
  · obtain ⟨a,b,_⟩ := Cut.oddPair hn he test.1 test.2 rfl
    have h := drop test.1 a
    obtain ⟨i,j,t⟩ := existsWalk (p:=p+1) (q:=q+1)
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨_,_,.pass test.1 test.2 b t⟩
  have h := retry p
  obtain ⟨i,j,t⟩ := existsWalk (p:=p+1) (q:=q-1)
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨_,_,.fail test (by omega) t⟩
termination_by 3*q+2*weight p
decreasing_by all_goals omega

theorem Walk.unique {d' k' : ℕ} (u : Walk p q d k) (v : Walk p q d' k') :
    d=d' ∧ k=k' := by
  induction u generalizing d' k' with
  | finish p => cases v <;> omega
  | pass a b _ _ ih =>
    cases v with
    | finish => omega
    | fail bad _ _ => exact (bad ⟨a,b⟩).elim
    | pass _ _ _ tail => have := ih tail; omega
  | fail bad _ _ ih =>
    cases v with
    | finish => omega
    | pass a b _ _ => exact (bad ⟨a,b⟩).elim
    | fail _ _ tail => have := ih tail; omega

theorem Walk.account (u : Walk p q d k) (hn : 6≤p+q) (he : 2∣p+q) :
    d+1=q+2*k ∧ (0<k → k+4≤q+weight p) := by
  induction u with
  | finish => omega
  | @pass p q d k a b _ _ ih =>
    have h := drop a (Cut.oddPair hn he a b rfl).1
    have := ih (by omega) (by omega)
    omega
  | @fail p q d k _ _ _ ih =>
    have h := retry p
    have := ih (by omega) (by omega)
    omega

theorem Walk.bound (u : Walk p q d k) (hn : 6≤p+q) (he : 2∣p+q) :
    d+1=q+2*k ∧ k≤q ∧ d<3*q ∧ (4≤p → k<q) := by
  have := u.account hn he
  have h := cap p
  omega

theorem sharp : Walk 3 3 8 3 := by
  exact .pass (by decide) (by decide) (by decide)
    (.fail (by decide) (by decide)
    (.pass (by decide) (by decide) (by decide)
    (.fail (by decide) (by decide)
    (.pass (by decide) (by decide) (by decide)
    (.fail (by decide) (by decide)
    (.fail (by decide) (by decide)
    (.fail (by decide) (by decide) (.finish _))))))))

end TM17.Fork.Budget
#print axioms TM17.Fork.Budget.existsWalk
#print axioms TM17.Fork.Budget.Walk.unique
#print axioms TM17.Fork.Budget.Walk.bound
#print axioms TM17.Fork.Budget.sharp
