import Pump56
import Sieve56
/-! A seven-control reader that is exact on the largest possible
initial segment. Every composite is rejected, including large ones. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Goldbach18.Port56

def finiteRows : Plug
  | 13 => (some (false,false,2),some (true,true,13))
  | x => filterRows true x

def names (i : Fin 7) : Fin 18 :=
  if i.val < 3 then ⟨i.val+6,by omega⟩ else ⟨i.val+7,by omega⟩
def tick (i : Fin 7) : Fin 7 := ⟨min 6 (i.val+1),by omega⟩
def keep (i : Fin 7) := decide (i.val=0 ∨ i.val=1 ∨ i.val=3 ∨ i.val=5)

def seven : Reader finiteRows 7 := direct finiteRows names 0 tick keep rfl
  (by decide +kernel) (by decide +kernel)
abbrev finite := board finiteRows

lemma slot (i : ℕ) : (seven.slot i).val=min 6 i := by
  induction i with
  | zero => rfl
  | succ n ih =>
    change min 6 ((seven.slot n).val+1) = _
    omega

lemma small (p : ℕ) (h : 2≤p) : seven.language p ↔
    p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
  change keep (seven.slot (p-2))=true ↔ _
  unfold keep
  rw [decide_eq_true_eq,slot]
  omega

lemma authentic {p : ℕ} (h : 2≤p) (x : seven.language p) : p.Prime := by
  rcases (small p h).mp x with rfl|rfl|rfl|rfl <;> decide +kernel

lemma complete10 {p : ℕ} (h : 2≤p) (l : p≤10) (prime : p.Prime) : seven.language p := by
  apply (small p h).mpr
  interval_cases p <;> revert prime <;> decide +kernel

theorem launch : run finite (blank 5) 32=some (pair 14 2 2) := boot32 _ rfl

theorem every_ordinary {p q : ℕ} (h : 2≤p) (j : 2≤q)
    (u : ¬(p.Prime ∧ q.Prime)) : drops finiteRows p q := by
  apply (seven.test.updates p q h j).2
  exact fun g => u ⟨authentic h g.1,authentic j g.2⟩

theorem double10 {p q : ℕ} (a : p.Prime) (b : q.Prime) (u : p≤10) (v : q≤10) :
    grows finiteRows p q := (seven.test.updates p q a.two_le b.two_le).1
      ⟨complete10 a.two_le u a,complete10 b.two_le v b⟩

theorem finite_limit (q : ℕ) (h : 2≤q) :
    RightAtTwo finiteRows q ↔ (¬q.Prime ∨ q≤10) := by
  rw [seven.test.exact h,small 2 le_rfl,small q h]
  constructor
  · intro e
    by_cases prime : q.Prime
    · have := (e.mpr prime).2
      exact .inr (by omega)
    exact .inl prime
  intro d
  constructor
  · intro g
    exact authentic h ((small q h).mpr g.2)
  intro prime
  exact ⟨.inl rfl,(small q h).mp (complete10 h (d.resolve_left (not_not.mpr prime)) prime)⟩

def firstWindow (n : ℕ) : Prop :=
  ∃ (f : Plug) (k : ℕ), k≤7 ∧ Nonempty (Reader f k) ∧
    ∀ q, 2≤q → q≤n → RightAtTwo f q

theorem sharp : IsGreatest {n | firstWindow n} 10 := by
  constructor
  · exact ⟨finiteRows,7,le_rfl,⟨seven⟩,fun q h l => (finite_limit q h).mpr (.inr l)⟩
  rintro m ⟨f,k,h,⟨r⟩,a⟩
  obtain ⟨q,lo,hi,bad⟩ := r.at_most_eleven h
  exact le_of_not_gt (fun e => bad (a q lo (show q ≤ m by omega)))

end Goldbach18.Port56
#print axioms Goldbach18.Port56.launch
#print axioms Goldbach18.Port56.every_ordinary
#print axioms Goldbach18.Port56.double10
#print axioms Goldbach18.Port56.finite_limit
#print axioms Goldbach18.Port56.sharp
