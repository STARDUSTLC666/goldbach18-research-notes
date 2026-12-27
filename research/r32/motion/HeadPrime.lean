import HeadProbe
import Mathlib.NumberTheory.Bertrand
/-! The missing cell k+2 cannot itself be prime, because 2k+4
would then have the diagonal representation. This allows an exact
one-bit finite-prefix test with expanding observation sites. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace New18.Head
open Tick (Prior bad_before)
variable {p r k : ℕ}

theorem no_hole (h : Represents (2*p)) (f : FirstBad (2*k+4)) :
    p≠k+2 := by
  intro e
  exact f.2.2.1 (by rwa [show 2*k+4=2*p by omega])

theorem window (h : Represents (2*p)) :
    endBit p=true ↔ ∃ k, FirstBad (2*k+4) ∧ k≤p ∧ p≤3*k+6 := by
  rw [end_iff]
  unfold Pattern
  constructor
  · rintro ⟨k,f,a,b,_⟩
    exact ⟨k,f,by omega⟩
  rintro ⟨k,f,a,b⟩
  have := no_hole h f
  exact ⟨k,f,by omega⟩

theorem one_bit_prefix (g : Prior r) (u : p≤3*r+6) (h : Represents (2*p)) :
    Prior (p+1) ↔ endBit p=false := by
  constructor
  · intro a
    cases e : endBit p with
    | false => rfl
    | true =>
      obtain ⟨k,f,c,_⟩ := (window h).mp e
      exact False.elim (f.2.2.1 (a _ (by omega) f.1 f.2.1))
  intro z
  by_contra a
  obtain ⟨k,c,f⟩ := bad_before a
  have l : r≤k := by
    by_contra! w
    exact f.2.2.1 (g _ (by omega) f.1 f.2.1)
  have x := (window h).mpr ⟨k,f,by omega⟩
  rw [z] at x;contradiction

theorem prime_prefix (g : Prior r) (u : p≤3*r+6) (h : p.Prime) :
    Prior (p+1) ↔ endBit p=false :=
  one_bit_prefix g u ⟨p,p,h,h,by omega⟩

def Good (r p : ℕ) := p.Prime ∧ 3*r+6<2*p ∧ p≤3*r+6
instance (r p : ℕ) : Decidable (Good r p) := by unfold Good; infer_instance

lemma available (r : ℕ) : ∃ p, Good r p := by
  obtain ⟨p,h,l,u⟩ := Nat.exists_prime_lt_and_le_two_mul ((3*r+6)/2) (by omega)
  exact ⟨p,h,by omega⟩

/-- A bounded right-to-left search independent of all Goldbach tests. -/
def search (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | p+1 => if Good r (p+1) then p+1 else search r p

lemma search_ok (w : Good r p) (b : p≤k) :
    Good r (search r k) ∧ p≤search r k := by
  induction k with
  | zero => have := w.1.two_le;omega
  | succ k ih =>
    rw [search]
    split
    · exact ⟨by assumption,b⟩
    rename_i n
    exact ih (by by_contra! h;exact n (by rwa [show k+1=p by omega]))

def pick (r : ℕ) := search r (3*r+6)
theorem pick_ok (r : ℕ) : Good r (pick r) := by
  obtain ⟨p,w⟩ := available r
  exact (search_ok w w.2.2).1

def start (r : ℕ) : ℕ → ℕ
  | 0 => r
  | n+1 => pick (start r n)+1

theorem growth (r n : ℕ) :
    3*start r n+8 < 2*start r (n+1) ∧ start r (n+1)≤3*start r n+7 := by
  have z := (pick_ok (start r n)).2
  rw [start]
  omega

theorem calibrated (g : Prior r) :
    GB ↔ ∀ n, endBit (pick (start r n))=false := by
  refine ⟨fun h _ => empty_end.mp h _,fun b => ?_⟩
  have w (n : ℕ) : n≤start r n ∧ Prior (start r n) := by
    induction n with
    | zero => exact ⟨Nat.zero_le _,g⟩
    | succ n ih =>
      have z := pick_ok (start r n)
      exact ⟨by have := growth r n;omega,(prime_prefix ih.2 z.2.2 z.1).mpr (b n)⟩
  intro n e l
  obtain ⟨a,z⟩ := w n
  exact z _ (by omega) e l

theorem prime_test :
    FullNoRepeat ↔ ∀ n, endBit (pick (start 90000000 n))=false := by
  rw [full_equivalence]
  exact calibrated (fun _ l e u => finiteGB e u (by omega))
end New18.Head
#print axioms New18.Head.window
#print axioms New18.Head.one_bit_prefix
#print axioms New18.Head.prime_prefix
#print axioms New18.Head.pick_ok
#print axioms New18.Head.growth
#print axioms New18.Head.prime_test
