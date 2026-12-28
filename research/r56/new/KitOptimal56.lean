import KitPairs56
import KitSize356
import KitSize456
import KitSize556
/-! Sharp tradeoff between the number of samples and the largest tested
right argument, over actual readers with at most seven controls. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Goldbach18.Port56.Kit
open Finset
variable {S : Finset ℕ} {m n : ℕ}

/-- An explicit sample set of valid right arguments with input cap m. -/
def fits (S : Finset ℕ) (n m : ℕ) := S.card ≤ n ∧ ∀ q∈S, 2≤q ∧ q ≤ m

def budget (n m : ℕ) := ∃ S, fits S n m ∧ catches S

theorem no_one (h : n≤1) : ¬budget n m := by
  rintro ⟨S,⟨c,l⟩,bad⟩
  have := min_card (fun q mem => (l q mem).1) bad
  omega

theorem pair_witness (h : fits S 2 121) (bad : catches S) : S={61,121} := by
  obtain ⟨c,l⟩ := h
  have lo := min_card (fun q mem => (l q mem).1) bad
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (le_antisymm c lo)
  have a := l x (by simp)
  have b := l y (by simp)
  rcases lt_or_gt_of_ne ne with e|e
  · obtain ⟨rfl,rfl⟩ := (exact_pair a.1 e b.2).mp bad
    rfl
  rw [pair_comm] at bad ⊢
  obtain ⟨rfl,rfl⟩ := (exact_pair b.1 e a.2).mp bad
  rfl

theorem min_two : IsLeast {m | budget 2 m} 121 := by
  refine ⟨⟨{61,121},by unfold fits;decide +kernel,pair121⟩,?_⟩
  rintro m ⟨S,⟨c,l⟩,bad⟩
  by_contra! small
  have eq := pair_witness (S:=S) ⟨c,fun q mem => ⟨(l q mem).1,by have := (l q mem).2;omega⟩⟩ bad
  have := (l 121 (by simp [eq])).2
  omega

theorem optimum {T : Finset ℕ} (c : T.card ≤ n)
    (h : ∀ q∈T, 2≤q ∧ q ≤ m+3) (caught : catches T)
    (check : search [2] m n=true) : IsLeast {j | budget n j} (m+3) := by
  refine ⟨⟨T,⟨c,h⟩,caught⟩,?_⟩
  rintro j ⟨S,⟨size,lo⟩,bad⟩
  by_contra! low
  apply (minimal (S:=S) check _ size).not_catches bad
  intro q mem
  have := lo q mem
  omega

theorem min_three : IsLeast {m | budget 3 m} 35 :=
  optimum (T:={9,29,35}) (by decide) (by decide) triple35 limit3

theorem min_four : IsLeast {m | budget 4 m} 25 :=
  optimum (T:={5,6,13,25}) (by decide) (by decide) four limit4

theorem min_five : IsLeast {m | budget 5 m} 13 :=
  optimum (T:={3,5,9,10,13}) (by decide) (by decide) five limit5

theorem min_six (h : 6≤n) : IsLeast {m | budget n m} 11 := by
  refine ⟨⟨{3,5,7,9,10,11},⟨le_trans (b:=6) (by decide) h,by decide⟩,six⟩,?_⟩
  rintro m ⟨S,⟨_,lo⟩,bad⟩
  obtain ⟨q,mem,x⟩ := bad seven le_rfl
  have b := lo q mem
  by_contra! low
  exact x ((finite_limit _ b.1).mpr (.inr (by omega)))

def cap : ℕ → ℕ
  | 0 | 1 => 0
  | 2 => 121
  | 3 => 35
  | 4 => 25
  | 5 => 13
  | _ => 11

theorem sharp (h : 2≤n) : IsLeast {m | budget n m} (cap n) := by
  by_cases hi : 6≤n
  · obtain ⟨t,rfl⟩ : ∃ t, n=t+6 := ⟨n-6,by omega⟩
    exact min_six hi
  interval_cases n
  · exact min_two
  · exact min_three
  · exact min_four
  · exact min_five

theorem classification (n m : ℕ) : budget n m ↔ 2≤n ∧ cap n ≤ m := by
  constructor
  · intro b
    have lo : 2≤n := by by_contra! e; exact no_one (by omega) b
    exact ⟨lo,(sharp lo).2 b⟩
  rintro ⟨lo,b⟩
  obtain ⟨S,⟨c,h⟩,bad⟩ := (sharp lo).1
  exact ⟨S,⟨c,fun q mem => ⟨(h q mem).1,(h q mem).2.trans b⟩⟩,bad⟩

theorem small_witness (h : fits S n m) (low : n≤1 ∨ m<cap n) : feasible S := by
  apply (complement (fun q t => (h.2 q t).1)).mpr
  intro bad
  have := (classification n m).mp ⟨S,h,bad⟩
  omega

end Goldbach18.Port56.Kit
#print axioms Goldbach18.Port56.Kit.pair_witness
#print axioms Goldbach18.Port56.Kit.sharp
#print axioms Goldbach18.Port56.Kit.classification
#print axioms Goldbach18.Port56.Kit.small_witness
