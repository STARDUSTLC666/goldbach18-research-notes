import KitExact56
/-! A descending finite search provides rejection certificates for small
suites. Each retained period gives a real machine, by KitExact56. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Port56.Kit
open Finset
variable {S : Finset ℕ} {L : List ℕ} {m n : ℕ}

def fails (a : ℕ) (L : List ℕ) :=
  L.any fun i => L.any fun j => decide (conflict a i j)

def possible (L : List ℕ) := [7,6,5,4,3,2,1].any fun a => !(fails a L)

theorem no_sep (h : possible L=true) (incl : ∀ x ∈ insert 2 S, x ∈ L) :
    ¬separates (insert 2 S) := by
  obtain ⟨a,ha,e⟩ := List.any_eq_true.mp h
  have limit : a ∈ Icc 1 7 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    exact mem_Icc.mpr (by omega)
  intro sep
  obtain ⟨i,hi,j,hj,bad⟩ := sep a limit
  have f : fails a L=true :=
    List.any_eq_true.mpr ⟨i,incl _ hi,List.any_eq_true.mpr ⟨j,incl _ hj,decide_eq_true bad⟩⟩
  simp [f] at e

def search (L : List ℕ) (m : ℕ) : ℕ → Bool
  | 0 => possible L
  | n+1 => possible L && (List.range m).all (fun j => search ((j+3)::L) j n)

theorem descend (h : search L m n=true) (U : Finset ℕ)
    (bound : ∀ q ∈ U, 3≤q ∧ q < m+3) (size : U.card ≤ n)
    (incl : ∀ q ∈ insert 2 S, q ∈ L ∨ q ∈ U) :
    ¬separates (insert 2 S) := by
  induction n generalizing L m U with
  | zero =>
    have e : U=∅ := card_eq_zero.mp (by omega)
    exact no_sep h (by simpa [e] using incl)
  | succ n ih =>
    obtain ⟨f,all⟩ := Bool.and_eq_true_iff.mp h
    rcases U.eq_empty_or_nonempty with rfl|u
    · exact no_sep f (by simpa using incl)
    let p := U.max' u
    have mem : p ∈ U := max'_mem _ _
    obtain ⟨l,r⟩ := bound p mem
    have t := List.all_eq_true.mp all (p-3) (List.mem_range.mpr (by omega))
    rw [show p-3+3=p by omega] at t
    apply ih t (U.erase p)
    · intro q hq
      obtain ⟨ne,mq⟩ := mem_erase.mp hq
      have le : q≤p := le_max' U q mq
      exact ⟨(bound q mq).1,by omega⟩
    · rw [card_erase_of_mem mem]
      omega
    intro q hq
    rcases incl q hq with a|b
    · exact .inl (List.mem_cons_of_mem _ a)
    by_cases eq : q=p
    · exact .inl (List.mem_cons.mpr (.inl eq))
    exact .inr (mem_erase.mpr ⟨eq,b⟩)

theorem minimal (h : search [2] m n=true)
    (bound : ∀ q ∈ S, 2≤q ∧ q < m+3) (size : S.card ≤ n) : feasible S := by
  apply build (fun q hq => (bound q hq).1)
  apply descend h (S.erase 2) _ ((card_le_card (erase_subset 2 S)).trans size)
  · intro q hq
    rcases mem_insert.mp hq with rfl|e
    · exact .inl (by simp)
    by_cases eq : q=2
    · exact .inl (by simp [eq])
    exact .inr (mem_erase.mpr ⟨eq,e⟩)
  intro q hq
  obtain ⟨ne,mem⟩ := mem_erase.mp hq
  have := bound q mem
  omega

end Goldbach18.Port56.Kit
#print axioms Goldbach18.Port56.Kit.descend
#print axioms Goldbach18.Port56.Kit.minimal
