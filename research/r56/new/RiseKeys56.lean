import RiseRecord56
import SeedExact56
/-! Counting all boundaries including the ends of the blocks of ones.
A side bit and a terminal zone suffice for odd rows. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Rise56
open Seed56 Seed55 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q r s n : ℕ}

theorem slot_lt (c : Zone) : slot c 0 < 4 := by cases c <;> decide

theorem right_keys (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (big : p+q<r+s) (g : run M (pair o p q) n=some (pair o r s)) :
    Nonempty (Keys k 4 (q+2) n) := by
  let x : A k := ⟨o,0,(pair o p q).2⟩
  have inp : Seed55.view x=pair o p q := by simp [x,Seed55.view,pair]
  rw [←inp] at g
  obtain ⟨y,L,w,u⟩ := realize g
  let S := Icc ((p:ℤ)+2) ((p:ℤ)+q+3)
  let C (i : ℤ) := slot (region y r s i) 0
  have near (i : ℤ) (hi : i∈S) (j : ℤ) (hj : j∈S) (e : C i=C j)
      (e' : L i=L j) : j ≤ i := by
    by_contra! lt
    exact no_copy v hp hq hr hs big w rfl inp u (mem_Icc.mp hi).1 lt
      (mem_Icc.mp hj).2 (slot_eq e).1 e'
  refine ⟨⟨S,L,C,?_,w.cost S,fun _ _ => slot_lt _,?_⟩⟩
  · simp only [S,Int.card_Icc]
    omega
  intro i hi j hj e eq
  exact (near j hj i hi e.symm eq.symm).antisymm (near i hi j hj e eq)

theorem odd_keys (v : Valid M o z) (hp : 2≤p) (hq : 2≤q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (odd : (p+q)%2=1) (big : p+q<r+s) (g : run M (pair o p q) n=some (pair o r s)) :
    Nonempty (Keys k 8 (p+q+3) n) := by
  let x : A k := ⟨o,0,(pair o p q).2⟩
  have inp : Seed55.view x=pair o p q := by simp [x,Seed55.view,pair]
  rw [←inp] at g
  obtain ⟨y,L,w,u⟩ := realize g
  let S := Icc (1:ℤ) ((p:ℤ)+q+3)
  let C (i : ℤ) := slot (region y r s i) 0 + if i≤(p:ℤ)+1 then 0 else 4
  have near (i : ℤ) (hi : i∈S) (j : ℤ) (hj : j∈S) (e : C i=C j)
      (e' : L i=L j) : j ≤ i := by
    by_contra! lt
    obtain ⟨li,_⟩ := mem_Icc.mp hi
    obtain ⟨_,uj⟩ := mem_Icc.mp hj
    have l := slot_lt (region y r s i)
    have t := slot_lt (region y r s j)
    have shape : slot (region y r s i) 0=slot (region y r s j) 0 ∧
        (j≤(p:ℤ)+1 ∨ (p:ℤ)+2 ≤ i) := by
      unfold C at e
      split_ifs at e <;> omega
    have same := (slot_eq shape.1).1
    rcases shape.2 with h|h
    · have := (must_even v hp hq hr hs big w rfl inp u li lt h same e').1
      omega
    exact no_copy v (by omega) hq hr hs big w rfl inp u h lt uj same e'
  refine ⟨⟨S,L,C,?_,w.cost S,?_,?_⟩⟩
  · simp only [S,Int.card_Icc]
    omega
  · intro i _
    have := slot_lt (region y r s i)
    unfold C
    split <;> omega
  intro i hi j hj e eq
  exact (near j hj i hi e.symm eq.symm).antisymm (near i hi j hj e eq)

end Goldbach18.Rise56
#print axioms Goldbach18.Rise56.right_keys
#print axioms Goldbach18.Rise56.odd_keys
