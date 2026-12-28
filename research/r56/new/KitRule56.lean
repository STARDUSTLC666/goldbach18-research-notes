import Terminal56
/-! Testing the right-hand update at first argument two.
Conflicts in a possible periodic tail cannot be resolved by a reader. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Goldbach18.Port56.Kit
open Finset
variable {f : Plug} {k a i j : ℕ} {S : Finset ℕ}

abbrev conflict (a i j : ℕ) :=
  9-a ≤ i ∧ i < j ∧ a ∣ j-i ∧ ¬(i.Prime ↔ j.Prime)

abbrev separates (S : Finset ℕ) :=
  ∀ a ∈ Icc 1 7, ∃ i ∈ S, ∃ j ∈ S, conflict a i j

def catches (S : Finset ℕ) : Prop :=
  ∀ ⦃f : Plug⦄ ⦃k : ℕ⦄, Reader f k → k≤7 → ∃ q ∈ S, ¬RightAtTwo f q

theorem failure (d : Reader f k) (bound : k≤7) (h : separates S) :
    ∃ q ∈ S, ¬RightAtTwo f q := by
  obtain ⟨u,w,lt,top,e⟩ := d.collision
  obtain ⟨i,si,j,sj,lo,ij,div,diff⟩ :=
    h (w-u) (mem_Icc.mpr ⟨by omega,by omega⟩)
  obtain ⟨m,em⟩ := div
  have hit := d.repeat_at e lt (a:=i-2) (by omega) m
  rw [Nat.mul_comm,←em,show i-2+(j-i)=j-2 by omega] at hit
  by_contra! all
  have a := (d.test.exact (q:=i) (by omega)).mp (all _ si)
  have b := (d.test.exact (q:=j) (by omega)).mp (all _ sj)
  apply diff
  rw [←a,←b]
  simp only [Reader.language,hit]

theorem direct (h : separates S) : catches S :=
  fun _ _ d bound => failure d bound h

theorem prime_in (h : separates (insert 2 S)) : ∃ p∈S, p.Prime := by
  obtain ⟨i,si,j,sj,lo,lt,_,bad⟩ := h 1 (by decide)
  have mem : i ∈ S := (mem_insert.mp si).resolve_left (by omega)
  have mem' : j ∈ S := (mem_insert.mp sj).resolve_left (by omega)
  by_cases pr : i.Prime
  · exact ⟨i,mem,pr⟩
  exact ⟨j,mem',by by_contra h';exact bad (iff_of_false pr h')⟩

theorem assisted (h : separates (insert 2 S)) : catches S := by
  intro f k d bound
  obtain ⟨p,sp,pr⟩ := prime_in h
  by_contra! all
  have two : RightAtTwo f 2 := by
    have u := ((d.test.exact pr.two_le).mp (all _ sp)).mpr pr
    exact (d.test.exact le_rfl).mpr (iff_of_true ⟨u.1,u.1⟩ Nat.prime_two)
  obtain ⟨q,sq,bad⟩ := failure d bound h
  rcases mem_insert.mp sq with rfl|e
  · exact bad two
  exact bad (all q e)

end Goldbach18.Port56.Kit
#print axioms Goldbach18.Port56.Kit.failure
#print axioms Goldbach18.Port56.Kit.assisted
