import NextSpec
/-! Optional companion. Any two verified finite starts converge exactly
on the larger of their initial rows. This needs no Goldbach assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Next

def Aligned (s t : Track) (a b : ℕ) := ∀ k,
    run machine s.init (a+k)=run machine t.init (b+k)

theorem alignOrdered (s t : Track) (le : s.base≤t.base) :
    ∃ a, s.cost+(t.base-s.base)/2≤a ∧ Aligned s t a t.cost := by
  let j := (t.base-s.base)/2
  have ev := s.large.2
  have et := t.large.2
  have target : rowAt s j=t.base := by unfold rowAt j;omega
  have small : ∀ i<j, Has (rowAt s i) := by
    intro i hi
    have big := s.large.1
    apply t.below
    · unfold rowAt;omega
    · apply even_iff_two_dvd.mpr
      unfold rowAt
      omega
    unfold rowAt at target ⊢
    omega
  obtain ⟨a,bound,h⟩ := stage s small
  rw [target] at h
  exact ⟨a,bound,fun k => by rw [run_add,h,run_add machine t.init,t.launch]⟩

theorem align (s t : Track) :
    ∃ a b, s.cost≤a ∧ t.cost≤b ∧ Aligned s t a b := by
  rcases le_total s.base t.base with h|h
  · obtain ⟨a,bound,f⟩ := alignOrdered s t h
    exact ⟨a,t.cost,by omega,le_rfl,f⟩
  obtain ⟨b,bound,f⟩ := alignOrdered t s h
  exact ⟨s.cost,b,le_rfl,by omega,fun k => (f k).symm⟩

theorem soloDuo :
    ∃ a, 220≤a ∧ ∀ k,
      run machine duoInit (a+k)=run machine initial (20622+k) :=
  alignOrdered duo solo (by decide)

end TM17.Next
#print axioms TM17.Next.align
#print axioms TM17.Next.soloDuo
