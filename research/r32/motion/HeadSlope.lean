import HeadSharp
/-! The least possible slope in a uniform two-time affine bound
is either 3 or 0, depending on whether the head escapes. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace New18.Head
open Tick (Prior schedule)
variable {k : ℕ}

/-- From the record at 3k+9 to k-1, all but one move go left. -/
theorem reflection (h : Prior (k+1)) :
    ∃ t, Record t (3*(k:ℤ)+9) ∧ pos (t+(2*k+12))=(k:ℤ)-1 := by
  obtain ⟨s,a,_,_,b⟩ := records h
  have v : run step blank (s+2+(2*k+12)+2)=pair (2*(k+1)+2) 2 := by
    rw [show s+2+(2*k+12)+2=schedule (k+1) by omega]
    exact Tick.arrive h
  have x := return_pair v
  rw [show s+2+(2*k+12)+2=schedule (k+1) by omega,origin h] at x
  exact ⟨_,b,by omega⟩

def Affine (a b : ℕ) :=
  ∃ c : ℤ, ∀ i j : ℕ, i≤j → (a:ℤ)*pos i≤(b:ℤ)*pos j+c

theorem affine_iff (a b : ℕ) : Affine a b ↔ 3*a≤b ∨ ¬GB := by
  constructor
  · rintro ⟨c,f⟩
    by_cases v : 3*a≤b
    · exact .inl v
    refine .inr (fun g => ?_)
    let k := c.toNat+1
    have h : Prior (k+1) := fun n _ => g n
    obtain ⟨t,u,w⟩ := reflection h
    have z := f t (t+(2*k+12)) (by omega)
    rw [u.1,w] at z
    have b0 : (1:ℤ)≤3*(a:ℤ)-b := by omega
    have y := mul_le_mul_of_nonneg_right b0 (Int.natCast_nonneg k)
    have l : c<(k:ℤ) := by unfold k;omega
    linarith only [z,y,l,Int.natCast_nonneg a,Int.natCast_nonneg b]
  rintro (v|n)
  · refine ⟨13*(a:ℤ)+2*(b:ℤ),fun i j w => ?_⟩
    have z := mul_le_mul_of_nonneg_left (retreat w) (Int.natCast_nonneg a)
    have u := mul_nonneg (show 0≤(b:ℤ)-3*a by omega)
      (show 0≤pos j+2 by have := all_left j;omega)
    linarith only [z,u,Int.natCast_nonneg a]
  obtain ⟨m,f⟩ := exists_first_bad n
  have := f.1
  have := f.2.1
  obtain ⟨k,rfl⟩ : ∃ k,m=2*k+4 := ⟨(m-4)/2,by omega⟩
  refine ⟨(a:ℤ)*(3*(k:ℤ)+7)+2*b,fun i j _ => ?_⟩
  have z := mul_le_mul_of_nonneg_left ((maximum_of_failure f).2 i) (Int.natCast_nonneg a)
  have u := mul_le_mul_of_nonneg_left (all_left j) (Int.natCast_nonneg b)
  linarith only [z,u]

theorem sharp_slope : FullNoRepeat ↔ ∀ a b, Affine a b → 3*a≤b := by
  rw [full_equivalence]
  refine ⟨fun g a b f => ((affine_iff a b).mp f).resolve_right (not_not.mpr g),?_⟩
  intro h
  by_contra n
  have := h 1 0 ((affine_iff 1 0).mpr (.inr n))
  omega

theorem large_swings : GB ↔
    ∀ m : ℕ, ∃ k≥m, ∃ t, pos t=3*(k:ℤ)+9 ∧ pos (t+(2*k+12))=(k:ℤ)-1 := by
  constructor
  · intro g m
    obtain ⟨t,v,w⟩ := reflection (k:=m) (fun n _ => g n)
    exact ⟨m,le_rfl,t,v.1,w⟩
  intro h
  apply full_equivalence.mp
  apply unbounded.mpr
  intro z
  obtain ⟨k,b,t,v,_⟩ := h z.toNat
  exact ⟨t,by omega⟩
end New18.Head
#print axioms New18.Head.reflection
#print axioms New18.Head.affine_iff
#print axioms New18.Head.sharp_slope
#print axioms New18.Head.large_swings
