import SeedBase42

/-! A label map into any instance of Shift. No injectivity or ambient
cardinality assumption is needed for forward simulation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Goldbach18.Mirror41.Shift
variable {k : ℕ} {M : Machine k} (s : Shift M)

def role42 (q : Fin 19) : Fin k :=
  match q.val with
  | 0 => s.qA
  | 1 => s.qM
  | 2 => s.qG
  | 3 => s.qH
  | 4 => s.qI
  | 5 => s.qL
  | 6 => s.qF
  | 7 => s.qB
  | 8 => s.qK
  | 9 => s.qN
  | 10 => s.qX
  | 11 => s.z
  | 12 => s.qO
  | 13 => s.qY
  | 14 => s.qC
  | 15 => s.u
  | 16 => s.v
  | 17 => s.w
  | _ => s.y

theorem role42_exists {q : Fin k} (mem : q ∈ s.qC :: s.roles18) :
    ∃ i, q = s.role42 i := by
  simp only [roles18,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨14,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨6,rfl⟩
  · exact ⟨7,rfl⟩
  · exact ⟨8,rfl⟩
  · exact ⟨9,rfl⟩
  · exact ⟨10,rfl⟩
  · exact ⟨11,rfl⟩
  · exact ⟨12,rfl⟩
  · exact ⟨13,rfl⟩
  · exact ⟨15,rfl⟩
  · exact ⟨16,rfl⟩
  · exact ⟨17,rfl⟩
  · exact ⟨18,rfl⟩

def models42 (T : Machine 19) : Prop :=
  ∀ (q : Fin 19) (a : Bool),
    act M (s.role42 q) a = (act T q a).map fun m => (m.1,m.2.1,s.role42 m.2.2)

theorem models_family (hc : act M s.qC false = none) (links : s.familyLinks) :
    ∃ r : Fin 4, s.models42 (machine s.bi s.bj r) := by
  obtain ⟨r,hu,hw⟩ : ∃ r : Fin 4,
      act M s.u false = some (false,false,if r.val < 2 then s.v else s.w) ∧
      act M s.w false = some (r.val != 0,false,if r.val % 2 = 0 then s.v else s.w) := by
    rcases links with ⟨u,w|w⟩ | ⟨u,w|w⟩
    · exact ⟨0,u,w⟩
    · exact ⟨1,u,w⟩
    · exact ⟨2,u,w⟩
    · exact ⟨3,u,w⟩
  refine ⟨r,?_⟩
  intro q a
  fin_cases q
  · have h := s.cA0; have g := s.cA1
    cases hi : s.bi <;> rw [hi] at h g <;> cases a <;> first | exact h | exact g
  · cases a
    · exact s.cM0
    · exact s.cM1
  · cases a
    · exact s.cG0
    · exact s.cG1
  · cases a
    · exact s.cH0
    · exact s.cH1
  · cases a
    · exact s.cI0
    · exact s.cI1
  · have h := s.cL0; have g := s.cL1
    cases hi : s.bi <;> rw [hi] at h g <;> cases a <;> first | exact h | exact g
  · have h := s.cF0; have g := s.cF1
    cases hj : s.bj <;> rw [hj] at h g <;> cases a <;> first | exact h | exact g
  · cases a
    · exact s.cB0
    · exact s.cB1
  · have h := s.cK0; have g := s.cK1
    cases hj : s.bj <;> rw [hj] at h g <;> cases a <;> first | exact h | exact g
  · have h := s.cN0; have g := s.cN1
    cases hj : s.bj <;> rw [hj] at h g <;> cases a <;> first | exact h | exact g
  · cases a
    · exact s.cX0
    · exact s.xleft
  · cases a
    · exact s.zback
    · exact s.zleft
  · cases a
    · exact s.o0
    · exact s.cO1
  · cases a
    · exact s.cY0
    · exact s.cY1
  · cases a
    · exact hc
    · exact s.cC1
  · cases a
    · fin_cases r <;> exact hu
    · exact s.u1
  · cases a
    · exact s.v0
    · exact s.v1
  · cases a
    · fin_cases r <;> exact hw
    · exact s.w1
  · cases a
    · exact s.y0
    · exact s.y1

end Goldbach18.Mirror41.Shift
#print axioms Goldbach18.Mirror41.Shift.models_family
#print axioms Goldbach18.Mirror41.Shift.role42_exists
