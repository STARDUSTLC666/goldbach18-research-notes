import Bound41
import ShiftLinks41
/-! A stopped state must be reachable from the entry on unit input.
With at most 19 states this pins down C even if roles were not required
to be distinct and the halt label was arbitrary. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Mirror41.Shift
variable {k : ℕ} {M : Machine k} {start z : Fin k} (s : Shift M)

private theorem both (b x : Bool) : b=x ∨ b=(!x) := by
  cases b <;> cases x <;> decide

theorem closed (U : s.leftVW s.u) (W : s.leftVW s.w)
    {p : Fin k} (h : p ∈ s.roles18) (b : Bool) :
    ∃ a d y, act M p b = some (a,d,y) ∧ y ∈ s.qC :: s.roles18 := by
  obtain ⟨au,xu,hu,eu⟩ := U
  obtain ⟨aw,xw,hw,ew⟩ := W
  simp only [roles18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases both b s.bi with rfl | rfl
    · exact ⟨_,_,_,s.cA0,by simp [roles18]⟩
    · exact ⟨_,_,_,s.cA1,by simp [roles18]⟩
  · cases b
    · exact ⟨_,_,_,s.cM0,by simp [roles18]⟩
    · exact ⟨_,_,_,s.cM1,by simp [roles18]⟩
  · cases b
    · exact ⟨_,_,_,s.cG0,by simp [roles18]⟩
    · exact ⟨_,_,_,s.cG1,by simp [roles18]⟩
  · cases b
    · exact ⟨_,_,_,s.cH0,by simp [roles18]⟩
    · exact ⟨_,_,_,s.cH1,by simp [roles18]⟩
  · cases b
    · exact ⟨_,_,_,s.cI0,by simp [roles18]⟩
    · exact ⟨_,_,_,s.cI1,by simp [roles18]⟩
  · rcases both b s.bi with rfl | rfl
    · exact ⟨_,_,_,s.cL0,by simp [roles18]⟩
    · exact ⟨_,_,_,s.cL1,by simp [roles18]⟩
  · rcases both b s.bj with rfl | rfl
    · exact ⟨_,_,_,s.cF0,by simp [roles18]⟩
    · exact ⟨_,_,_,s.cF1,by simp [roles18]⟩
  · cases b
    · exact ⟨_,_,_,s.cB0,by simp [roles18]⟩
    · exact ⟨_,_,_,s.cB1,by simp [roles18]⟩
  · rcases both b s.bj with rfl | rfl
    · exact ⟨_,_,_,s.cK0,by simp [roles18]⟩
    · exact ⟨_,_,_,s.cK1,by simp [roles18]⟩
  · rcases both b s.bj with rfl | rfl
    · exact ⟨_,_,_,s.cN0,by simp [roles18]⟩
    · exact ⟨_,_,_,s.cN1,by simp [roles18]⟩
  · cases b
    · exact ⟨_,_,_,s.cX0,by simp [roles18]⟩
    · exact ⟨_,_,_,s.xleft,by simp [roles18]⟩
  · cases b
    · exact ⟨_,_,_,s.zback,by simp [roles18]⟩
    · exact ⟨_,_,_,s.zleft,by simp [roles18]⟩
  · cases b
    · exact ⟨_,_,_,s.o0,by simp [roles18]⟩
    · exact ⟨_,_,_,s.cO1,by simp [roles18]⟩
  · cases b
    · exact ⟨_,_,_,s.cY0,by simp [roles18]⟩
    · exact ⟨_,_,_,s.cY1,by simp [roles18]⟩
  · cases b
    · refine ⟨_,_,_,hu,?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at eu
      rcases eu with rfl | rfl <;> simp [roles18]
    · exact ⟨_,_,_,s.u1,by simp [roles18]⟩
  · cases b
    · exact ⟨_,_,_,s.v0,by simp [roles18]⟩
    · exact ⟨_,_,_,s.v1,by simp [roles18]⟩
  · cases b
    · refine ⟨_,_,_,hw,?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ew
      rcases ew with rfl | rfl <;> simp [roles18]
    · exact ⟨_,_,_,s.w1,by simp [roles18]⟩
  · cases b
    · exact ⟨_,_,_,s.y0,by simp [roles18]⟩
    · exact ⟨_,_,_,s.y1,by simp [roles18]⟩

theorem stay (U : s.leftVW s.u) (W : s.leftVW s.w) (aliasC : s.qC ∈ s.roles18)
    {c : Config k} {n : ℕ} (h : run M (pair s.qO 1 2) n = some c) :
    c.1 ∈ s.roles18 := by
  induction n generalizing c with
  | zero =>
    change some _ = some _ at h
    cases h
    show s.qO ∈ s.roles18
    simp [roles18]
  | succ n ih =>
    change (run M (pair s.qO 1 2) n).bind (step M) = some c at h
    obtain ⟨a,e,b⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,d,y,m,mem⟩ := s.closed U W (ih e) (a.2 0)
    change (act M a.1 (a.2 0)).map _ = some c at b
    rw [m] at b
    cases b
    show y ∈ s.roles18
    rcases List.mem_cons.mp mem with rfl|g
    · exact aliasC
    · exact g

theorem pinned (limit : k ≤ 19) (U : s.leftVW s.u) (W : s.leftVW s.w)
    (spec : Spec M start s.qO z) :
    s.qC = z ∧ act M s.qC false = none ∧ start ∈ s.qC :: s.roles18 := by
  have halt : act M z false = none := by
    have e := spec.halt 3
    change (act M z false).map _ = none at e
    exact Option.map_eq_none_iff.mp e
  have free : z ∉ s.roles18 := by
    intro h
    obtain ⟨_,_,_,a,_⟩ := s.closed U W h false
    rw [halt] at a
    contradiction
  have neq : s.qC ∉ s.roles18 := by
    intro h
    obtain ⟨t,_,e⟩ := spec.boundary 2 le_rfl
    exact free (s.stay U W h e)
  have nd : (z :: s.roles18).Nodup :=
    List.nodup_cons.mpr ⟨free, s.known.constraints.1⟩
  have univ : (z :: s.roles18).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup nd, Fintype.card_fin]
    exact Nat.le_antisymm (s.lower spec) limit
  have all (q : Fin k) : q ∈ z :: s.roles18 :=
    List.mem_toFinset.mp (univ.symm ▸ Finset.mem_univ q)
  have eq := (List.mem_cons.mp (all s.qC)).resolve_right neq
  exact ⟨eq,eq.symm ▸ halt,eq.symm ▸ all start⟩

end Goldbach18.Mirror41.Shift
#print axioms Goldbach18.Mirror41.Shift.pinned
