import RungChain
/-! Lift each maximal chain to a run of the fixed machine, ending in
a missing action. Padding the right tail does not change a configuration. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 6000
namespace TM17.Rung

variable {n p k : ℕ}

theorem pad (p q : ℕ) (l : Bits) :
    view (pair p q l [])=view (pair p q l [false,false]) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc => rfl
  | ofNat i =>
    cases i with
    | zero => rfl
    | succ j =>
      change (zero 1 (one (q+1) (zero 2 [])))[j]?.getD false=
        (zero 1 (one (q+1) (zero 4 [])))[j]?.getD false
      apply Bool.eq_iff_iff.mpr
      simp only [read_rep]
      simp

theorem complete (lo : 1≤p) (hi : p+2≤n) (hn : 6≤n) (ev : 2∣n) :
    ∃ k, Route n p k := by
  induction p using Nat.strong_induction_on generalizing n with
  | ind p ih =>
    rcases search lo (q:=n-p) (by omega) [false] [false,false] with
      ⟨a,b,t,f,g⟩ | ⟨none,t,g⟩
    · obtain ⟨⟨ha,hb⟩,sum,upto,mx⟩ := f
      have h1 := ha.two_le
      have h2 := hb.two_le
      have e1 := ha.eq_two_or_odd
      have e2 := hb.eq_two_or_odd
      have best : Best n p a := by
        refine ⟨⟨upto,by omega,ha,by rwa [show n-a=b by omega]⟩,?_⟩
        rintro d ⟨le,lt,x,y⟩
        exact mx d (n-d) x y (by omega) le
      have path := g.plus (turn h1 (by omega : b%2=1) [false] [])
      have cross : reaches table (candidate n p) (candidate (n+2) (a-1)) := by
        unfold candidate
        rw [pad p,show n+2-(a-1)=b+3 by omega]
        exact ⟨_,by unfold turnTime;omega,iterate_sound path⟩
      obtain ⟨v,tail⟩ := ih (a-1) (by omega) (n:=n+2) (by omega) (by omega) (by omega) (by omega)
      exact ⟨v+1,.hit best cross tail⟩
    · have failed : ∀ a, ¬Good n p a := by
        rintro a ⟨le,lt,x,y⟩
        exact Nat.not_lt_of_le le (none a (n-a) x y (by omega))
      rw [show p+(n-p)-1=n-1 by omega] at g
      have comp : ¬(n-1+3).Prime := by intro h;have := h.eq_two_or_odd;omega
      have path := g.plus (terminal comp [] [false,false])
      rw [show n-1+3=n+2 by omega] at path
      refine ⟨0,.miss failed ?_⟩
      unfold candidate endConfig
      rw [pad p]
      have eq : view (stop (n+2) [] [false,false])=view (stop (n+2) [] []) := by
        refine Prod.ext rfl ?_
        funext i
        cases i with
        | negSucc => rfl
        | ofNat i =>
          cases i with
          | zero => rfl
          | succ j =>
            change (one (n+2+2) (zero 4 []))[j]?.getD false=
              (one (n+2+2) (zero 2 []))[j]?.getD false
            apply Bool.eq_iff_iff.mpr
            simp [read_rep]
      rw [←eq]
      exact ⟨_,by unfold endCost;omega,iterate_sound path⟩

theorem realizes (lo : 1≤p) (hi : p+2≤n) (hn : 6≤n) (ev : 2∣n) :
    Route n p k ↔ Longest n p k := by
  refine ⟨Route.maximal,fun h => ?_⟩
  obtain ⟨i,u⟩ := complete lo hi hn ev
  rw [h.unique u.maximal]
  exact u

def HaltAt (x : Config 17) (t : ℕ) :=
  ∃ y, run table x t=some y ∧ step table y=none

theorem finite (lo : 1≤p) (hi : p+2≤n) (hn : 6≤n) (ev : 2∣n) :
    ∃ k t, k≤p ∧ Longest n p k ∧ Route n p k ∧
      run table (candidate n p) t=some (endConfig (n+2*k)) ∧ HaltAt (candidate n p) t := by
  obtain ⟨k,h⟩ := complete lo hi hn ev
  obtain ⟨t,_,g⟩ := h.finish
  exact ⟨k,t,h.maximal.1.bound,h.maximal,h,g,_,g,dead _ _ _⟩

end TM17.Rung
#print axioms TM17.Rung.complete
#print axioms TM17.Rung.realizes
#print axioms TM17.Rung.finite
