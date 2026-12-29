import SpoolTail
/-! Exact time for an unrepresented input whose sum plus two is
composite. Timing recursion adapted from ReverseRow and ReverseSpec. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
namespace TM17.Spool
variable {n t u : ℕ} {x : Config 17}
def HaltAt (x : Config 17) (t : ℕ) :=
  ∃ y, run table x t=some y ∧ step table y=none

theorem tooLate (h : HaltAt x t) (hu : t<u) : run table x u=none := by
  obtain ⟨z,here,dead⟩ := h
  have a : run table x (t+1)=none := by rw [run_add,here];exact dead
  rw [show u=t+1+(u-(t+1)) by omega,run_add,a];rfl

theorem unique (h : HaltAt x t) (g : HaltAt x u) : t=u := by
  rcases lt_trichotomy t u with lt|eq|gt
  · obtain ⟨z,e,_⟩ := g
    rw [tooLate h lt] at e
    contradiction
  · exact eq
  obtain ⟨z,e,_⟩ := h
  rw [tooLate g gt] at e
  contradiction

def total (q : ℕ) : ℕ → ℕ
  | 0 => endCost q
  | i+1 => (if (i+2).Prime then rightTime (i+2) q else leftTime (i+2))+total (q+1) i

theorem timedMiss (q i : ℕ) (hq : 2≤q) (bad : ¬Has (i+1+q))
    (comp : ¬(i+1+q+2).Prime) :
    Go table (total q i) (pair (i+1) q [false] []) (stop (i+1+q+2) [] []) := by
  induction i generalizing q with
  | zero =>
    rw [show 0+1+q+2=q+3 by omega] at comp ⊢
    exact terminal comp [] []
  | succ i ih =>
    have eq : i+1+1+q=i+1+(q+1) := by omega
    have b := bad
    rw [eq] at b comp ⊢
    have tail := ih (q+1) (by omega) b comp
    rw [total]
    by_cases pr : (i+2).Prime
    · rw [ite_eq_left pr]
      have miss : ¬q.Prime := fun h => bad ⟨_,_,pr,h,rfl⟩
      exact (badRight pr hq miss [false] []).plus tail
    rw [ite_eq_right pr]
    exact (badLeft (by omega) pr q [false] []).plus tail

def clock (n : ℕ) := 2*n+9+total 2 (n-3)

theorem stopClock (hn : 4≤n) (bad : ¬Has n) (comp : ¬(n+2).Prime) :
    run table (seed n) (clock n)=some (view (stop (n+2) [] [])) := by
  have path := timedMiss 2 (n-3) (by omega) (by rwa [show n-3+1+2=n by omega])
    (by rwa [show n-3+1+2=n by omega])
  rw [show n-3+1+2=n by omega,show n-3+1=n-2 by omega] at path
  rw [clock,run_add,boot hn]
  exact iterate_sound path

theorem clockIff (hn : 4≤n) (bad : ¬Has n) (comp : ¬(n+2).Prime) :
    HaltAt (seed n) t ↔ t=clock n := by
  have h : HaltAt (seed n) (clock n) := ⟨_,stopClock hn bad comp,dead _ _ _⟩
  exact ⟨fun v => unique v h,fun e => e.symm ▸ h⟩

theorem evenMiss (hn : 4≤n) (ev : 2∣n) (bad : ¬Has n) :
    HaltAt (seed n) t ↔ t=clock n := by
  refine clockIff hn bad ?_
  intro h
  have := h.eq_two_or_odd
  omega

theorem oddTest (t : ℕ) :
    HaltAt (seed 23) t ↔ t=38308 := by
  have bad : ¬Has 23 := by
    rintro ⟨a,b,ha,hb,e⟩
    have ea := ha.eq_two_or_odd
    have eb := hb.eq_two_or_odd
    have notPrime : ¬Nat.Prime 21 := by decide
    rcases (show a=21 ∨ b=21 by omega) with rfl|rfl
    · exact notPrime ha
    exact notPrime hb
  rw [clockIff (by decide) bad (by decide),show clock 23=38308 by decide +kernel]

end TM17.Spool
#print axioms TM17.Spool.evenMiss
#print axioms TM17.Spool.oddTest
