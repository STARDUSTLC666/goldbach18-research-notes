import FlowPulse60
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow60
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58 Flow59
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}



lemma slow (a : 5≤p) : 60 < Flow36.cost p := by
  obtain ⟨n,rfl⟩ : ∃ n, p=n+5 := ⟨p-5,by omega⟩
  have u : rotate 0 0 (n+3)≠0 := by rw [rotate];omega
  have v : rotate 1 0 (n+2)≠0 := by rw [rotate,rotate];omega
  rw [Flow36.cost,show n+5-1=n+4 by omega,Flow36.laps,ite_eq_right u,
    Flow36.laps,ite_eq_right v,Flow36.laps,Flow36.moves,Flow36.moves,Flow36.moves,Flow36.moves]
  split <;> omega

lemma wait_four (q : ℕ) : Flow40.ticks 4 q = 60 := by
  rw [Flow40.ticks,ite_eq_right (show Contact36.cut 4≠0 by decide)]
  rfl

/-- A failed attempt takes at least sixty steps. Equality identifies
the size four first block uniquely, independently of the other block. -/
theorem least_time (a : 2≤p) (b : 2≤q) (d : ¬Flow40.tests p q) :
    60 ≤ Flow40.ticks p q ∧ (Flow40.ticks p q = 60 ↔ p=4) := by
  rcases lt_trichotomy p 4 with u|u|u
  · have v : Contact36.cut p=0 := by interval_cases p <;> decide
    have w : Contact36.cut q≠0 := fun h => d ⟨v,h⟩
    have r : 4 ≤ q := by
      by_contra! h
      interval_cases q <;> exact w (by decide)
    have m : 36 ≤ Flow36.cost q := by
      rcases r.eq_or_lt with h|h
      · rw [←h]; decide
      have := slow h;omega
    have n : 11 ≤ Flow36.cost p := by interval_cases p <;> decide
    rw [Flow40.ticks,ite_eq_left v,ite_eq_right w]
    omega
  · rw [u,wait_four];simp
  have := (slow u).trans (Flow44.tick_longer p q)
  omega

/-- The first rise after a pair is the one exactly five steps
before the next pair. If a test succeeds, no such rise remains. -/
theorem earliest (v : Reached t (pair p q) c) (a : 1≤p) (b : 2≤q)
    (w : t ≤ i) (g : Rise (c-1) i) :
    2≤p ∧ ¬Flow40.tests p q ∧ t+Flow40.ticks p q ≤ i+5 := by
  have f := counted g w
  rw [sensor v,show c-1-c= -1 by omega] at f
  have e : 1 ≤ spark (journal (pair p q) (-1) (Flow40.march p q)) := by
    rcases le_total (Flow40.march p q) (i+1-t) with z|z
    · rw [stable a b z] at f;omega
    exact (show 1 ≤ spark (journal (pair p q) (-1) (i+1-t)) by omega).trans (spark_mono _ _ z)
  have h : 2≤p := by
    by_contra! x
    rw [show p=1 by omega,Flow40.march,journal] at e
    exact Nat.not_succ_le_zero _ e
  have r : ¬Flow40.tests p q := by
    intro y
    rw [Flow40.advance h,ite_eq_left y,add_zero,(good_visits h b y).1,
      spark_add,spark_idle] at e
    exact Nat.not_succ_le_zero _ e
  refine ⟨h,r,?_⟩
  by_cases y : i<t+Flow40.ticks p q
  · obtain ⟨j,l,z,u,k,_⟩ := exact_phase v h b r
    have s : pulse (c-1) t (Flow40.ticks p q)=1 := by
      rw [sensor v,show c-1-c= -1 by omega,(miss_visits h b r).1,missWord,
        spark_add,spark_idle]
      rfl
    rw [Flow59.unique w y l (by omega) g ⟨u,k⟩ s,z]
  omega

theorem gap (v : Reached t (pair p q) c) (a : 1≤p) (b : 2≤q)
    (w : t ≤ i) (g : Rise (c-1) i) :
    t+55 ≤ i ∧ (i=t+55 → p=4) := by
  obtain ⟨h,r,d⟩ := earliest v a b w g
  obtain ⟨l,m⟩ := least_time h b r
  exact ⟨by omega,fun _ => m.mp (by omega)⟩
end New18.Room.Flow60

#print axioms New18.Room.Flow60.least_time
#print axioms New18.Room.Flow60.earliest
#print axioms New18.Room.Flow60.gap
