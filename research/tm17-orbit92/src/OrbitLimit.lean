import OrbitResult
/-! The first bad row is a sharp cut. Even accidental visits to a
successful larger even candidate are impossible anywhere in the run. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 7000
namespace TM17.Orbit

theorem skip (i k : ℕ) (l : Bits) :
    (zero i l)[i+k]?.getD false=l[k]?.getD false := by
  induction i with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih =>
    rw [Nat.succ_add]
    exact ih

theorem near (p i : ℕ) : (view (drift p i)).2 (.negSucc i) = true := by
  let l := true::true::false::back p []
  change (zero i l)[i]?.getD false=true
  exact skip i 0 l

theorem far {i j : ℕ} (p : ℕ) (h : i<j) :
    (view (drift p j)).2 (.negSucc i) ≠ true := by
  change (zero j (true::true::false::back p []))[i]?.getD false≠true
  intro a
  rcases (read_rep _ _ _ _).mp a with ⟨_,no⟩|⟨no,_⟩
  · contradiction
  omega

theorem disjoint {p i j : ℕ} (large : 99≤p) :
    view (drift 97 i) ≠ view (drift p j) := by
  intro e
  have eq : i=j := by
    rcases lt_trichotomy i j with h|h|h
    · exact (far p h (by rw [←e];exact near 97 i)).elim
    · exact h
    exact (far 97 h (by rw [e];exact near p j)).elim
  subst j
  have b := congrArg (fun c : Config 17 => c.2 (.negSucc (i+101))) e
  change (zero i (true::true::false::back 97 []))[i+101]?.getD false=
    (zero i (true::true::false::back p []))[i+101]?.getD false at b
  rw [skip,skip] at b
  have y : (one (p+1) [false,false])[98]?.getD false=true :=
    (read_rep _ _ _ _).mpr (.inl ⟨by omega,rfl⟩)
  change false=(one (p+1) [false,false])[98]?.getD false at b
  exact (by decide : false≠true) (b.trans y)

theorem noLater {n : ℕ} (lo : 100≤n) (even : 2∣n) (t : ℕ) :
    run table (blank 3) t ≠ some (row n) := by
  intro g
  obtain ⟨k,_,toLast,endgame⟩ := fate (by omega : 6≤n) even
  let u := t+time n k
  let m := n+2*k
  have atLast : run table (blank 3) u = some (row m) := by
    rw [show u=t+time n k from rfl,run_add,g]
    exact toLast
  change ((m-1).Prime ∧ ∀ i, run table (row m) (escapeTime m+i)=some (view (drift (m-1) i))) ∨
    (¬(m-1).Prime ∧ 0<cycleTime m ∧ run table (row m) (cycleTime m)=some (row m)) at endgame
  rcases endgame with ⟨_,dr⟩|⟨_,pos,loop⟩
  · have never : run table (blank 3) (12209236+(u+escapeTime m)) =
        some (view (drift (m-1) 12209236)) := by
      rw [Nat.add_comm 12209236,Nat.add_assoc,run_add,atLast,Option.bind_some]
      exact dr _
    rw [finalRun] at never
    exact disjoint (by unfold m;omega) (Option.some.inj never)
  have twice : run table (blank 3) (u+cycleTime m)=some (row m) := by
    rw [run_add,atLast,Option.bind_some]
    exact loop
  exact distinct (show u<u+cycleTime m by omega) (atLast.trans twice.symm)

theorem noSolutionEntry {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 98≤p+q) (even : 2∣p+q) (t : ℕ) :
    run table0 (blank 0) t ≠ some (atPair p q) := by
  rw [show (blank 0 : Config 17)=lift (blank 3) from rfl,liftRun,←exactPair]
  intro seen
  have arrived : run table (blank 3) t = some (input p q) := by
    have inv : ∀ c : Option (Config 17), (c.map lift).map lift=c := by
      rintro (_|⟨s,y⟩)
      · rfl
      change some (switch (switch s),y)=_
      rw [twice]
    have eq := congrArg (Option.map lift) seen
    rw [inv] at eq
    change _ = ((some (input p q)).map lift).map lift at eq
    rwa [inv] at eq
  apply noLater (n:=p+q+2) (by omega) (by omega) (t+passTime p q)
  rw [run_add,arrived,Option.bind_some,row,show p+q+2-3=p+q-1 by omega]
  exact accept hp hq

theorem sharp (n : ℕ) (start : 6≤n) (even : 2∣n) :
    (∃ p q t, p.Prime ∧ q.Prime ∧ p+q=n ∧ run table0 (blank 0) t=some (atPair p q))
      ↔ n<98 := by
  constructor
  · rintro ⟨p,q,t,a,b,rfl,r⟩
    by_contra! bad
    exact noSolutionEntry a b bad even t r
  intro small
  let i := (n-6)/2
  have fact := completeRows i (by unfold i;omega)
  dsimp only at fact
  rw [show 6+2*i=n by unfold i;omega] at fact
  exact ⟨A n,C n,_,fact.1,fact.2.1,fact.2.2.1,fact.2.2.2.2.1⟩

end TM17.Orbit
#print axioms TM17.Orbit.noLater
#print axioms TM17.Orbit.noSolutionEntry
#print axioms TM17.Orbit.sharp
