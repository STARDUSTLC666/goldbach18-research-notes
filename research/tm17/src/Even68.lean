import Twelve68
/-! Composite inputs with smallest prime factor 2. Suppress the
controller transitions to certify that the first block cannot return
to the entry state before reaching J0. This yields non-reachability,
even if an arbitrary number of iterations is allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Up

def bare : Hooks where
  d0 := none
  j0 := none
  n0 := none
  o := (none,none)
  p := (none,none)
  q := (none,none)

abbrev partialCore := core (built bare)

/-- Every defined move of the isolated engine bypasses state N. -/
lemma noEntry : ∀ (s : Fin 17) (b : Bool), act partialCore s b=none ∨
    (act machine s b=act partialCore s b ∧
      (act partialCore s b).map (fun m => m.2.2) ≠ some 13) := by decide +kernel

variable {x y z : Config 17}

lemma transferStep (h : step partialCore x=some y) :
    step machine x=some y ∧ y.1 ≠ 13 := by
  obtain ⟨⟨w,d,u⟩,e,rfl⟩ := Option.map_eq_some_iff.mp h
  change act partialCore x.1 (x.2 0)=some (w,d,u) at e
  rcases noEntry x.1 (x.2 0) with a|⟨a,b⟩
  · rw [a] at e;contradiction
  constructor
  · unfold step
    change (act machine x.1 (x.2 0)).map _=_
    rw [a,e]
    rfl
  · rw [e] at b
    change u≠13
    exact fun eq => b (congrArg some eq)

lemma transfer {t : ℕ} (h : run partialCore x t=some y) :
    run machine x t=some y ∧ (0<t → y.1≠13) := by
  induction t generalizing y with
  | zero => exact ⟨h,by omega⟩
  | succ t ih =>
    change (run partialCore x t).bind (step partialCore)=some y at h
    obtain ⟨u,p,f⟩ := Option.bind_eq_some_iff.mp h
    have ⟨g,b⟩ := transferStep f
    change (run machine x t).bind (step machine)=some y ∧ _
    rw [(ih p).1]
    exact ⟨g,fun _ => b⟩

def OnlyEntry (M : Machine 17) (x : Config 17) : Prop :=
  ∀ n y, run M x n=some y → y.1=13 → y=x

theorem isolate {t : ℕ} (h : run partialCore x t=some z)
    (back : step machine z=some x) : OnlyEntry machine x := by
  have period : run machine x (t+1)=some x := by
    change (run machine x t).bind (step machine)=_
    rw [(transfer h).1]
    exact back
  intro n y g entry
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases early : n ≤ t
    · by_cases pos : 0 < n
      · have path := h
        rw [←Nat.add_sub_of_le early,run_add] at path
        obtain ⟨u,v,_⟩ := Option.bind_eq_some_iff.mp path
        have ⟨f,ne⟩ := transfer v
        rw [g] at f
        exact (ne pos ((congrArg Prod.fst (Option.some.inj f)).symm.trans entry)).elim
      rw [show n=0 by omega] at g
      exact (Option.some.inj g).symm
    obtain ⟨m,eq⟩ : ∃ m,n=t+1+m := ⟨n-(t+1),by omega⟩
    rw [eq,run_add,period] at g
    exact ih m (by omega) g

lemma smallest {p : ℕ} (hp : 4 ≤ p) (even : 2 ∣ p) : p.minFac=2 :=
  le_antisymm (Nat.minFac_le_of_dvd (by decide) even)
    (Nat.minFac_prime (by omega)).two_le

lemma composite {p : ℕ} (hp : 4 ≤ p) (even : 2 ∣ p) : ¬p.Prime := by
  intro prime
  have := (smallest hp even).symm.trans prime.minFac_eq
  omega

/-- The partial computation reaches J at the gap in the second cell.
One more transition returns to exactly the original tape. -/
theorem evenBlock {p : ℕ} (hp : 4 ≤ p) (even : 2 ∣ p) (l r : Bits) :
    Run1 partialCore (seg p l r) (factorExit p 2 l r) ∧
      Go machine 1 (factorExit p 2 l r) (seg p l r) := by
  have g := compositeSeg bare (by omega : 2 ≤ p) (composite hp even) l r
  rw [smallest hp even] at g
  refine ⟨g,?_⟩
  obtain ⟨m,rfl⟩ : ∃ m,p=m+2 := ⟨p-2,by omega⟩
  rfl

theorem evenLoop {p : ℕ} (hp : 4 ≤ p) (even : 2 ∣ p) (q : ℕ) :
    reaches machine (pair 13 p q) (pair 13 p q) ∧ OnlyEntry machine (pair 13 p q) := by
  obtain ⟨⟨t,_,path⟩,last⟩ := evenBlock hp even [] (one (q+1) [false])
  have h : run partialCore (view (pairTape 13 p q [] [])) t=_ := iterate_sound path
  have b : step machine (view (factorExit p 2 [] (one (q+1) [false])))=some (view (pairTape 13 p q [] [])) := iterate_sound last
  rw [view_pairTape allZero_nil allZero_nil] at h b
  refine ⟨⟨t+1,by omega,?_⟩,isolate h b⟩
  change (run machine (pair 13 p q) t).bind (step machine)=_
  rw [(transfer h).1]
  exact b

theorem miss {M : Machine 17} {p q : ℕ} (hp : 1 ≤ p)
    (h : OnlyEntry M (pair 13 p q)) :
    ¬reaches M (pair 13 p q) (pair 13 (p-1) (q+1)) := by
  rintro ⟨t,_,path⟩
  have g := h t _ path rfl
  have a : (pair (13 : Fin 17) p q).2 p=true := by apply decide_eq_true;omega
  have b : (pair (13 : Fin 17) (p-1) (q+1)).2 p=false := by apply decide_eq_false;omega
  rw [g,a] at b
  contradiction

theorem evenFailure {p : ℕ} (hp : 4 ≤ p) (even : 2 ∣ p) (q : ℕ) :
    ¬reaches machine (pair 13 p q) (pair 13 (p-1) (q+1)) :=
  miss (by omega) (evenLoop hp even q).2

theorem bad : ¬pairRules machine 13 := by
  intro h
  have step4 := (h 4 2 (by decide) (by decide)).2 (by decide)
  exact evenFailure (p:=4) (by decide) (by decide) 2 step4

end TM17.Up
#print axioms TM17.Up.evenBlock
#print axioms TM17.Up.evenLoop
#print axioms TM17.Up.evenFailure
#print axioms TM17.Up.bad
