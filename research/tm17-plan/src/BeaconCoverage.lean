import BeaconPlan
/-! The exact exceptional set for every schedule and a computable
single-input construction. No hypothesis on Goldbach is used. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Beacon.Plan
variable (f : ℕ → Bool) {j k m t : ℕ}

/-- A row on the schedule. It may not actually be visited if a previous row halts. -/
def Chosen (n : ℕ) : Prop := ∃ i, line f i=n

theorem increasing (h : j≤k) : line f j ≤ line f k := by
  induction k with
  | zero => rw [show j=0 by omega]
  | succ k ih =>
    by_cases p : j=k+1
    · rw [p]
    have := growth f k
    have := ih (by omega)
    omega

theorem chosenNext (j : ℕ) :
    Chosen f (line f j + 2) ↔ ¬wide f (line f j)=true := by
  constructor
  · rintro ⟨k,e⟩ h
    have later : j<k := by
      by_contra! h'
      have := increasing f h'
      omega
    have g := increasing f (show j+1≤k by omega)
    rw [stepLine,ite_eq_left h] at g
    omega
  · intro h
    exact ⟨j+1,by rw [stepLine,ite_eq_right h]⟩

theorem span (lo : 6≤m) (ev : 2∣m) :
    Chosen f m ∨ ∃ j, line f j+2=m ∧ wide f (line f j)=true ∧ line f (j+1)=m+2 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases base : m=6
    · exact .inl ⟨0,base.symm⟩
    rcases ih (m-2) (by omega) (by omega) (by omega) with ⟨i,e⟩|⟨i,_,_,e⟩
    · by_cases h : wide f (line f i)=true
      · exact .inr ⟨i,by omega,h,by rw [stepLine,ite_eq_left h];omega⟩
      exact .inl ⟨i+1,by rw [stepLine,ite_eq_right h];omega⟩
    exact .inl ⟨i+1,by omega⟩

theorem badLarge (h : Bad m) : 10≤m ∧ 2∣m := by
  obtain ⟨lo,⟨a,e⟩,no⟩ := h
  have h4 : m≠4 := fun eq => no 2 2 (by decide) (by decide) (by omega)
  have h6 : m≠6 := fun eq => no 3 3 (by decide) (by decide) (by omega)
  have h8 : m≠8 := fun eq => no 3 5 (by decide) (by decide) (by omega)
  omega

/-- A bad m forces m−4 onto every schedule. Skipping it would require
a prime m−5 or m−3, which would immediately represent m. -/
theorem forced (h : Bad m) : Chosen f (m-4) := by
  obtain ⟨lo,ev⟩ := badLarge h
  rcases span f (by omega : 6≤m-4) (by omega) with yes|⟨i,e,b,_⟩
  · exact yes
  rcases (wideIff f _).mp b with p|⟨p,_⟩
  · exact (h.2.2 _ 5 p (by decide) (by omega)).elim
  exact (h.2.2 _ 3 p (by decide) (by omega)).elim

/-- Complete classification for an arbitrary selection predicate.
The two constant policies have disjoint exceptional sets. -/
theorem classify (h : Bad m) : Chosen f m ↔
    ((m-1).Prime ∧ f m=true) ∨ ¬((m-1).Prime ∨ (m+1).Prime ∧ f (m+2)=true) := by
  obtain ⟨lo,_⟩ := badLarge h
  obtain ⟨i,e⟩ := forced f h
  have g : wide f (line f i)=true ↔ ((m-1).Prime ∧ f m=true) := by
    rw [wideIff,show line f i+3=m-1 by omega,show line f i+4=m by omega]
    exact ⟨fun a => a.resolve_left (fun p => h.2.2 _ 3 p (by decide) (by omega)),Or.inr⟩
  by_cases next : wide f (line f i)=true
  · exact iff_of_true ⟨i+1,by rw [stepLine,ite_eq_left next];omega⟩ (Or.inl (g.mp next))
  have eq : line f (i+1)=m-2 := by rw [stepLine,ite_eq_right next];omega
  have q : Chosen f m ↔ ¬wide f (line f (i+1))=true := by
    rw [← chosenNext f,show line f (i+1)+2=m by omega]
  rw [q,wideIff,show line f (i+1)+1=m-1 by omega,
    show line f (i+1)+3=m+1 by omega,show line f (i+1)+4=m+2 by omega]
  exact ⟨Or.inr,fun a => a.resolve_left (fun p => next (g.mpr p))⟩

theorem constantFalse (h : Bad m) :
    Chosen (fun _ => false) m ↔ ¬(m-1).Prime := by
  simp [classify _ h]

theorem constantTrue (h : Bad m) :
    Chosen (fun _ => true) m ↔ (m-1).Prime ∨ ¬(m+1).Prime := by
  rw [classify _ h]
  by_cases p : (m-1).Prime <;> simp [p]

theorem budget (hit : HaltAt0 (start f) t) :
    ∃ n, Bad n ∧ Chosen f n ∧ n≤t := by
  obtain ⟨k,b,_,low⟩ := timed f hit
  exact ⟨_,b,⟨k,rfl⟩,by omega⟩

theorem chosenIff :
    (∃ t, HaltAt0 (start f) t) ↔ ∃ n, Bad n ∧ Chosen f n := by
  constructor
  · rintro ⟨t,hit⟩
    obtain ⟨n,b,c,_⟩ := budget f hit
    exact ⟨n,b,c⟩
  · rintro ⟨n,b,⟨k,e⟩⟩
    refine (searchIff f).mpr ⟨k,?_⟩
    rw [e]
    rintro ⟨p,q,hp,hq,eq⟩
    exact b.2.2 p q hp hq eq

theorem pureIff :
    (∃ t, HaltAt0 (start (fun _ => false)) t) ↔ ∃ n, Bad n ∧ ¬(n-1).Prime := by
  rw [chosenIff]
  exact exists_congr (fun _ => and_congr_right (fun h => constantFalse h))

theorem lookaheadIff :
    (∃ t, HaltAt0 (start (fun _ => true)) t) ↔
      ∃ n, Bad n ∧ ((n-1).Prime ∨ ¬(n+1).Prime) := by
  rw [chosenIff]
  exact exists_congr (fun _ => and_congr_right (fun h => constantTrue h))

/-- Only pairs whose two primes both lack a prime two places before
them can switch the auxiliary bit to false. Bounds ensure decidability. -/
def marked (n : ℕ) : Bool :=
  decide (∀ i : Fin (n+1), i.val.Prime → (n-i.val).Prime →
    (i.val-2).Prime ∨ (n-i.val-2).Prime)

theorem markedIff (n : ℕ) : marked n=true ↔
    ∀ p q : ℕ, p.Prime → q.Prime → p+q=n → (p-2).Prime ∨ (q-2).Prime := by
  rw [marked,decide_eq_true_eq]
  constructor
  · intro all p q hp hq e
    have g := all ⟨p,by omega⟩ hp
    change (n-p).Prime → (p-2).Prime ∨ (n-p-2).Prime at g
    rw [show n-p=q by omega] at g
    exact g hq
  intro all i hp hq
  exact all _ _ hp hq (by omega)

theorem markedExample : marked 12=true ∧ Has 12 :=
  ⟨by decide +kernel,5,7,by decide,by decide,rfl⟩

theorem badMarked (h : Bad m) : marked m=true :=
  (markedIff _).mpr (fun p q hp hq e => (h.2.2 p q hp hq e).elim)

theorem markedNext (h : Bad m) (u : marked (m+2)=true) : Bad (m+2) := by
  obtain ⟨lo,ev⟩ := badLarge h
  refine ⟨by omega,⟨m/2+1,by omega⟩,?_⟩
  intro p q hp hq e
  have a := hp.two_le
  have b := hq.two_le
  rcases (markedIff _).mp u p q hp hq e with x|x
  · exact h.2.2 _ _ x hq (by omega)
  exact h.2.2 _ _ hp x (by omega)

/-- Every bad m is itself on the schedule or is immediately followed
by another bad even number on the schedule. This need not capture the
least counterexample. -/
theorem covered (h : Bad m) :
    Chosen marked m ∨ (Bad (m+2) ∧ Chosen marked (m+2)) := by
  obtain ⟨lo,ev⟩ := badLarge h
  by_cases p : (m-1).Prime
  · exact Or.inl ((classify marked h).mpr (Or.inl ⟨p,badMarked h⟩))
  rcases span marked (by omega : 6≤m) ev with yes|⟨i,e,b,u⟩
  · exact Or.inl yes
  have hh := (wideIff marked _).mp b
  rw [show line marked i+1=m-1 by omega,show line marked i+4=m+2 by omega] at hh
  exact Or.inr ⟨markedNext h (hh.resolve_left p).2,i+1,u⟩

theorem singleIff : (∃ t, HaltAt0 (start marked) t) ↔ ∃ n, Bad n := by
  rw [chosenIff]
  constructor
  · rintro ⟨n,b,_⟩
    exact ⟨n,b⟩
  rintro ⟨n,b⟩
  rcases covered b with yes|both
  · exact ⟨n,b,yes⟩
  exact ⟨n+2,both⟩

theorem singleSpec :
    ((∃ t, HaltAt0 (start marked) t) ↔ (∃ n, Bad n)) ∧
      (∀ t, HaltAt0 (start marked) t → ∃ n, Bad n ∧ n≤2*t+4) := by
  refine ⟨singleIff,fun t hit => ?_⟩
  obtain ⟨m,b,_,le⟩ := budget _ hit
  exact ⟨m,b,by omega⟩

end TM17.Beacon.Plan
#print axioms TM17.Beacon.Plan.classify
#print axioms TM17.Beacon.Plan.pureIff
#print axioms TM17.Beacon.Plan.lookaheadIff
#print axioms TM17.Beacon.Plan.markedExample
#print axioms TM17.Beacon.Plan.covered
#print axioms TM17.Beacon.Plan.singleSpec
