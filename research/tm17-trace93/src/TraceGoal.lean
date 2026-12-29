import TraceWitness
/-! Only the equivalence below with a prefix restriction is established.
The unrestricted official target is copied for a definitional check.
https://www.goldbach.tech/api/task?lemma=L-goldbach-tm-goldbach17-blank-search -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace TM17.Trace93
open Shortcut (haltAt)

def PublicGoal : Prop := by
  exact (
    let Config := Fin 17 × (ℤ → Bool)
    let Move := Bool × Bool × Fin 17
    let Row := Option Move × Option Move
    let bad := fun (n : ℕ) =>
      4 ≤ n ∧ Even n ∧
        ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n
    ∃ M : Fin 17 → Row,
      let step := fun (c : Config) =>
        let row := M c.1
        ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
          let displacement : ℤ := if right then 1 else -1
          (q, fun i =>
            let j := i + displacement
            if j = 0 then bit else c.2 j)
      let initial : Config := (0, fun _ => false)
      let run := fun (t : ℕ) =>
        Nat.rec (motive := fun _ => Option Config) (some initial)
          (fun _ previous => previous.bind step) t
      let haltAt := fun (t : ℕ) =>
        ∃ c : Config, run t = some c ∧ step c = none
      ((∃ t : ℕ, haltAt t) ↔ (∃ n : ℕ, bad n)) ∧
      (∀ t : ℕ, haltAt t → ∃ n : ℕ, bad n ∧ n ≤ 2 * t + 4)
  )

theorem matchesGoal : PublicGoal ↔ ∃ m : Machine 17, Correct m 0 := Iff.rfl

def swap04 (i : Fin 17) := if i=0 then (4:Fin 17) else if i=4 then 0 else i
def norm (r : Machine 17) : Machine 17 :=
  let row := fun s b => (act r (swap04 s) b).map (fun z => (z.1,z.2.1,swap04 z.2.2))
  fun s => (row s false,row s true)

theorem liveRel : rename swap04 (norm silent) silent := by
  unfold rename;decide +kernel

theorem stopRel : rename swap04 (norm stop) stop := by
  unfold rename;decide +kernel

theorem normalize {m r : Machine 17} {u : Fin 17 → Fin 17} {a : Fin 17} {n : ℕ}
    (g : rename u m r) (h : Matches r a n) : Matches m (u a) n := by
  intro i l
  have b := h i l
  unfold ink at *
  rw [show (blank (u a) : Config 17)=lift u (blank a) by rfl, renamedRun g]
  cases e : run r (blank a) i with
  | none => rw [e] at b;contradiction
  | some x =>
    rw [e, Option.bind_some] at b
    rw [Option.map_some, Option.bind_some]
    change Option.map _ (act m (u x.1) (x.2 0))=_
    rw [g]
    rw [Option.map_map]
    exact b

theorem exactBlank (d : ℕ) :
    (∃ m : Machine 17, Matches m 0 d ∧ ∃ t, haltAt m (blank 0) t)
      ↔ d≤1024 := by
  constructor
  · rintro ⟨m,h,g⟩
    exact (genuineMaximum d).mp ⟨m,0,h,g⟩
  · intro l
    refine ⟨norm stop,?_,1024,(renamedHalt (s:=4) stopRel).mpr realStop⟩
    exact normalize (a:=4) stopRel (fun i hi => stopWord i (by omega))

theorem liveWord : Matches (norm silent) 0 1025 := normalize liveRel silentWord
theorem neverStops (t : ℕ) : ¬haltAt (norm silent) (blank 0) t :=
  fun h => noSilent t ((renamedHalt (s:=4) liveRel).mp h)

theorem mustChange {m : Machine 17} (g : Timing m 0) (halts : ∃ t, haltAt m (blank 0) t) :
    ∃ i, i<207 ∧ ink m 0 i≠some (observation i) := by
  by_contra! h
  exact noTimedHalt (beginsOf (n:=207) h le_rfl) g halts

theorem prefixIff :
    (∃ m : Machine 17, Matches m 0 207 ∧ Correct m 0) ↔ ¬∃ n, Bad n := by
  constructor
  · rintro ⟨_,h,g⟩
    exact necessary (beginsOf h le_rfl) g
  intro good
  refine ⟨norm silent,fun i hi => liveWord i (by omega),?_,?_⟩
  · exact iff_of_false (by rintro ⟨t,g⟩;exact neverStops t g) good
  · exact fun t h => (neverStops t h).elim

theorem conditionalEquivalence :
    (∃ m : Machine 17, Matches m 0 207 ∧ Correct m 0) ↔
      ∀ n : ℕ, 4≤n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n := by
  rw [prefixIff]
  constructor
  · intro h n l even
    by_contra! bad
    exact h ⟨n,l,even,bad⟩
  · rintro g ⟨n,l,e,b⟩
    obtain ⟨p,q,a,c,f⟩ := g n l e
    exact b p q a c f

end TM17.Trace93
#print axioms TM17.Trace93.matchesGoal
#print axioms TM17.Trace93.exactBlank
#print axioms TM17.Trace93.mustChange
#print axioms TM17.Trace93.conditionalEquivalence
