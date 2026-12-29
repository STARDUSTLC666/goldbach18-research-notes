import LatchSlot
/-! Necessity for the actual first O0, via a bounded certificate.
The check and its soundness lemma adapt R90 RelayUnique. -/
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 40000
namespace TM17.Latch

def looks (x : Config 17) := decide
  (x.1=1 ∧ x.2 0=false ∧ x.2 1=true ∧ x.2 11=true ∧ x.2 12=false ∧ x.2 (-88)=true)

def avoids (f : Free) : ℕ → Tape 17 → Bool
  | 0,x => !looks (view x)
  | n+1,x => !looks (view x) && match finiteStep (fill f) x with
    | none => true
    | some y => avoids f n y

def source := output 89 9 [] []
def target := view (point 88 10 [] [])

theorem checked : ∀ b d : Bool, ∀ s : Fin 17,
    ¬Repair (some (b,d,s)) → avoids (some (b,d,s)) 224 source=true := by
  unfold Repair; decide +kernel

theorem shows : looks target=true := by decide +kernel

theorem firstMove (m : Machine 17) (x : Tape 17) :
    run m (view x) 1=(finiteStep m x).map view := by
  change (act m x.s x.here).map _=((act m x.s x.here).map (moveTape x)).map view
  cases act m x.s x.here with
  | none => rfl
  | some v => exact congrArg some (moveTape_view x v).symm

theorem sound {f : Free} {n t : ℕ} {x : Tape 17}
    (h : avoids f n x=true) (le : t≤n) :
    run (fill f) (view x) t≠some target := by
  induction n generalizing t x with
  | zero =>
    rw [show t=0 by omega]
    change some (view x)≠some target
    rw [avoids] at h
    intro e
    rw [Option.some.inj e,shows] at h
    contradiction
  | succ n ih =>
    rw [avoids,Bool.and_eq_true] at h
    obtain ⟨bad,rest⟩ := h
    cases t with
    | zero =>
      change some (view x)≠some target
      intro e
      rw [Option.some.inj e,shows] at bad
      contradiction
    | succ t =>
      rw [show t+1=1+t by omega,run_add,firstMove]
      cases e : finiteStep (fill f) x with
      | none => simp
      | some y =>
        rw [e] at rest
        exact ih (x:=y) rest (by omega)

theorem required {f : Free} {t : ℕ} (le : t≤224)
    (h : run (fill f) (view source) t=some target) : Repair f := by
  by_contra bad
  have cert : avoids f 224 source=true := by
    rcases f with _|⟨b,d,s⟩
    · rfl
    exact checked b d s bad
  exact sound cert le h

theorem localIff (f : Free) :
    (∃ t≤224, run (fill f) (view source) t=some target) ↔ Repair f := by
  constructor
  · rintro ⟨t,b,h⟩
    exact required b h
  intro ok
  have u : extra f≤2 := by unfold extra;split <;> omega
  exact ⟨_,by omega,iterate_sound (cross ok (by decide : 2≤89) 9 [] [])⟩

theorem universal (f : Free) :
    (∀ p q : ℕ, p.Prime → 3≤q → ¬q.Prime → ∀ l r : Bits, ∃ t≤2*p+46,
       run (fill f) (view (output p q l r)) t=some (view (point (p-1) (q+1) l r))) ↔
      Repair f := by
  constructor
  · intro h
    exact (localIff f).mp (h 89 9 (by decide) (by decide) (by decide) [] [])
  intro ok p q hp _ _ l r
  have u : extra f≤2 := by unfold extra;split <;> omega
  exact ⟨_,by omega,iterate_sound (cross ok hp.two_le q l r)⟩

theorem fromSix :
    ∃ t, ∀ f, run (fill f) (seed 6) t=some (view source) ∧
      ((∃ i≤224, run (fill f) (seed 6) (t+i)=some target) ↔ Repair f) := by
  obtain ⟨_,_,_,t,_,_,h⟩ := falseStop
  refine ⟨t,?_⟩
  intro f
  have g : run (fill f) (seed 6) t=some (view source) := (h f).1
  refine ⟨g,?_⟩
  simp only [run_add (fill f) (seed 6) t,g,Option.bind_some]
  exact localIff f

end TM17.Latch
#print axioms TM17.Latch.checked
#print axioms TM17.Latch.localIff
#print axioms TM17.Latch.universal
#print axioms TM17.Latch.fromSix
