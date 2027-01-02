import SwitchModes
/-! No duplicate configurations on the way to the first signal.
The two extreme modes give a halting decider and a periodic readout. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM104.Switch
open ZeroStart S
variable {m : Mode} {n t : ℕ} {y : Frame m}

theorem separated (h : First m n t y) (i j : ℕ) (ij : i<j) (jt : j≤t) :
    iter (step m) (input m n) i ≠ iter (step m) (input m n) j := by
  intro eq
  have g : iter (step m) (input m n) (i+(t-j))=some y := by
    rw [iter_add,eq,←iter_add,show j+(t-j)=t by omega]
    exact h.1
  obtain ⟨x,r,s⟩ := h.2.2 (i+(t-j)) (by omega)
  rw [g] at r
  exact s ((Option.some.inj r) ▸ h.2.1)

def Readout (n : ℕ) (y : Frame m) :=
  (y.2 2=false ↔ HasPair n) ∧
  (HasPair n → ∃ p q, best n p q ∧ y=view m (printed p q)) ∧
  (¬HasPair n → y=view m (exhausted n))

theorem read {ok : Bool} {z : Zipper S} (h : Answer n ok z)
    (b : (view m z).2 2=(!ok)) : Readout n (view m z) := by
  have e := answerIff h
  refine ⟨by rw [b,←e];cases ok <;> decide,?_,?_⟩
  · intro v
    have := e.mpr v
    subst ok
    obtain ⟨p,q,g,rfl⟩ : ∃ p q, best n p q ∧ z=printed p q := h
    exact ⟨p,q,g,rfl⟩
  · intro v
    have a : ok=false := Bool.eq_false_iff.mpr fun k => v (e.mp k)
    subst ok
    obtain ⟨_,rfl⟩ : ¬HasPair n ∧ z=exhausted n := h
    rfl

abbrev total := Mode.control true true

theorem halting16 (n : ℕ) (hn : 4≤n) :
    ∃ t y, First total n t y ∧ Stops (step total) (input total n) t ∧
      Readout (m:=total) n y := by
  obtain ⟨ok,z,t,h,_,_,all⟩ := synchronized n hn
  obtain ⟨g,w⟩ := all total
  exact ⟨t,_,g,((result h g).1 t).mpr ⟨by cases ok <;> rfl,rfl⟩,read h w⟩

theorem periodic15 (n : ℕ) (hn : 4≤n) :
    ∃ t y, First .small n t y ∧ TwoCycle .small y ∧ Readout (m:=.small) n y := by
  obtain ⟨ok,z,t,h,_,_,all⟩ := synchronized n hn
  obtain ⟨g,w⟩ := all .small
  exact ⟨t,_,g,(result h g).2.mpr rfl,read h w⟩
end TM104.Switch
#print axioms TM104.Switch.separated
#print axioms TM104.Switch.halting16
#print axioms TM104.Switch.periodic15
