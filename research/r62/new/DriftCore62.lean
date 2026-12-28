import Check62
/-! Canonical empty left half, scanning 0, with a self-loop
moving left. Both possible writes give an infinite path. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
namespace Goldbach18.Drift62
open Cross49 Seed54 Patch60 Masks61 Change62
variable {k p q n : ℕ} {M : Machine k} {A : Machine 18} {e : Fin 18 → Fin k}
  {z : Fin k} {s : Start} {w : Word}

theorem forever {r : Fin k} {b : Bool} (h : act M r false=some (b,false,r))
    (u : Bits) (t : ℕ) :
    ∃ d, run M (view ⟨r,[],false,u⟩) t=some (view ⟨r,[],false,d⟩) := by
  induction t with
  | zero => exact ⟨u,rfl⟩
  | succ t ih =>
    obtain ⟨d,g⟩ := ih
    refine ⟨b::d,?_⟩
    change (run M _ t).bind _=_
    rw [g]
    have step' : iterate M ⟨r,[],false,d⟩ 1=some ⟨r,[],false,b::d⟩ := by
      change (act M r false).map _=_
      rw [h]
      rfl
    exact iterate_sound step'

local instance (p q : ℕ) : Decidable (Terminates p q) := by unfold Terminates; infer_instance

def drift (A : Machine 18) (p q n : ℕ) : Bool :=
  match snap A 14 p q n with
  | none => false
  | some t => decide (1≤p ∧ 2≤q ∧ Terminates p q ∧ t.left=[] ∧ t.here=false ∧
      (act A t.s false=some (true,false,t.s) ∨ act A t.s false=some (false,false,t.s)))

theorem excluded (h : Extends A M e) (ok : drift A p q n=true) : ¬Valid M (e 14) z := by
  intro v
  simp only [drift] at ok
  split at ok
  · contradiction
  next t ht =>
    obtain ⟨hp,hq,term,empty,zero,back⟩ := of_decide_eq_true ok
    obtain ⟨r,l,a,d⟩ := t
    dsimp only at empty zero back
    subst l a
    have u : run M (pair (e 14) p q) n=some (view ⟨e r,[],false,d⟩) := h.run (correct ht)
    obtain ⟨t,m,_,g⟩ := upper v hp hq term
    obtain ⟨j,_,hit⟩ := after (v.stops _) g u
    have loop : ∃ b, act M (e r) false=some (b,false,e r) := by
      rcases back with x|x
      · exact ⟨true,h _ _ _ _ _ x⟩
      exact ⟨false,h _ _ _ _ _ x⟩
    obtain ⟨b,x⟩ := loop
    obtain ⟨_,alive⟩ := forever x d (j+1)
    change (run M _ j).bind _=_ at alive
    rw [hit] at alive
    change step M (output z m)=_ at alive
    rw [v.stops] at alive
    contradiction

end Goldbach18.Drift62
#print axioms Goldbach18.Drift62.forever
#print axioms Goldbach18.Drift62.excluded
