import Rule64
import Ascent64
/-! A second checker. It requires only a pair of final snapshots, together
with tests of the abstract inputs and their proposed meeting times. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 7000
namespace Goldbach18.Rule64
open Cross49 Patch60 Masks61

variable {k p q a b n m : ℕ} {M : Machine k} {o z : Fin k} {x : Config k}
    {A : Machine 18} {e : Fin 18 → Fin k} {P : Plan} {w : Word}

def Early (p q n a b m : ℕ) : Prop :=
  (p+q=a+b ∧ a≤p ∧ Gap p q a ∧ n < m + bill (p-a) p q) ∨
  (p+q < a+b ∧ (Gap (a+b-2) 2 a ∨ Silent a b) ∧ n < m + crossing p q a b)

instance (p q n a b m : ℕ) : Decidable (Early p q n a b m) := by
  unfold Early;infer_instance

theorem notEarly (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b)
    (r : run M (pair o p q) n=some x) (s : run M (pair o a b) m=some x) :
    ¬ Early p q n a b m := by
  rintro (⟨eq,h,g,t⟩|⟨h,g,t⟩)
  · exact Nat.not_lt.mpr (meetingCost v hq ha h eq g r s).1 t
  exact Nat.not_lt.mpr (acrossMeeting v hp hq ha hb h g r s).2.1 t

def audit (A : Machine 18) (p q n a b m : ℕ) : Bool :=
  match snap A 14 p q n with
  | none => false
  | some t => decide (1≤p ∧ 2≤q ∧ 1≤a ∧ 2≤b ∧ snap A 14 a b m=some t ∧
      (compatible p q a b=false ∨ Early p q n a b m ∨ Early a b m p q n))

theorem auditSound (h : Extends A M e) (ok : audit A p q n a b m=true) :
    ¬ Valid M (e 14) z := by
  intro v
  simp only [audit] at ok
  split at ok
  · contradiction
  next t ht =>
    obtain ⟨hp,hq,ha,hb,g,bad⟩ := of_decide_eq_true ok
    have r : run M (pair (e 14) p q) n=some (lift e (view t)) := h.run (correct ht)
    have s : run M (pair (e 14) a b) m=some (lift e (view t)) := h.run (correct g)
    rcases bad with c|c|c
    · have good := (classify v hp hq ha hb).mp ⟨n,m,_,r,s⟩
      rw [c] at good
      contradiction
    · exact notEarly v hp hq ha hb r s c
    exact notEarly v ha hb hp hq s r c

theorem auditSpace {z : Fin 18} (h : w ∈ space P)
    (ok : audit (machine (Change62.partialWord P)) p q n a b m=true) :
    ¬Valid (machine w) 14 z :=
  auditSound (Change62.covered h) ok

end Goldbach18.Rule64
#print axioms Goldbach18.Rule64.notEarly
#print axioms Goldbach18.Rule64.auditSound
#print axioms Goldbach18.Rule64.auditSpace
