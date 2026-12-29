import Gate98

set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace TM17.Gate98
open Bound16

def Fits (m : Machine 16) : Prop :=
  ∀ j : ℕ, ∃ t, t ≤ (test j).2.2 ∧
    run m (view (test j).1) t = some (view (test j).2.1)

def Sub (m m' : Machine 16) :=
  ∀ s b u, act m s b = some u → act m' s b = some u

theorem obs {x y : Tape 16} (h : view x = view y) : observed y x = true := by
  have a : x.s=y.s := congrArg Prod.fst h
  have b : x.here=y.here := congrFun (congrArg Prod.snd h) 0
  simp [observed,h,a,b]

theorem safe {m m' : Machine 16} (sub : Sub m m') {x y : Tape 16} {t n : ℕ}
    (bound : t ≤ n) (path : run m (view x) t = some (view y)) :
    scan m' y n x = true := by
  induction t generalizing n x with
  | zero =>
    have h : view x = view y := Option.some.inj path
    cases n <;> simp [scan,obs h]
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [show t+1 = 1+t by omega,run_add] at path
      change (step m (view x)).bind _ = _ at path
      obtain ⟨v,st,cont⟩ := Option.bind_eq_some_iff.mp path
      change (act m x.s x.here).map _ = some v at st
      obtain ⟨u,hu,eq⟩ := Option.map_eq_some_iff.mp st
      have mv : view (moveTape x u)=v := (moveTape_view x u).trans eq
      rw [←mv] at cont
      have fd : finiteStep m' x=some (moveTape x u) := by
        change (act m' x.s x.here).map _ = _
        rw [sub _ _ _ hu]
        rfl
      rw [scan,fd]
      exact Bool.or_eq_true_iff.mpr (Or.inr (ih (by omega) cont))

theorem passes {m m' : Machine 16} (sub : Sub m m') (g : Fits m) (j : ℕ) :
    pass m' j = true := by
  obtain ⟨t,l,e⟩ := g j
  exact safe sub l e

theorem slotInverse (s : Fin 16) (b : Bool) :
    (⟨(slot s b).val/2,by omega⟩ : Fin 16) = s ∧
      ((slot s b).val%2 == 1) = b := by
  revert s b
  decide +kernel

theorem slotUnique {s t : Fin 16} {b c : Bool} (eq : slot s b = slot t c) :
    s=t ∧ b=c := by
  have f := congrArg (fun j : Fin 32 => (⟨j.val/2,by omega⟩ : Fin 16)) eq
  have g := congrArg (fun j : Fin 32 => j.val%2 == 1) eq
  exact ⟨(slotInverse s b).1.symm.trans (f.trans (slotInverse t c).1),
    (slotInverse s b).2.symm.trans (g.trans (slotInverse t c).2)⟩

theorem gap {m : Machine 16} {g : Fin 3} (sub : Sub m (special g))
    (hole : Missing m) (valid : Fits m) : False := by
  obtain ⟨s,b,h⟩ := hole
  have z : Sub m (without (special g) (slot s b)) := by
    intro i a u ok
    have diff : slot i a ≠ slot s b := by
      intro e
      obtain ⟨rfl,rfl⟩ := slotUnique e
      rw [ok] at h
      contradiction
    cases a <;> simp [act, without,diff] <;> exact sub _ _ _ ok
  have a := passes z valid ((missCodes >>> (4*(32*g.val+(slot s b).val)))%16)
  rw [noHole] at a
  contradiction

theorem restore {d : Fin 32} {a : Fin 64}
    (h : act quotient16 ⟨d.val/2,by omega⟩ (d.val%2 == 1) = some (decode a)) :
    patched d a = quotient16 := by
  funext s
  apply Prod.ext
  · change (if slot s false = d then some (decode a) else _) = _
    split
    · rename_i e
      subst d
      rw [(slotInverse s false).1,(slotInverse s false).2] at h
      exact h.symm
    · rfl
  · change (if slot s true = d then some (decode a) else _) = _
    split
    · rename_i e
      subst d
      rw [(slotInverse s true).1,(slotInverse s true).2] at h
      exact h.symm
    · rfl

end TM17.Gate98
