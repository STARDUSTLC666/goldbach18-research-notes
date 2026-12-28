import BootMinimum60
/-! Appending one state to the unchanged 17 rows cannot repair the seed. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Goldbach18.Ignite60
open Compact60

def liftCfg (e : Fin 17 → Fin 18) (x : Config 17) : Config 18 := (e x.1, x.2)
def liftMove (e : Fin 17 → Fin 18) (u : Move 17) : Move 18 := (u.1,u.2.1,e u.2.2)

def unchanged (M : Machine 18) (e : Fin 17 → Fin 18) : Prop :=
  ∀ i b, act M (e i) b=(act Compact60.tm i b).map (liftMove e)

variable {M : Machine 18} {e : Fin 17 → Fin 18}

theorem unchanged.runMap (h : unchanged M e) (x : Config 17) (t : ℕ) :
    run M (liftCfg e x) t=(run Compact60.tm x t).map (liftCfg e) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run M (liftCfg e x) t).bind _ = ((run Compact60.tm x t).bind _).map _
    rw [ih]
    cases run Compact60.tm x t with
    | none => rfl
    | some y =>
      change step M (liftCfg e y)=(step Compact60.tm y).map (liftCfg e)
      unfold step
      change (act M (e y.1) (y.2 0)).map _ = ((act Compact60.tm y.1 (y.2 0)).map _).map _
      rw [h]
      cases act Compact60.tm y.1 (y.2 0) <;> rfl

theorem unchanged.notOld (h : unchanged M e) (he : Function.Injective e) {x : Config 17}
    (n : ¬reaches Compact60.tm x (pair 14 2 2)) (neq : x≠pair 14 2 2) (t : ℕ) :
    run M (liftCfg e x) t≠some (pair (e 14) 2 2) := by
  intro g
  rw [h.runMap] at g
  obtain ⟨y,a,b⟩ := Option.map_eq_some_iff.mp g
  have k : y=pair 14 2 2 := Prod.ext (he (congrArg Prod.fst b)) (congrArg (fun c : Config 18 => c.2) b)
  subst y
  cases t with
  | zero => exact neq (Option.some.inj a)
  | succ t => exact n ⟨t+1,by omega,a⟩

private theorem escape {z : Fin 18} {b d : Bool} (h : act M z false=some (b,d,z))
    (x : Config 18) (hx : x.1=z) (clear : ∀ j : ℤ, (if d then 0≤j else j≤0) → x.2 j=false)
    (t : ℕ) {y : Config 18} (r : run M x t=some y) : y.1=z := by
  induction t generalizing x with
  | zero => exact (Option.some.inj r) ▸ hx
  | succ t ih =>
    rw [Nat.add_comm,run_add] at r
    change (step M x).bind _ = _ at r
    have st : step M x=some (z,fun i =>
        let j := i+(if d then (1:ℤ) else -1)
        if j=0 then b else x.2 j) := by
      unfold step
      change (act M x.1 (x.2 0)).map _ = _
      rw [hx,clear 0 (by split <;> omega),h]
      rfl
    rw [st] at r
    refine ih (z,fun i => if i+(if d then 1 else -1)=0 then b else x.2 (i+(if d then 1 else -1))) rfl ?_ r
    intro j u
    cases d <;> simp only [Bool.false_eq_true,↓reduceIte] at u ⊢
    · rw [ite_eq_right (by omega)]; exact clear _ (by simp; omega)
    · rw [ite_eq_right (by omega)]; exact clear _ (by simp; omega)

theorem appendFails (h : unchanged M e) (he : Function.Injective e) (z : Fin 18)
    (fresh : ∀ i, e i≠z) (cover : ∀ q, q=z ∨ ∃ i, q=e i) (s : Fin 18) :
    ¬reaches M (blank s) (pair (e 14) 2 2) := by
  have old (i : Fin 17) (t : ℕ) : run M (blank (e i)) t≠some (pair (e 14) 2 2) := by
    apply h.notOld he (noBlank i)
    intro a
    have g := congrArg (fun c : Config 17 => c.2 0) a
    contradiction
  rintro ⟨t,ht,r⟩
  rcases cover s with d|⟨i,rfl⟩
  · subst s
    obtain ⟨n,rfl⟩ : ∃ n,t=1+n := ⟨t-1,by omega⟩
    have r' := r
    rw [run_add] at r'
    change (step M (blank z)).bind _ = _ at r'
    unfold step at r'
    change ((act M z false).map _).bind _ = _ at r'
    cases w : act M z false with
    | none => rw [w] at r'; contradiction
    | some u =>
      rcases u with ⟨b,d,q⟩
      rcases cover q with a|⟨i,rfl⟩
      · subst q
        exact fresh 14 (escape w _ rfl (fun _ _ => rfl) _ r)
      rw [w] at r'
      let j : ℤ := if d then -1 else 1
      have k : (fun x : ℤ => if x+(if d then 1 else -1)=0 then b else false) =
          (fun x => if b then decide (x=j) else false) := by
        funext x
        unfold j
        cases d <;> cases b <;> simp <;> omega
      change run M (e i,fun x : ℤ => if x+(if d then 1 else -1)=0 then b else false) n = _ at r'
      rw [k] at r'
      cases b with
      | false => exact old i n r'
      | true =>
        have v := noSingle i j
        rw [oneDot] at v
        refine h.notOld he v ?_ n r'
        intro eq
        have a := congrArg (fun c : Config 17 => c.2 0) eq
        have b := congrArg (fun c : Config 17 => c.2 1) eq
        simp [pair] at a b
        omega
  exact old i t r

end Goldbach18.Ignite60
#print axioms Goldbach18.Ignite60.appendFails
