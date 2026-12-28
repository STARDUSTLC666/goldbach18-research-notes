import Meet64
/-! Exact finite tests of contradictions at two specified times, for every
completion of a partial transition table. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Goldbach18.Rule64
open Cross49 Rise56 Seed54 Patch60 Masks61
variable {k p q n a b m : ℕ} {P : Plan} {w : Word} {z : Fin 18}

lemma trimNil {x : Bits} (eq : ∀ i : ℕ, x[i]?.getD false = false) : trim x=[] := by
  induction x with
  | nil => rfl
  | cons u y ih =>
    have h : u=false := eq 0
    have t := ih (fun i => eq (i+1))
    rw [trim,h,t]
    rfl

lemma trimEq {x y : Bits} (eq : ∀ i : ℕ, x[i]?.getD false = y[i]?.getD false) :
    trim x = trim y := by
  induction x generalizing y with
  | nil => exact (trimNil (fun i => (eq i).symm)).symm
  | cons u x ih =>
    cases y with
    | nil => exact trimNil eq
    | cons w y =>
      have h : u=w := eq 0
      have t : trim x = trim y := ih (fun i => eq (i+1))
      rw [trim,trim,h,t]

theorem canonEq {t u : Tape k} (eq : view t = view u) :
    canonical t=canonical u := by
  have h : t.s=u.s := congrArg Prod.fst eq
  have g : t.here=u.here := congrArg (fun c : Config k => c.2 0) eq
  have l : trim t.left=trim u.left := trimEq
    (fun i => congrArg (fun c : Config k => c.2 (.negSucc i)) eq)
  have r : trim t.right=trim u.right := trimEq
    (fun i => congrArg (fun c : Config k => c.2 (.ofNat (i+1))) eq)
  unfold canonical
  rw [h,g,l,r]

def miss (A : Machine 18) (p q n a b m : ℕ) : Bool :=
  if n ≤ m then true else
    match snap A 14 p q (n-m) with
    | none => false
    | some t => decide (canonical t ≠ canonical (pairTape 14 a b [] []))

def verify (P : Plan) (p q n a b m : ℕ) : Bool :=
  let A := machine (Change62.partialWord P)
  match snap A 14 p q n with
  | none => false
  | some t => decide (1≤p ∧ 2≤q ∧ 1≤a ∧ 2≤b ∧ snap A 14 a b m=some t ∧
      (Change62.ClashAt p q n a b m ∨ (p+q)%2≠(a+b)%2 ∨ (p=a ∧ q=b ∧ n≠m) ∨
       (Through p q a b ∧ miss A p q n a b m=true)))

theorem sound (h : w ∈ space P) (ok : verify P p q n a b m=true) :
    ¬Valid (machine w) 14 z := by
  intro v
  have promote {p q n : ℕ} {t : Tape 18}
      (g : snap (machine (Change62.partialWord P)) 14 p q n=some t) :
      run (machine w) (pair 14 p q) n=some (view t) :=
    (Change62.covered h).run (correct g)
  simp only [verify] at ok
  split at ok
  · contradiction
  next t ht =>
    obtain ⟨hp,hq,ha,hb,g,bad⟩ := of_decide_eq_true ok
    have r := promote ht
    have s := promote g
    rcases bad with c|u|⟨rfl,rfl,d⟩|⟨through,d⟩
    · exact Change62.conflict v hp hq ha hb c r s
    · by_cases e : (p+q)%2=1
      · exact Change62.conflict v hp hq ha hb ⟨.inr e,.inl u⟩ r s
      exact Change62.conflict v ha hb hp hq ⟨.inr (by omega),.inl (Ne.symm u)⟩ s r
    · exact d (unique_time v hp hq r s)
    obtain ⟨lt,f⟩ := forcedTime v hp hq ha hb r s through
    unfold miss at d
    rw [ite_eq_right (Nat.not_le.mpr lt)] at d
    split at d
    · contradiction
    next y hy =>
      have eq := Option.some.inj ((promote hy).symm.trans f)
      apply of_decide_eq_true d
      apply canonEq
      rwa [view_pairTape allZero_nil allZero_nil]

end Goldbach18.Rule64
#print axioms Goldbach18.Rule64.trimNil
#print axioms Goldbach18.Rule64.trimEq
#print axioms Goldbach18.Rule64.canonEq
#print axioms Goldbach18.Rule64.sound
