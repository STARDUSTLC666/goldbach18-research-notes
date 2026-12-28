import PatchLogic60
/-! A certificate specifies two meeting times or an actual halt and
a single coordinate disagreeing with the required unit output. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 15000
namespace Goldbach18.Patch60
open Seed54 Cross49
variable {k : ℕ} {M : Machine k} {o z : Fin k}

inductive Cert where
  | stop (p q n : ℕ) (i : ℤ)
  | meet (p q n a b m : ℕ)

def check (M : Machine k) (o z : Fin k) : Cert → Bool
  | .stop p q n i =>
    match snap M o p q n with
    | none => false
    | some t =>
      decide (1 ≤ p ∧ 2 ≤ q ∧ Silent p q ∧ act M t.s t.here=none ∧
        (t.s ≠ z ∨ (view t).2 i ≠ (output z (p+q)).2 i))
  | .meet p q n a b m =>
    match snap M o p q n with
    | none => false
    | some t =>
      decide (1 ≤ p ∧ 2 ≤ q ∧ Silent p q ∧ 1 ≤ a ∧ 2 ≤ b ∧
        Clash p q n a b m ∧ snap M o a b m = some t)

theorem reject (c : Cert) (ok : check M o z c=true) : ¬Valid M o z := by
  intro v
  cases c with
  | stop p q n i =>
    simp only [check] at ok
    split at ok
    · contradiction
    next t ht =>
      obtain ⟨hp,hq,u,e,bad⟩ := of_decide_eq_true ok
      have missing : step M (view t)=none := by
        apply Option.map_eq_none_iff.mpr
        exact e
      have y := wrongStop v hp hq (silent.mp u) (correct ht) missing
      rcases bad with d|d
      · exact d (congrArg Prod.fst y)
      exact d (congrFun (congrArg Prod.snd y) i)
  | meet p q n a b m =>
    simp only [check] at ok
    split at ok
    · contradiction
    next t ht =>
      obtain ⟨hp,hq,u,ha,hb,c,e⟩ := of_decide_eq_true ok
      exact collide v hp hq (silent.mp u) ha hb c (correct ht) (correct e)

/-- Indices are 2*state+readBit. Write and direction bits are
packed in that order from least significant. Code 0 is undefined. -/
structure Code where
  index : ℕ
  redirect : ℕ
  r0 : ℕ
  r1 : ℕ
  deriving DecidableEq

def decode : ℕ → Option (Move 18)
  | 0 => none
  | a+1 => some (decide (a%2=1),decide (a/2%2=1),⟨a/4%18,by omega⟩)

def move (c : Code) (i : Fin 18) (b : Bool) : Option (Move 18) :=
  if lt : i.val < 17 then
    if 2*i.val+b.toNat=c.index then decode c.redirect
    else (act Compact60.tm ⟨i.val,lt⟩ b).map (Ignite60.liftMove Fin.castSucc)
  else decode (if b then c.r1 else c.r0)

def table (c : Code) : Machine 18 := fun i => (move c i false,move c i true)

def test (e : Code × Cert) := check (table e.1) 14 0 e.2

theorem failed {L : List (Code × Cert)} (h : L.all test=true) {d : Code}
    (member : d ∈ L.map Prod.fst) : ¬Valid (table d) 14 0 := by
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp member
  exact reject _ (List.all_eq_true.mp h e m)

end Goldbach18.Patch60
#print axioms Goldbach18.Patch60.reject
#print axioms Goldbach18.Patch60.failed
