import PatchList60
/-! A missing action in a partial table is a wildcard for
extension. Any two existing runs that meet still meet after arbitrary
extension and consistent state relabelling, including noninjective maps. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace Goldbach18.Patch60
open Seed54 Cross49
variable {j k p q n a b m : ℕ} {A : Machine j} {M : Machine k} {o : Fin j}
  {z : Fin k} {e : Fin j → Fin k} {x y : Config j}

def lift (e : Fin j → Fin k) (x : Config j) : Config k := (e x.1,x.2)

def Extends (A : Machine j) (M : Machine k) (e : Fin j → Fin k) : Prop :=
  ∀ s b w d t, act A s b=some (w,d,t) → act M (e s) b=some (w,d,e t)

theorem Extends.step (h : Extends A M e) (u : Goldbach18.step A x=some y) :
    Goldbach18.step M (lift e x)=some (lift e y) := by
  obtain ⟨⟨w,d,t⟩,a,rfl⟩ := Option.map_eq_some_iff.mp u
  have b := h x.1 (x.2 0) w d t a
  unfold Goldbach18.step
  change (act M (e x.1) (x.2 0)).map _=_
  rw [b]
  rfl

theorem Extends.run (h : Extends A M e) (u : Goldbach18.run A x n=some y) :
    Goldbach18.run M (lift e x) n=some (lift e y) := by
  induction n generalizing y with
  | zero => cases Option.some.inj u; rfl
  | succ n ih =>
    change (Goldbach18.run A x n).bind _=some y at u
    obtain ⟨w,m,f⟩ := Option.bind_eq_some_iff.mp u
    change (Goldbach18.run M (lift e x) n).bind _=_
    rw [ih m]
    exact h.step f

theorem Extends.excluded (h : Extends A M e)
    (passed : check A o o (.meet p q n a b m)=true) : ¬Valid M (e o) z := by
  intro v
  simp only [check] at passed
  split at passed
  · contradiction
  next t ht =>
    obtain ⟨hp,hq,s,ha,hb,c,r⟩ := of_decide_eq_true passed
    exact collide v hp hq (silent.mp s) ha hb c
      (show Goldbach18.run M (pair (e o) p q) n=some (lift e (view t)) from h.run (correct ht))
      (h.run (correct r))

def encode : Option (Move 18) → ℕ
  | none => 0
  | some (w,d,t) => 4*t.val + 2*d.toNat + w.toNat + 1

theorem encoding (u : Option (Move 18)) : decode (encode u)=u ∧ encode u ≤ 72 := by
  rcases u with _|⟨w,d,t⟩
  · decide
  cases w <;> cases d <;> fin_cases t <;> decide +kernel

theorem anyR1 (u : Option (Move 18)) :
    let T := table ⟨14,70,22,encode u⟩
    act T 7 false=some (true,false,17) ∧ act T 17 false=some (true,false,5) ∧
    act T 17 true=u ∧ ¬Valid T 14 0 := by
  have all : ∀ n ∈ List.range 73, Code.mk 14 70 22 n ∈ codes := by decide +kernel
  exact ⟨rfl,rfl,(encoding u).1,noValid (all _ (List.mem_range.mpr (Nat.lt_succ_of_le (encoding u).2)))⟩

end Goldbach18.Patch60
#print axioms Goldbach18.Patch60.Extends.run
#print axioms Goldbach18.Patch60.Extends.excluded
#print axioms Goldbach18.Patch60.anyR1
