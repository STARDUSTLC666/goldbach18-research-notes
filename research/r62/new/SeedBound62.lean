import SeedRibbon62
/-! A periodic scan cannot replace its first zero by a one and
then enter any other eventual rightward scan of ones. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9000
namespace Goldbach18.Seed62
open Twin33 Seed54 Cross49 Rise56 Seed59 Unit50 Seed60
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}
variable {s r h : Fin k}

theorem forbidden (v : Valid M o z) (hp : 1 ≤ p) (f : Front M o p s)
    (g : Straight M s s n) (pos : 0 < n)
    (erase : act M s false=some (true,true,r)) (path : Straight M r h b)
    (u : Straight M h h t) (pos' : 0 < t) : False := by
  apply reject v hp f (g.mult t) (Nat.mul_pos pos pos') erase path
  rw [Nat.mul_comm]
  exact u.mult n

theorem lane {d : ℕ → Fin k} (u : ∀ i, i < t → act M (d i) true=some (true,true,d (i+1)))
    (start : ℕ) (e : start+b ≤ t) : Straight M (d start) (d (start+b)) b := by
  induction b with
  | zero => exact .nil _
  | succ b ih =>
    rw [←Nat.add_assoc]
    exact .snoc (ih (by omega)) (u _ e)

theorem bound (v : Valid M o z) (hp : 1 ≤ p) (f : Front M o p s)
    (g : Straight M s s n) (pos : 0 < n)
    {d : ℕ → Fin k} (erase : act M s false=some (true,true,d 0))
    (u : ∀ i, i < t → act M (d i) true=some (true,true,d (i+1))) : t < k := by
  have diff (i j : ℕ) (lt : i < j) (le : j ≤ t) (same : d i=d j) : False := by
    have a := lane u 0 (b:=i) (by omega)
    rw [zero_add] at a
    have c := lane u i (b:=j-i) (by omega)
    rw [show i+(j-i)=j by omega,←same] at c
    exact forbidden v hp f g pos erase a c (by omega)
  have inj : Function.Injective (fun i : Fin (t+1) => d i.val) := by
    intro a b eq
    rcases lt_trichotomy a.val b.val with h|h|h
    · exact (diff _ _ h (by omega) eq).elim
    · exact Fin.ext h
    exact (diff _ _ h (by omega) eq.symm).elim
  have := Fintype.card_le_of_injective _ inj
  simpa using this

theorem cycleOnly (v : Valid M o z) (hp : 1 ≤ p) (f : Front M o p s)
    (g : Straight M s s n) (pos : 0 < n)
    (u : Straight M r r t) (pos' : 0 < t) : act M s false ≠ some (true,true,r) :=
  fun erase => forbidden v hp f g pos erase (.nil _) u pos'

theorem strongCycle (v : Valid M o z) (hp : 2 ≤ p) (f : Front M o p s)
    (g : Straight M s s n) (pos : 0 < n) : Strong M s := by
  obtain ⟨_,_,l,e⟩ := f
  exact strong v hp (show p < p+n by omega) ⟨_,_,l,e⟩ ⟨_,_,g.visit l e,rfl⟩

end Goldbach18.Seed62
#print axioms Goldbach18.Seed62.forbidden
#print axioms Goldbach18.Seed62.bound
#print axioms Goldbach18.Seed62.cycleOnly
#print axioms Goldbach18.Seed62.strongCycle
