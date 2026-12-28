import DriftGap59
/-! Translate the orbit of B on ones into a finite physical input. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Drift59
open Port56 Twin33 Cross48 Seed55 Strip58 Function
variable {g : Plug} {n : ℕ} {s : Fin 18} {i l h : ℤ}

theorem motion (hit : (follow (board g))^[n] s=1) :
    ∃ d, act (board g) s true=some (true,d,follow (board g) s) ∧
      speed (board g) s=dir d := by
  have ne : follow (board g) s ≠ s := by
    intro e
    have fix : IsFixedPt (follow (board g)) s := e
    have z : s=1 := (fix.iterate n).eq.symm.trans hit
    subst s
    exact (by decide : (6:Fin 18)≠1) e
  unfold speed follow
  unfold follow at ne
  generalize act (board g) s true = a at ne ⊢
  rcases a with _|⟨b,d,t⟩
  · exact (ne rfl).elim
  cases b
  · exact (ne rfl).elim
  exact ⟨d,rfl,rfl⟩

theorem recover (hit : (follow (board g))^[n] s=1)
    (inside : ∀ t < n, l ≤ i+travel (board g) s t ∧ i+travel (board g) s t ≤ h) :
    Line (board g) l h s i 1 (i+travel (board g) s n) := by
  induction n generalizing s i with
  | zero =>
    rw [iterate_zero_apply] at hit
    subst s
    rw [travel,add_zero]
    exact .refl _ _
  | succ n ih =>
    obtain ⟨d,z,v⟩ := motion hit
    have w := inside 0 (by omega)
    rw [travel,add_zero] at w
    rw [iterate_succ_apply] at hit
    rw [travel,← add_assoc]
    refine .next w.1 w.2 z (by rw [v]) (ih hit ?_)
    intro t ht
    have b := inside (t+1) (by omega)
    rwa [travel,←add_assoc] at b

theorem frontier (pr : Progress g) (hit : (follow (board g))^[n] 1=1)
    (pos : 0 < travel (board g) 1 n)
    (guard : ∀ t < n, -2 ≤ travel (board g) 1 t ∧
      travel (board g) 1 t < travel (board g) 1 n) : False := by
  let p := (travel (board g) 1 n).toNat + 1
  have hp : 2 ≤ p := by unfold p;omega
  have e : (p:ℤ)+1 = 2+travel (board g) 1 n := by unfold p;omega
  apply badGap pr hp
  rw [e]
  have w := recover (l:=0) (h:=p) (i:=2) hit (by
    intro t lt
    have := guard t lt
    omega)
  have a : act (board g) 14 true=some (true,true,17) := rfl
  have b : act (board g) 17 true=some (true,true,1) := rfl
  exact .next le_rfl (by omega) a rfl
    (.next (i:=1) (by decide) (by omega) b rfl w)

theorem saveB (pr : Progress g) (h : 1 < drift (board g) 1) :
    drift (board g) 1 < minimalPeriod (follow (board g)) 1 := by
  have pay := size (board g) 1
  generalize eq : minimalPeriod (follow (board g)) 1 = p at pay ⊢
  have hit : (follow (board g))^[p] 1=1 := by rw [←eq,iterate_minimalPeriod]
  by_contra! big
  have lo : 1 < p := by omega
  unfold drift at big
  rw [eq] at big
  have w : (p:ℤ) ≤ travel (board g) 1 p := by
    cases p with
    | zero => omega
    | succ n =>
      have := bound (board g) (follow (board g) 1) n
      rw [travel,show speed (board g) 1=1 from rfl] at big ⊢
      omega
  apply frontier pr hit (by omega)
  intro t lt
  have f := add (board g) 1 t (p-t)
  rw [Nat.add_sub_of_le lt.le] at f
  have u := bound (board g) ((follow (board g))^[t] 1) (p-t)
  have v := bound (board g) 1 t
  omega

end Goldbach18.Drift59
#print axioms Goldbach18.Drift59.recover
#print axioms Goldbach18.Drift59.frontier
#print axioms Goldbach18.Drift59.saveB
