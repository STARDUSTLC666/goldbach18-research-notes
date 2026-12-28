import DriftPanel59
/-! A return cycle through R cannot be a pure right sweep.
At exactly the cycle length the first gap would halt with too many
ones on its left. No primality decision is used. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Drift59
open Function Port56
variable {g : Plug} {n : ℕ}

lemma velRight {s : Fin 18}
    (hit : (follow (board g))^[n] s = 17)
    (pos : 0 ≤ speed (board g) s) :
    act (board g) s true = some (true,true,follow (board g) s) := by
  have ne : follow (board g) s ≠ s := by
    intro e
    have fix : IsFixedPt (follow (board g)) s := e
    have z : s=17 := (fix.iterate n).eq.symm.trans hit
    subst s
    exact (by decide : (1:Fin 18)≠17) e
  unfold speed at pos
  unfold follow at ne ⊢
  generalize act (board g) s true = a at pos ne ⊢
  rcases a with _|⟨b,d,t⟩
  · exact (ne rfl).elim
  cases b
  · exact (ne rfl).elim
  cases d
  · exact ((by decide : ¬(0:ℤ) ≤ -1) pos).elim
  rfl

theorem driftRight {s : Fin 18} (hit : (follow (board g))^[n] s = 17)
    (near : (n:ℤ) ≤ travel (board g) s n + 1) (l r : Bits) :
    Go (board g) n (R s l (one n r)) (R 17 (one n l) r) := by
  induction n generalizing s l with
  | zero =>
    rw [iterate_zero_apply] at hit
    subst s
    rfl
  | succ n ih =>
    rw [travel] at near
    have h := bound (board g) (follow (board g) s) n
    have z := velRight hit (by omega)
    have := speedBound (board g) s
    rw [iterate_succ_apply] at hit
    have v := ih hit (by omega) (true::l)
    have w := (Go.stepR z l (one n r)).plus v
    unfold one at w
    rw [rep_push] at w
    exact w.time (by omega)

theorem wrong (pr : Progress g) (lo : 1 ≤ n)
    (hit : (follow (board g))^[n] 17 = 17)
    (near : (n:ℤ) ≤ travel (board g) 17 n + 1) : False := by
  let r := false :: one 3 [false]
  have a := Go.stepR (show act (board g) 14 true = some (true,true,17) from rfl)
    [false] (one n r)
  have b := driftRight hit near [true,false] r
  let x := view (R (17:Fin 18) (one n [true,false]) r)
  have path : run (board g) (pair 14 n 2) (1+n) = some x := by
    rw [← view_pairTape allZero_nil allZero_nil]
    exact iterate_sound (a.plus b)
  have stop : step (board g) x = none := rfl
  obtain ⟨w,e⟩ := pr.finish lo le_rfl path stop
  have z := congrFun (congrArg Prod.snd e) (-2)
  have bit : x.2 (-2) = true := by
    change (one n [true,false])[1]?.getD false = true
    unfold one
    rw [rep_push]
    cases n with
    | zero => omega
    | succ => rfl
  rw [bit] at z
  simp [output] at z

theorem saveTwo (pr : Progress g) (hd : 1 < drift (board g) 17) :
    drift (board g) 17 + 2 ≤ minimalPeriod (follow (board g)) 17 := by
  have step := size (board g) 17
  generalize eq : minimalPeriod (follow (board g)) 17 = p at step ⊢
  have pos : 1 ≤ p := by omega
  have hit : (follow (board g))^[p] 17 = 17 := by rw [←eq, iterate_minimalPeriod]
  have lim : ¬(p:ℤ) ≤ travel (board g) 17 p + 1 := wrong pr pos hit
  unfold drift
  rw [eq]
  cases p with
  | zero => omega
  | succ n =>
    have lo := bound (board g) (follow (board g) 17) n
    rw [travel] at lim ⊢
    rw [show speed (board g) 17=1 from rfl] at lim ⊢
    omega

end Goldbach18.Drift59
#print axioms Goldbach18.Drift59.driftRight
#print axioms Goldbach18.Drift59.wrong
#print axioms Goldbach18.Drift59.saveTwo
