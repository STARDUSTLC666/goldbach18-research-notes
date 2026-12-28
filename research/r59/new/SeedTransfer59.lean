import SeedJoint57
/-! Cut off a right-infinite tape after the last retained cell.
The cut can move in either direction as the head travels. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Seed59
open Twin33 Seed54 Cross49 Rise56
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}

def cut (x : Config k) (r : ℤ) : Config k :=
  (x.1,fun i => if i ≤ r then x.2 i else false)

def stream (o : Fin k) (p : ℕ) : Config k :=
  (o,fun i => decide (0 ≤ i ∧ i ≠ (p:ℤ)+1))

lemma finite (o : Fin k) (p q : ℕ) :
    cut (stream o p) (p+q+2) = pair o p q := by
  refine Prod.ext rfl ?_
  funext i
  change (if i ≤ (p:ℤ)+q+2 then decide (0 ≤ i ∧ i ≠ (p:ℤ)+1) else false) = _
  split
  · simp only [pair,decide_eq_decide];omega
  · exact (decide_eq_false (by omega)).symm

lemma commute (x : Config k) (r : ℤ) (h : 0 ≤ r) (v : Bool) (d : ℤ) (s : Fin k) :
    move (cut x r) v d s = cut (move x v d s) (r-d) := by
  refine Prod.ext rfl ?_
  funext i
  simp only [move,cut]
  split_ifs <;> first | rfl | omega

lemma next {r : ℤ} {v d : Bool} {s : Fin k} (h : 0 ≤ r) (w : Twin33.read M x = some (v,d,s)) :
    step M (cut x r) = some (cut (move x v (dir d) s) (r-dir d)) := by
  have eq : Twin33.read M (cut x r)=some (v,d,s) := by
    simpa only [Twin33.read,cut,ite_eq_left h] using w
  unfold step
  unfold Twin33.read act at eq
  dsimp only
  rw [eq]
  exact congrArg some (commute _ _ h _ _ _)

theorem transfer (g : run M x n=some y) :
    ∃ i : ℤ, -(n:ℤ) ≤ i ∧ i ≤ n ∧
      ∀ r : ℤ, (n:ℤ) ≤ r → run M (cut x r) n=some (cut y (r-i)) := by
  induction n generalizing x with
  | zero =>
    cases Option.some.inj g
    exact ⟨0,by omega,by omega,by intro r _;rw [sub_zero];rfl⟩
  | succ n ih =>
    obtain ⟨v,d,s,w,f⟩ := Twin33.peel g
    obtain ⟨i,l,h,P⟩ := ih f
    have := dir_bound d
    refine ⟨dir d+i,by omega,by omega,?_⟩
    intro r u
    rw [Nat.add_comm n 1,run_add]
    change (step M (cut x r)).bind _ = _
    rw [next (by omega) w,show r-(dir d+i)=r-dir d-i by omega]
    exact P _ (by omega)

lemma lift {r : ℤ} (g : run M (cut x r) n=some y) (wide : (n:ℤ) ≤ r) :
    ∃ z, run M x n=some z := by
  induction n generalizing x r with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨v,d,s,w,f⟩ := Twin33.peel g
    have ok : Twin33.read M x=some (v,d,s) := by
      simpa only [Twin33.read,cut,ite_eq_left (show 0 ≤ r by omega)] using w
    have := dir_bound d
    rw [commute _ _ (by omega)] at f
    obtain ⟨z,h⟩ := ih f (by omega)
    refine ⟨z,?_⟩
    rw [Nat.add_comm n 1,run_add]
    change (step M x).bind _ = _
    unfold step
    unfold Twin33.read act at ok
    dsimp only
    rw [ok]
    exact h

theorem total (v : Valid M o z) (pr : p.Prime) (n : ℕ) :
    ∃ y, run M (stream o p) n=some y := by
  let Q := 2*(n+2)
  have high : 2 ≤ Q := by unfold Q;omega
  have np : ¬Q.Prime := by
    intro P
    rcases (Nat.dvd_prime P).mp (show 2 ∣ Q from dvd_mul_right _ _) with e|e <;>
      unfold Q at * <;> omega
  obtain ⟨t,pos,g⟩ := (v.updates p Q pr.two_le high).2 (fun t => np t.2)
  have := pr.two_le
  have cost := prime_step v pr high (by omega) (by omega) pos g
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (show n ≤ t by unfold Q at *;omega)
  rw [e,run_add,←finite] at g
  obtain ⟨_,w,_⟩ := Option.bind_eq_some_iff.mp g
  exact lift w (by unfold Q;omega)

end Goldbach18.Seed59
#print axioms Goldbach18.Seed59.transfer
#print axioms Goldbach18.Seed59.total

