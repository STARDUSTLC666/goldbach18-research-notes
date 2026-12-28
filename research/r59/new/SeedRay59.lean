import SeedDistinct59
/-! The pure front ray also has a nonrepeating orbit, including
arbitrarily many turns and rewrites. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Seed59
open Twin33 Seed54 Cross49 Rise56
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}


def plug (x : Config k) (r : ℤ) (q : ℕ) : Config k :=
  (x.1,fun i => if i ≤ r then x.2 i else decide (r+2 ≤ i ∧ i ≤ r+q+2))

lemma plug_ray (o : Fin k) (p q : ℕ) : plug (ray o) p q=pair o p q := by
  refine Prod.ext rfl ?_
  funext i
  simp only [plug,ray,pair]
  split <;> simp only [decide_eq_decide] <;> omega

lemma plug_commute (x : Config k) (r : ℤ) (q : ℕ) (h : 0 ≤ r)
    (v : Bool) (d : ℤ) (s : Fin k) :
    move (plug x r q) v d s = plug (move x v d s) (r-d) q := by
  refine Prod.ext rfl ?_
  funext i
  simp only [move,plug]
  split_ifs <;> first | rfl | omega | (simp only [decide_eq_decide];omega)

theorem plug_transfer (g : run M x n=some y) :
    ∃ i : ℤ, -(n:ℤ) ≤ i ∧ i ≤ n ∧
      ∀ (r : ℤ) (q : ℕ), (n:ℤ) ≤ r → run M (plug x r q) n=some (plug y (r-i) q) := by
  induction n generalizing x with
  | zero =>
    cases Option.some.inj g
    exact ⟨0,by omega,by omega,by intro r q _;rw [sub_zero];rfl⟩
  | succ n ih =>
    obtain ⟨v,d,s,w,f⟩ := Twin33.peel g
    obtain ⟨i,l,h,P⟩ := ih f
    have := dir_bound d
    refine ⟨dir d+i,by omega,by omega,?_⟩
    intro r q u
    have eq : Twin33.read M (plug x r q)=some (v,d,s) := by
      simpa only [Twin33.read,plug,ite_eq_left (show 0 ≤ r by omega)] using w
    have step' : step M (plug x r q)=some (plug (move x v (dir d) s) (r-dir d) q) := by
      unfold step
      unfold Twin33.read act at eq
      dsimp only
      rw [eq]
      exact congrArg some (plug_commute _ _ _ (by omega) _ _ _)
    rw [Nat.add_comm n 1,run_add]
    change (step M (plug x r q)).bind _ = _
    rw [step',show r-(dir d+i)=r-dir d-i by omega]
    exact P _ _ (by omega)

theorem ray_total (v : Valid M o z) (n : ℕ) : ∃ y, run M (ray o) n=some y := by
  obtain ⟨p,l,hp⟩ := Nat.exists_infinite_primes n
  obtain ⟨y,g⟩ := total v hp n
  obtain ⟨i,_,_,f⟩ := transfer g
  have eq : cut (stream o p) p=cut (ray o) p := by
    refine Prod.ext rfl ?_
    funext j
    simp only [cut,stream,ray]
    split
    · simp only [decide_eq_decide]
      omega
    rfl
  have a := f p (by omega)
  rw [eq] at a
  exact lift a (by omega)

theorem ray_injective (v : Valid M o z) : Function.Injective (run M (ray o)) := by
  intro n t e
  obtain ⟨y,g⟩ := ray_total v n
  obtain ⟨i,l,u,P⟩ := plug_transfer g
  obtain ⟨j,r,s,A⟩ := plug_transfer (e.symm.trans g)
  let D := 2*(n:ℤ)+2*t+6
  let p := (D+i).toNat
  let a := (D+j).toNat
  have w : Shared M o p 2 a 2 n t := by
    intro d
    have first := P p (2+d) (by unfold p D;omega)
    have second := A a (2+d) (by unfold a D;omega)
    rw [plug_ray,show (p:ℤ)-i=D by unfold p D;omega] at first
    rw [plug_ray,show (a:ℤ)-j=D by unfold a D;omega] at second
    exact ⟨_,first,second⟩
  have hp : 1 ≤ p := by unfold p D;omega
  have h := w.equal_sum v hp le_rfl (by unfold a D;omega) le_rfl
  obtain ⟨_,f,b⟩ := w 0
  rw [show a=p by omega] at b
  exact unique_time v hp (by omega) f b

end Goldbach18.Seed59
#print axioms Goldbach18.Seed59.ray_total
#print axioms Goldbach18.Seed59.ray_injective

