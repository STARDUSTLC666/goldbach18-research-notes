import SeedCycle62
/-! Erasing a separator by a rightward 1 followed by a rightward
1-preserving circuit is forbidden at a periodic frontier. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9000
namespace Goldbach18.Seed62
open Twin33 Seed54 Cross49 Rise56 Seed59 Unit50 Seed60
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}
variable {s r h a' : Fin k}

inductive Straight (M : Machine k) : Fin k → Fin k → ℕ → Prop
  | nil (s : Fin k) : Straight M s s 0
  | snoc {s r h : Fin k} {n : ℕ} (a : Straight M s r n)
      (e : act M r true=some (true,true,h)) : Straight M s h (n+1)

lemma Straight.add (g : Straight M s h n) (f : Straight M h r t) :
    Straight M s r (n+t) := by
  induction f with
  | nil => exact g
  | snoc _ e ih => exact .snoc ih e

lemma Straight.mult (g : Straight M s s n) (d : ℕ) : Straight M s s (n*d) := by
  induction d with
  | zero => exact .nil _
  | succ d ih => rw [Nat.mul_succ]; exact ih.add g

def slide (x : Config k) (n : ℕ) (s : Fin k) : Config k :=
  (s,fun j => x.2 (j+n))

lemma fresh_slide (f : Fresh x) : Fresh (slide x n s) :=
  fun _ _ => f _ (by omega)

lemma advance (x : Config k) (f : Fresh x) (n : ℕ) (s r : Fin k) :
    move (slide x n s) true 1 r=slide x (n+1) r := by
  refine Prod.ext rfl ?_
  funext j
  simp only [move,slide]
  split
  · exact (f _ (by omega)).symm
  rw [show j+1+↑n=j+↑(n+1:ℕ) by omega]

lemma gapAdvance (h : act M s false=some (true,true,r)) (f : Fresh x) :
    step M (punch (slide x n s) 0)=some (slide x (n+1) r) := by
  unfold step
  change (act M s false).map _=_
  rw [h,Option.map_some]
  apply congrArg some
  change move (punch (slide x n s) 0) true 1 r=_
  rw [←advance x f n s r]
  refine Prod.ext rfl ?_
  funext j
  simp only [move,punch]
  split <;> simp_all

theorem Straight.visit (g : Straight M s r n) (v : Visit M (ray o) (p+1) t x)
    (eq : x.1=s) : Visit M (ray o) (↑(p+n:ℕ)+1) (t+n) (slide x n r) := by
  have f := (both v).1
  induction g with
  | nil =>
    rw [show slide x 0 s=x from Prod.ext eq.symm (by funext i;simp [slide])]
    exact v
  | @snoc h r n _ e ih =>
    have a := onward ih e
    rw [advance x f] at a
    rw [←Nat.add_assoc,←Nat.add_assoc]
    exact a

theorem Straight.walk (g : Straight M s r n) (f : Fresh x) :
    run M (slide x a s) n=some (slide x (a+n) r) := by
  induction g with
  | nil => rfl
  | @snoc h r n _ e ih =>
    change (run M _ _).bind _=_
    rw [ih]
    change step M (slide x (a+n) h)=_
    unfold step
    rw [fresh_slide f 0 le_rfl]
    change (act M h true).map _=_
    rw [e,Option.map_some]
    exact congrArg some (advance x f (a+n) h r)

theorem reject {w : Fin k} (v : Valid M o z) (hp : 1 ≤ p) (h : Front M o p s)
    (g : Straight M s s n) (pos : 0 < n)
    (erase : act M s false=some (true,true,r)) (path : Straight M r w b) (u : Straight M w w n) : False := by
  obtain ⟨t,x,l,a⟩ := h
  obtain ⟨f,q⟩ := both l
  have a₁ := gapAdvance (n:=0) erase f
  rw [show slide x 0 s=x from Prod.ext a.symm (by funext i;simp [slide])] at a₁
  have left : run M (stream o p) (t+1+(b+n))=some (slide x (1+(b+n)) w) := by
    rw [run_add,succ_run q a₁]
    exact (path.add u).walk f
  have mid := succ_run (both (g.visit l a)).2 (gapAdvance erase f)
  have right : run M (stream o (p+n)) (t+n+1+b)=some (slide x (n+1+b) w) := by
    rw [run_add,mid]
    exact path.walk f
  rw [show t+n+1+b=t+1+(b+n) by omega,show n+1+b=1+(b+n) by omega] at right
  have := (aligned v hp (Nat.le_add_right p n) right left).1
  have := Nat.le_mul_of_pos_right (p+n-p) (show 0 < p+n+p+3 by omega)
  omega

end Goldbach18.Seed62
#print axioms Goldbach18.Seed62.Straight.visit
#print axioms Goldbach18.Seed62.Straight.walk
#print axioms Goldbach18.Seed62.reject
