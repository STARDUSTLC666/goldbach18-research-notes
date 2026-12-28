import SeedFront62
/-! A pair of local excursions may run for different lengths. If
they coalesce without ever reading to the left of the test window,
one can reuse their certificate with any left exterior. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9000
namespace Goldbach18.Seed62
open Twin33 Seed54 Cross49 Rise56 Seed59 Unit50 Seed60
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}
variable {s : Fin k} {w w' : Config k}

/-- The left edge starts at coordinate i relative to the head,
ends at j, and is never passed by a read. -/
inductive Rightward (M : Machine k) : Config k → ℤ → ℕ → Config k → ℤ → Prop
  | done (x : Config k) (i : ℤ) : Rightward M x i 0 x i
  | before {x y : Config k} {i j : ℤ} {w d : Bool} {s : Fin k} {t : ℕ}
      (ok : i ≤ 0) (e : Twin33.read M x=some (w,d,s))
      (g : Rightward M (move x w (dir d) s) (i-dir d) t y j) :
      Rightward M x i (t+1) y j

def graft (x : Config k) (i : ℤ) (A : ℤ → Bool) :=
  (x.1,fun r => if r < i then A (r-i) else x.2 r)

lemma graft_step (x : Config k) (i : ℤ) (A : ℤ → Bool) (low : i ≤ 0)
    (v d : Bool) (s : Fin k) :
    move (graft x i A) v (dir d) s = graft (move x v (dir d) s) (i-dir d) A := by
  refine Prod.ext rfl ?_
  funext r
  simp only [move,graft]
  split_ifs <;> first | rfl | omega | (congr 1;omega)

theorem replay (h : Rightward M x i n y j) (A : ℤ → Bool) :
    run M (graft x i A) n=some (graft y j A) := by
  induction h with
  | done => rfl
  | @before x y i j v d s t low e w ih =>
    have b : Twin33.read M (graft x i A)=some (v,d,s) := by
      simpa only [Twin33.read,graft,ite_eq_right (show ¬(0:ℤ) < i by omega)] using e
    have first : step M (graft x i A)=some (graft (move x v (dir d) s) (i-dir d) A) := by
      unfold step
      unfold Twin33.read act at b
      dsimp only
      rw [b]
      exact congrArg some (graft_step _ _ _ low _ _ _)
    rw [Nat.add_comm,run_add]
    change (step M _).bind _ = _
    rw [first]
    exact ih

/-- The same final tape in the test, at the same displacement.
A left context may be included by choosing a negative i. -/
def Fuse (M : Machine k) (x : Config k) (i d : ℤ) :=
  ∃ n t y j, Rightward M x i n y j ∧ Rightward M (punch x 0) i t y j ∧ (t:ℤ)-n=d

def Looks (x y : Config k) (i : ℤ) := x.1=y.1 ∧ ∀ r : ℤ, i ≤ r → x.2 r=y.2 r

lemma reuse {d : ℤ} (h : Fuse M x i d) (a : i ≤ 0) (look : Looks x y i) :
    ∃ n t w, run M y n=some w ∧ run M (punch y 0) t=some w ∧ (t:ℤ)-n=d := by
  obtain ⟨n,t,w,j,r,s,e⟩ := h
  let A : ℤ → Bool := fun z => y.2 (z+i)
  have left : graft x i A=y := by
    refine Prod.ext look.1 ?_
    funext u
    simp only [graft,A,sub_add_cancel]
    split
    · rfl
    exact look.2 u (by omega)
  have right : graft (punch x 0) i A=punch y 0 := by
    refine Prod.ext look.1 ?_
    funext u
    simp only [graft,punch,A,sub_add_cancel]
    split
    · exact (ite_eq_right (show u≠0 by omega)).symm
    rw [look.2 u (by omega)]
  exact ⟨n,t,_,by have u := replay r A;rwa [left] at u,by have u := replay s A;rwa [right] at u,e⟩

theorem local_merge (h : Fuse M (ray s) 0 i) : Merge M s i := by
  intro x e f
  apply reuse h le_rfl
  exact ⟨e.symm,fun r l => (decide_eq_true l).trans (f r l).symm⟩

theorem window {d : ℤ} (h : Fuse M x i d) (a : i ≤ 0)
    (g : Visit M (ray o) (p+1) n y) (u : Looks x y i) : Lock M o p d := by
  obtain ⟨r,t,w,b,c,e⟩ := reuse h a u
  exact ⟨n+r,n+t,w,by rw [run_add,g.run_eq];exact b,
    by rw [run_add,(both g).2];exact c,by omega⟩

end Goldbach18.Seed62
#print axioms Goldbach18.Seed62.replay
#print axioms Goldbach18.Seed62.reuse
#print axioms Goldbach18.Seed62.local_merge
#print axioms Goldbach18.Seed62.window
