import SeedAdjacent62
/-! After two erasures at distinct offsets the trajectories cannot
meet through straight scans with the matching length difference. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9000
namespace Goldbach18.Seed62
open Twin33 Seed54 Cross49 Rise56 Seed59 Unit50 Seed60
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}
variable {s r h w u' : Fin k}

theorem separate (v : Valid M o z) (hp : 1 ≤ p) (front : Front M o p s)
    (g : Straight M s u' n) (pos : 0 < n)
    (ea : act M s false=some (true,true,r))
    (eb : act M u' false=some (true,true,w))
    (lhs : Straight M r h (b+n)) (rhs : Straight M w h b) : False := by
  obtain ⟨t,x,l,a⟩ := front
  obtain ⟨f,q⟩ := both l
  have a₁ := gapAdvance (n:=0) ea f
  rw [show slide x 0 s=x from Prod.ext a.symm (by funext i;simp [slide])] at a₁
  have left : run M (stream o p) (t+1+(b+n))=some (slide x (1+(b+n)) h) := by
    rw [run_add,succ_run q a₁]
    exact lhs.walk f
  have mid := succ_run (both (g.visit l a)).2 (gapAdvance eb f)
  have right : run M (stream o (p+n)) (t+n+1+b)=some (slide x (n+1+b) h) := by
    rw [run_add,mid]
    exact rhs.walk f
  rw [show t+n+1+b=t+1+(b+n) by omega,show n+1+b=1+(b+n) by omega] at right
  exact twins v hp (by omega : p < p+n) left right

variable {A B G H I : Fin k}

theorem seven (v : Valid M o z)
    (o1 : act M o true=some (true,true,A))
    (a1 : act M A true=some (true,true,B)) (b1 : act M B true=some (true,true,G))
    (g1 : act M G true=some (false,true,H)) (h1 : act M H true=some (true,true,I))
    (i1 : act M I true=some (true,true,H))
    (h0 : act M H false=some (true,true,H)) : False := by
  obtain ⟨f,_⟩ := alternate o1 a1 b1 g1 h1 i1 0
  have g := Straight.snoc (.snoc (.nil _) h1) i1
  exact cycleOnly v (by decide) f g (by decide) g (by decide) h0

theorem eight (v : Valid M o z)
    (o1 : act M o true=some (true,true,A))
    (a1 : act M A true=some (true,true,B)) (b1 : act M B true=some (true,true,G))
    (g1 : act M G true=some (false,true,H)) (h1 : act M H true=some (true,true,I))
    (i1 : act M I true=some (true,true,H))
    (h0 : act M H false=some (true,true,A)) (i0 : act M I false=some (true,true,B)) :
    False := by
  obtain ⟨f,_⟩ := alternate o1 a1 b1 g1 h1 i1 0
  exact adjacent v (by decide) f h1 h0 (a1.trans i0.symm)

end Goldbach18.Seed62
#print axioms Goldbach18.Seed62.separate
#print axioms Goldbach18.Seed62.seven
#print axioms Goldbach18.Seed62.eight
