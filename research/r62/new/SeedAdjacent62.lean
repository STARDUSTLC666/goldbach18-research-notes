import SeedBound62
/-! Adjacent possible separators lead to distinct gapped streams.
Even when neither stream rejoins the ray, the two streams must
distinguish a moved separator. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9000
namespace Goldbach18.Seed62
open Twin33 Seed54 Cross49 Rise56 Seed59 Unit50 Seed60
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}
variable {s r h : Fin k}

lemma twins (v : Valid M o z) (hp : 1 ≤ p) (lt : p < q)
    (g : run M (stream o p) t=some x) (u : run M (stream o q) t=some x) : False := by
  have := (aligned v hp lt.le u g).1
  have := Nat.le_mul_of_pos_right (q-p) (show 0 < q+p+3 by omega)
  omega

lemma step_eq (a : Twin33.read M x=Twin33.read M y) (e : ∀ i : ℤ, i≠0 → x.2 i=y.2 i) :
    step M x=step M y := by
  unfold step
  dsimp only
  unfold Twin33.read act at a
  rw [a]
  cases (if y.2 0 then (M y.1).2 else (M y.1).1) with
  | none => rfl
  | some a =>
    obtain ⟨v,d,s⟩ := a
    rw [Option.map_some,Option.map_some]
    apply congrArg some
    refine Prod.ext rfl ?_
    funext i
    dsimp only
    split <;> split <;> first | rfl | exact e _ (by assumption)

theorem adjacent (v : Valid M o z) (hp : 2 ≤ p) (f : Front M o p s)
    (hi : act M s true=some (true,true,r)) (lo : act M s false=some (true,true,h)) :
    act M h true ≠ act M r false := by
  intro same
  obtain ⟨t,x,g,e⟩ := f
  obtain ⟨fresh,u⟩ := both g
  have low := gapAdvance (n:=0) lo fresh
  rw [show slide x 0 s=x from Prod.ext e.symm (by funext i;simp [slide])] at low
  have high := (both ((Straight.snoc (.nil _) hi).visit g e)).2
  have a := succ_run u low
  have common : step M (slide x 1 h)=step M (punch (slide x 1 r) 0) := by
    apply step_eq
    · unfold Twin33.read
      rw [fresh_slide fresh 0 le_rfl]
      exact same
    intro j nz
    simp [punch,slide,nz]
  obtain ⟨y,z⟩ := live v (.inr ⟨p,hp,rfl⟩) (t+1+1)
  apply twins v (by omega : 1 ≤ p) (by omega : p < p+1) z
  change (run M _ (t+1)).bind _=_ at z ⊢
  rw [a] at z
  rw [high]
  exact common.symm.trans z

variable {A B G H I N Q : Fin k}

def Blocks (M : Machine k) (s : Fin k) (H I N Q : Fin k) :=
  Strong M s ∧ ∀ r, r=H ∨ r=I ∨ r=N ∨ r=Q → act M s false ≠ some (true,true,r)

theorem controller (v : Valid M o z)
    (o1 : act M o true=some (true,true,A))
    (a1 : act M A true=some (true,true,B)) (b1 : act M B true=some (true,true,G))
    (g1 : act M G true=some (false,true,H)) (h1 : act M H true=some (true,true,I))
    (i1 : act M I true=some (true,true,H))
    (n1 : act M N true=some (true,true,N)) (q1 : act M Q true=some (true,true,Q)) :
    Blocks M H H I N Q ∧ Blocks M I H I N Q ∧
      (∀ r, act M H false=some (true,true,r) → act M r true≠act M I false) ∧
      (∀ r, act M I false=some (true,true,r) → act M r true≠act M H false) := by
  obtain ⟨fh,fi⟩ := alternate o1 a1 b1 g1 h1 i1 0
  have hh := Straight.snoc (.snoc (.nil _) h1) i1
  have ii := Straight.snoc (.snoc (.nil _) i1) h1
  have hold {s : Fin k} {p : ℕ} (hp : 2 ≤ p) (f : Front M o p s)
      (u : Straight M s s 2) : Blocks M s H I N Q := by
    refine ⟨strongCycle v hp f u (by decide),?_⟩
    intro r h
    rcases h with rfl|rfl|rfl|rfl
    · exact cycleOnly v (by omega) f u (by decide) hh (by decide)
    · exact cycleOnly v (by omega) f u (by decide) ii (by decide)
    · exact cycleOnly v (by omega) f u (by decide) (.snoc (.nil _) n1) (by decide)
    exact cycleOnly v (by omega) f u (by decide) (.snoc (.nil _) q1) (by decide)
  exact ⟨hold (by decide) fh hh,hold (by decide) fi ii,
    fun _ h => adjacent v (by decide) fh h1 h,fun _ h => adjacent v (by decide) fi i1 h⟩

end Goldbach18.Seed62
#print axioms Goldbach18.Seed62.twins
#print axioms Goldbach18.Seed62.adjacent
#print axioms Goldbach18.Seed62.controller
