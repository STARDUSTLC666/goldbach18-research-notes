import SeedSplice62
/-! A state occurring at two distinct separators cannot fuse their
two branches, even with an arbitrary fixed delay. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9000
namespace Goldbach18.Seed62
open Twin33 Seed54 Cross49 Rise56 Seed59 Unit50 Seed60
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}
variable {s r : Fin k}

lemma freshStep (v : Valid M o z) (h : Front M o p s) :
    ∃ w d r, act M s true=some (w,d,r) := by
  obtain ⟨n,x,g,rfl⟩ := h
  have high : act M x.1 true≠none := by
    rw [←(both g).1 0 le_rfl]
    exact visible v (.inl rfl) g.run_eq
  obtain ⟨⟨w,d,r⟩,e⟩ := Option.ne_none_iff_exists'.mp high
  exact ⟨w,d,r,e⟩

lemma blind {w d : Bool} (hi : act M s true=some (w,d,r))
    (lo : act M s false=some (w,d,r)) : Merge M s 0 := by
  intro x e f
  refine ⟨1,1,move x w (dir d) r,?_,?_,rfl⟩
  · change step M x=_
    unfold step
    change (act M x.1 (x.2 0)).map _=_
    rw [e,f 0 le_rfl,hi]
    rfl
  have same : move (punch x 0) w (dir d) r=move x w (dir d) r := by
    refine Prod.ext rfl ?_
    funext t
    simp only [move,punch]
    split <;> simp_all
  rw [←same]
  change step M (punch x 0)=_
  unfold step
  change (act M x.1 false).map _=_
  rw [e,lo]
  rfl

theorem onlyOne (v : Valid M o z) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : Front M o p s) (u : Front M o q r)
    (a : act M s true=act M s false) (b : act M r true=act M r false) : p=q := by
  obtain ⟨_,_,_,l⟩ := freshStep v h
  obtain ⟨_,_,_,m⟩ := freshStep v u
  exact unique v (merged h (blind l (a.symm.trans l))) (merged u (blind m (b.symm.trans m))) hp hq

def Strong (M : Machine k) (s : Fin k) :=
  act M s true≠none ∧ act M s false≠none ∧ act M s true≠act M s false ∧
    ∀ i : ℤ, ¬ Fuse M (ray s) 0 i

theorem strong (v : Valid M o z) (hp : 2 ≤ p) (lt : p < q)
    (h : Front M o p s) (u : Front M o q s) : Strong M s := by
  obtain ⟨a,b,_⟩ := active v h hp
  exact ⟨a,b,fun e => lt.ne (onlyOne v (by omega) (by omega) h u e e),
    fun _ e => lt.ne (once v h u (by omega) (by omega) (local_merge e))⟩

theorem frequent (v : Valid M o z) :
    ∃ s, Strong M s ∧ ∀ N : ℕ, ∃ p > N, p.Prime ∧ Front M o p s := by
  have unbounded : ∃ s, ∀ N : ℕ, ∃ p > N, p.Prime ∧ Front M o p s := by
    by_contra! bad
    choose f hf using bad
    obtain ⟨p,g,u⟩ := Nat.exists_infinite_primes (Finset.univ.sup f+1)
    obtain ⟨s,h⟩ := present v p
    have l : f s ≤ Finset.univ.sup f := Finset.le_sup (f:=f) (Finset.mem_univ s)
    exact hf s p (by omega) u h
  obtain ⟨s,h⟩ := unbounded
  obtain ⟨p,l,_,a⟩ := h 2
  obtain ⟨_,t,_,b⟩ := h p
  exact ⟨s,strong v l.le t a b,h⟩

end Goldbach18.Seed62
#print axioms Goldbach18.Seed62.onlyOne
#print axioms Goldbach18.Seed62.strong
#print axioms Goldbach18.Seed62.frequent
