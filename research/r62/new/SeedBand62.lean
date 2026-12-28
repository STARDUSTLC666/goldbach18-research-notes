import SeedLock62
/-! The parameters joining the ray form an interval. There is
a strict finite right endpoint before the next prime. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9000
namespace Goldbach18.Seed62
open Twin33 Seed54 Cross49 Rise56 Seed59 Unit50 Seed60
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}

theorem middle (v : Valid M o z) (hq : 1 ≤ q) (P : Lock M o p i) (Q : Lock M o q j)
    (lo : q ≤ a) (hi : a ≤ p) : Joins M o a := by
  obtain ⟨d,r,s,w,e,f,g,_,_⟩ := P.sync v Q
  obtain ⟨_,l,m,eq,_,_,u,_⟩ := through v hq lo hi f g
  rw [show r=l+(m+s) by omega,run_add,u] at f
  exact ⟨by omega,(↑(m+s:ℕ):ℤ)-d,d,m+s,w,e,f,rfl⟩

theorem upper (v : Valid M o z) (h : Joins M o a) (lt : a < b) (pr : b.Prime)
    (g : Joins M o p) : p<b := by
  obtain ⟨ha,_,y⟩ := h
  obtain ⟨_,_,x⟩ := g
  by_contra! opp
  exact (x.order v y ha (by omega)).1 b lt opp pr

theorem band (v : Valid M o z) (h : ∃ a, Joins M o a) :
    ∃ lo hi, 1 ≤ lo ∧ lo ≤ hi ∧ (∀ p, Joins M o p ↔ lo ≤ p ∧ p ≤ hi) ∧
      ∀ r, lo < r → r ≤ hi → ¬r.Prime := by
  classical
  let lo := Nat.find h
  have a : Joins M o lo := Nat.find_spec h
  obtain ⟨b,gt,pr⟩ := Nat.exists_infinite_primes (lo+1)
  let S := (Finset.range b).filter (Joins M o)
  have all (n) : n ∈ S ↔ Joins M o n := by
    rw [Finset.mem_filter,Finset.mem_range]
    exact and_iff_right_of_imp (upper v a gt pr)
  have first := (all lo).mpr a
  have ne : S.Nonempty := ⟨lo,first⟩
  let hi := S.max' ne
  have g : Joins M o hi := (all _).mp (Finset.max'_mem _ ne)
  obtain ⟨_,x⟩ := g.2
  obtain ⟨_,y⟩ := a.2
  have le : lo ≤ hi := Finset.le_max' S _ first
  refine ⟨lo,hi,a.1,le,?_,(x.order v y a.1 le).1⟩
  intro p
  exact ⟨fun u => ⟨Nat.find_min' h u,Finset.le_max' S _ ((all _).mpr u)⟩,
    fun u => middle v a.1 x y u.1 u.2⟩

theorem fast (v : Valid M o z) (P : Lock M o p i) (Q : Lock M o q j)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (d : (j-i) < 2*(q:ℤ)+2) : q ≤ p := by
  have _ := hq
  by_contra! u
  obtain ⟨_,n,_,e,b⟩ := Q.order v P hp u.le
  have w : 2*q+2 ≤ (q-p)*(q+p+3) := by
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le u
    rw [show p+1+c-p=1+c by omega]
    nlinarith
  omega

theorem short (v : Valid M o z) (P : Lock M o p i) (Q : Lock M o q j)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (small : -3 ≤ i ∧ i ≤ 2) (small' : -3 ≤ j ∧ j ≤ 2) :
    p=q ∧ i=j := by
  have low : p ≤ q := by
    by_contra! e
    exact (not_le.mpr e) (fast v Q P hq hp (by omega))
  have hi : q ≤ p := by
    by_contra! e
    exact (not_le.mpr e) (fast v P Q hp hq (by omega))
  exact ⟨by omega,(rigid v P Q hp hq).1.mp (by omega)⟩

end Goldbach18.Seed62
#print axioms Goldbach18.Seed62.middle
#print axioms Goldbach18.Seed62.upper
#print axioms Goldbach18.Seed62.band
#print axioms Goldbach18.Seed62.fast
#print axioms Goldbach18.Seed62.short
