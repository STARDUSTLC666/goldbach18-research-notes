import RiseBoth56
import SeedOuter56
/-! In a descent, repeats in the first initial block with a common final zone
must also lie in the first final block. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Seed57
open Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

theorem no_blank (h : Valid M o z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (sum : p+q=a+b) (hd : 0 < d)
    (all : ∀ l, ∃ t, run M (pair o (p+d*l) q) t = some (pair o a b)) : False := by
  by_cases even : (p+q)%2=0
  · exact back_to_source h hp hq ha hb even (by omega) hd all
  obtain ⟨t,s,le,w⟩ := odd_closes h ha hb (by omega)
  obtain ⟨j,e⟩ := all 8
  have full : run M (pair o (p+d*8) q) (j+t)=some (output z s) := by
    rw [run_add,e]
    exact w
  obtain ⟨_,f⟩ := finish h (p+d*8) q (by omega) hq full (h.stops _)
  have := Unit51.length_eq f
  omega

theorem no_back (h : Valid M o z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (sum : p+q=a+b) (hd : 0 < d)
    (all : Cheap M o p q a b n d .back) : False := by
  let N := p+q+d+4*n+5
  have large : N ≤ N.factorial := Nat.self_le_factorial _
  have lo : p+q+d+4*n+5 ≤ N.factorial := large
  obtain ⟨j,e⟩ := Nat.dvd_factorial hd (show d ≤ N by unfold N;omega)
  obtain ⟨t,g,up⟩ := all j
  rw [←e] at g up
  simp only [front,back,reduceCtorEq,↓reduceIte,Nat.add_zero] at g
  have quiet := silence hb (show a+b ≤ N by unfold N;omega)
  obtain ⟨s,w⟩ := terminal h quiet ha (by omega)
  have full : run M (pair o (p+N.factorial) q) (t+s) =
      some (output z (p+N.factorial+q)) := by
    rw [run_add,g,show p+N.factorial+q=a+(b+N.factorial) by omega]
    exact w
  have quiet' := must_quiet h (by omega) hq full
  have old (r : ℕ) (lr : r < n+1) :
      ¬((p+N.factorial-r).Prime ∧ (q+r).Prime) := by
    rintro ⟨pr,qr⟩
    apply quiet' _ (by omega) pr
    rwa [show p+N.factorial+q-(p+N.factorial-r)=q+r by omega]
  obtain ⟨s',low,g'⟩ := delay h (by omega) hq old
    (W:=2*n+N.factorial+1) (by omega)
  have rest : Quiet (p+N.factorial-(n+1)) (q+(n+1)) :=
    lower_quiet quiet' (by omega) (by omega)
  obtain ⟨r,g''⟩ := down (b:=b+N.factorial) h rest (by omega) ha (by omega) (by omega)
  have both : run M (pair o (p+N.factorial) q) (s'+r)=some (pair o a (b+N.factorial)) := by
    rw [run_add,g']
    exact g''
  have := unique_time h (by omega) hq g both
  rw [Nat.mul_succ] at low
  omega

theorem left_zone (h : Valid M o z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (sum : p+q=a+b) (hd : 0 < d)
    (all : Cheap M o p q a b n d c) : c=.front := by
  by_cases hh : c=.front
  · exact hh
  by_cases ht : c=.back
  · subst c
    exact (no_back h hp hq ha hb sum hd all).elim
  exfalso
  apply no_blank h hp hq ha hb sum hd
  intro l
  obtain ⟨t,g,_⟩ := all l
  exact ⟨t,by simpa only [front,back,ite_eq_right hh,ite_eq_right ht,Nat.add_zero] using g⟩

end Goldbach18.Seed57
#print axioms Goldbach18.Seed57.left_zone
