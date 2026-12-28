import CostStep56
/-! Uniqueness of every defined configuration on the numerical
trajectory. Either a terminal output occurs, or the total grows
without bound. The latter case does not require a number-theoretic
assumption. The light-cone argument is adapted from Enumerate49. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Goldbach18.Port56
open Cross49
variable {f : Plug} {p q a b n t s : ℕ} {x y z : Config 18}

private lemma joinRun (u : run (board f) x t=some y) (v : run (board f) y s=some z) :
    run (board f) x (t+s)=some z := by
  rw [run_add,u]
  exact v

namespace Progress
variable (u : Progress f)
include u

theorem leave (p q : ℕ) (hp : 1≤p) (hq : 2≤q) :
    reaches (board f) (pair 14 p q) (output 17 (p+q)) ∨ grows f p q := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases h : p=0
    · subst p
      rw [show 0+1+q=q+1 by omega]
      exact .inl ⟨6,by decide,unit f q⟩
    rcases u (p+1) q (by omega) hq with g|d
    · exact .inr g
    have e := ih (q+1) (by omega) (by omega)
    unfold grows at e ⊢
    rw [show p+1+q=p+(q+1) by omega]
    exact e.imp (fun r => d.trans r) (fun r => d.trans r)

theorem far (m p q : ℕ) (hp : 1≤p) (hq : 2≤q) :
    (∃ i, reaches (board f) (pair 14 p q) (output 17 i)) ∨
    ∃ a b, p+q+m≤a+b ∧ reaches (board f) (pair 14 p q) (pair 14 a b) := by
  induction m generalizing p q with
  | zero =>
    rcases u.leave p q hp hq with e|g
    · exact .inl ⟨_,e⟩
    exact .inr ⟨p+q,2,by omega,g⟩
  | succ m ih =>
    rcases u.leave p q hp hq with e|g
    · exact .inl ⟨_,e⟩
    rcases ih (p+q) 2 (by omega) le_rfl with ⟨i,w⟩ | ⟨a,b,l,w⟩
    · exact .inl ⟨i,g.trans w⟩
    exact .inr ⟨a,b,by omega,g.trans w⟩

omit u in
private theorem earlier (e : run (board f) x t=run (board f) x s) (h : t<s)
    (g : run (board f) x n=some y) : ∃ i, i<s ∧ run (board f) x i=some y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases l : n<s
    · exact ⟨n,l,g⟩
    apply ih (t+(n-s)) (by omega)
    rw [run_add,e,←run_add,show s+(n-s)=n by omega,g]

omit u in
private theorem travel (g : run (board f) (pair 14 p q) t=some (pair 14 a b)) :
    a+b≤p+q+t := by
  by_contra! long
  have outside (i : ℤ) (h : (p : ℤ)+q+2 < i) : (pair (14 : Fin 18) p q).2 i=false := by
    apply decide_eq_false
    omega
  have v := Twin33.growth g ((p : ℤ)+q+2) (by omega) outside ((a : ℤ)+b+2) (by omega)
  rw [Twin33.pair_tail] at v
  contradiction

theorem unique (hp : 1≤p) (hq : 2≤q)
    (a : run (board f) (pair 14 p q) t=some y)
    (b : run (board f) (pair 14 p q) s=some y) : t=s := by
  have w {i j : ℕ} (l : i<j)
      (v : run (board f) (pair 14 p q) i=some y)
      (e : run (board f) (pair 14 p q) j=some y) : False := by
    rcases u.far j p q hp hq with ⟨r,n,_,g⟩|⟨r,m,k,n,_,g⟩
    · obtain ⟨w,x,h⟩ := after (halt f _) g v
      obtain ⟨z,c,_⟩ := after (halt f _) g (joinRun e h)
      omega
    obtain ⟨d,o,fst⟩ := earlier (v.trans e.symm) l g
    have := travel fst
    omega
  rcases lt_trichotomy t s with h|h|h
  · exact (w h a b).elim
  · exact h
  exact (w h b a).elim

theorem at_time (hp : 1≤p) (hq : 2≤q)
    (a : run (board f) (pair 14 p q) t=some y) :
    run (board f) (pair 14 p q) s=some y ↔ s=t := by
  refine ⟨fun g => u.unique hp hq g a,?_⟩
  rintro rfl
  exact a

end Progress

namespace Clock
variable (c : Clock f)
theorem merge_iff (hp : 2≤p) (hq : 2≤q) (yesP : c.passes p) (yesQ : c.passes q) :
    run (board f) (pair 14 p q) t=some (pair 14 (p+q) 2) ↔ t=4*(p+q)+20 :=
  c.asTest.progress.at_time (by omega) hq (c.merge hp hq yesP yesQ)

theorem first_iff (hp : 2≤p) (hq : 2≤q) (noP : ¬c.passes p) :
    run (board f) (pair 14 p q) t=some (pair 14 (p-1) (q+1)) ↔ t=4*p+10 :=
  c.asTest.progress.at_time (by omega) hq (c.first hp hq noP)

theorem second_iff (hp : 2≤p) (hq : 2≤q) (yesP : c.passes p) (noQ : ¬c.passes q) :
    run (board f) (pair 14 p q) t=some (pair 14 (p-1) (q+1)) ↔ t=4*p+2*q+14 :=
  c.asTest.progress.at_time (by omega) hq (c.second hp hq yesP noQ)
end Clock

end Goldbach18.Port56
#print axioms Goldbach18.Port56.Progress.unique
#print axioms Goldbach18.Port56.Clock.merge_iff
#print axioms Goldbach18.Port56.Clock.first_iff
#print axioms Goldbach18.Port56.Clock.second_iff
