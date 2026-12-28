import BootOrbit62
/-! Exact blank-tape clock for an infinite subfamily of decisions. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
namespace Goldbach18.Port56.Wipe62
open Wheel57 (sieve)

lemma firstNo (a q t : ℕ)
    (u : ∀ l r, Go tm t (start a l r) (bad a l r)) :
    run tm (pair 14 (a+2) q) (3+t+1+(2*(a+2)+5)) = some (pair 14 (a+1) (q+1)) := by
  let r := one (q+1) [false]
  have x := (beginTest rows a [false] r).plus (u [false] r)
  have z := Go.stepR (show act tm 15 false=some (false,true,14) from rfl)
    [] (false::one (a+3) (false::r))
  have w : Go tm (3+t+1+(2*(a+2)+5))
      (pairTape 14 (a+2) q [false] []) (pairTape 14 (a+1) (q+1) [false] []) :=
    (x.plus z).plus (ordinary rows (a+1) q [] [])
  have g := iterate_sound w
  rwa [view_pairTape (allZero_cons allZero_nil) allZero_nil,
       view_pairTape (allZero_cons allZero_nil) allZero_nil] at g

lemma ev (p q : ℕ) (h : 4 ≤ p) (e : p%2=0) :
    run tm (pair 14 p q) (4*p+12)=some (pair 14 (p-1) (q+1)) := by
  obtain ⟨n,rfl⟩ : ∃ n,p=n+1+2 := ⟨p-3,by omega⟩
  rw [show 4*(n+1+2)+12=3+(2*(n+1)+7)+1+(2*(n+1+2)+5) by omega,
      show n+1+2-1=n+1+1 by omega]
  exact firstNo (n+1) q _ (fun l r => rejectsEven n l r (by omega))

lemma oddThird (p q : ℕ) (h : 9 ≤ p) (e : p%6=3) :
    run tm (pair 14 p q) (4*p+14)=some (pair 14 (p-1) (q+1)) := by
  obtain ⟨n,rfl⟩ : ∃ n,p=n+1+1+2 := ⟨p-4,by omega⟩
  rw [show 4*(n+1+1+2)+14=3+(2*(n+2)+9)+1+(2*(n+1+1+2)+5) by omega,
      show n+1+1+2-1=n+1+1+1 by omega]
  exact firstNo (n+1+1) q _ (fun l r => rejectsThree n l r (by omega) (by omega))

lemma compose {x y z : Config 18} {a b c : ℕ}
    (h : run tm x a=some y) (g : run tm y b=some z) (e : a+b=c) :
    run tm x c=some z := by
  rw [←e,run_add,h]
  exact g

lemma short (p : ℕ) (h : 4 ≤ p) (e : p%2=0) (s : sieve (p-1)) :
    run tm (pair 14 p 2) (10*p+40)=some (pair 14 (p+2) 2) := by
  have v := sync (p:=p-1) (q:=3) (by omega) (by decide) s (by decide)
  rw [show p-1+3=p+2 by omega] at v
  exact compose (ev p 2 h e) v (by omega)

lemma triple (p : ℕ) (h : 10 ≤ p) (e : p%6=4) :
    run tm (pair 14 p 2) (18*p+54)=some (pair 14 (p+2) 2) := by
  have a := ev p 2 (by omega) (by omega)
  have b := oddThird (p-1) 3 (by omega) (by omega)
  have c := ev (p-1-1) 4 (by omega) (by omega)
  have d := sync (p:=p-1-1-1) (q:=5) (by omega) (by decide) (by unfold sieve;omega) (by decide)
  rw [show p-1-1-1+5=p+2 by omega] at d
  exact compose (compose (compose a b rfl) c rfl) d (by omega)

def clock (j : ℕ) := 114*j*j+400*j+254

theorem levels (j : ℕ) : run tm (blank 5) (clock j)=some (pair 14 (6*j+8) 2) := by
  induction j with
  | zero =>
    have a := sync (p:=2) (q:=2) le_rfl le_rfl (by decide) (by decide)
    have b := short 4 le_rfl rfl (by decide)
    have c := short 6 (by decide) rfl (by decide)
    exact compose (compose (compose boots a rfl) b rfl) c rfl
  | succ j ih =>
    have a := short (6*j+8) (by omega) (by omega) (by unfold sieve;omega)
    have b := triple (6*j+8+2) (by omega) (by omega)
    have c := short (6*j+8+2+2) (by omega) (by omega) (by unfold sieve;omega)
    rw [show 6*(j+1)+8=6*j+8+2+2+2 by omega]
    exact compose (compose (compose ih a rfl) b rfl) c (by unfold clock;ring)

theorem timedTrap (i : ℕ) :
    run tm (blank 5) (2850*i*i+5540*i+2596)=some (pair 14 (25+30*i) 3) ∧
    ¬(25+30*i).Prime ∧ ¬drops rows (25+30*i) 3 := by
  have g := ev (6*(5*i+3)+8) 2 (by omega) (by omega)
  rw [show 6*(5*i+3)+8-1=25+30*i by omega] at g
  exact ⟨compose (levels (5*i+3)) g (by unfold clock;ring),
    (onOrbit i).1,(onOrbit i).2.2⟩

end Goldbach18.Port56.Wipe62
#print axioms Goldbach18.Port56.Wipe62.levels
#print axioms Goldbach18.Port56.Wipe62.timedTrap
