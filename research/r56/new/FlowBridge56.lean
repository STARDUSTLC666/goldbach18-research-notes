import FlowSteps56
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Goldbach18.Rise56
open Cross49 Seed54
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b t i j : ℕ} {x y d : Config k}

variable {R S B W n w : ℕ}

/-- The lower target row output cannot coexist with reaching the given
higher-total pair, so the whole intervening chain of row heads exists. -/
theorem ascends (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (hr : 1≤R) (hs : 2≤S)
    (eq : R+S=p+q+2*(w+1)) (g : run M x n=some (pair o R S))
    (y : run M x t=some (pair o p q)) :
    reaches M (pair o p q) (pair o (R+S-2) 2) := by
  rcases horizon v hp hq w with ⟨u,h,i,_,r⟩|r
  · have out : run M x (t+i)=some (output z (p+q+2*u)) := by
      rw [run_add,y]
      exact r
    obtain ⟨_,_,d⟩ := after (v.stops _) out g
    obtain ⟨j,e⟩ := finish v R S hr hs d (v.stops _)
    have := Unit51.length_eq e
    omega
  rwa [show R+S-2=p+q+2*w by omega]

theorem bridge_strict (v : Valid M o z) (hp : B+1≤p) (hq : 2≤q) (hr : 1≤R) (hs : 2≤S)
    (eq : R+S=p+q+2*(w+1)) (old : ∀ i, i<B → ¬((p-i).Prime ∧ (q+i).Prime))
    (extra : (∀ i, 2 ≤ i → i < S → ¬(R+S-i).Prime) ∨ Seed54.Quiet R S)
    (low : W≤2*(p-B)+2) (g : run M (pair o p q) n=some (pair o R S)) :
    W*B<n := by
  obtain ⟨t,h,y⟩ := delay v hp hq old low
  obtain ⟨d,m,u⟩ := ascends v (p:=p-B) (q:=q+B) (w:=w) (by omega)
    (by omega) hr hs (by omega) g y
  have mid : run M (pair o p q) (t+d)=some (pair o (R+S-2) 2) := by
    rw [run_add,y]
    exact u
  obtain ⟨l,z'⟩ := recapture v hr hs extra g mid
  have endAt : run M (pair o p q) (t+d+l)=some (pair o R S) := by
    rw [run_add,mid]
    exact z'
  have := unique_time v (by omega) hq g endAt
  omega

theorem bridge_large (v : Cross49.Valid M o z) (hp : B+1≤p) (hq : 2≤q)
    (hr : 1≤R) (hs : 2≤S) (eq : R+S=p+q+2*(w+1))
    (old : ∀ i, i<B → ¬(p-i).Prime)
    (extra : (∀ i, 2 ≤ i → i < S → ¬(R+S-i).Prime) ∨ Seed54.Quiet R S)
    (low : W≤2*(p-B)+2) (g : run M (pair o p q) n=some (pair o R S)) : W*B≤n :=
  (bridge_strict v hp hq hr hs eq (fun i u a => old i u a.1) extra low g).le

theorem bridge (v : Cross49.Valid M o z) (hp : B+1≤p) (hq : 2≤q)
    (hr : 1≤R) (hs : 2≤S) (eq : R+S=p+q+2)
    (old : ∀ i, i<B → ¬(p-i).Prime)
    (extra : (∀ i, 2 ≤ i → i < S → ¬(R+S-i).Prime) ∨ Seed54.Quiet R S)
    (low : W≤2*(p-B)+2) (g : run M (pair o p q) n=some (pair o R S)) : W*B≤n :=
  bridge_large (w:=0) v hp hq hr hs eq old extra low g

end Goldbach18.Rise56
#print axioms Goldbach18.Rise56.ascends
#print axioms Goldbach18.Rise56.bridge_strict
#print axioms Goldbach18.Rise56.bridge_large
#print axioms Goldbach18.Rise56.bridge
