import CascadeRows
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Factorial.Basic
/-! The missing right-composite handler is unavoidable, even if the
initial even row is chosen arbitrarily far out. The argument only uses
the infinitude of primes and elementary factorial gaps. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Cascade

theorem gap (limit width : ℕ) :
    ∃ p, limit<p ∧ 3≤p ∧ p.Prime ∧ ∀ i, 0<i → i≤width → ¬(p+i).Prime := by
  obtain ⟨r,hr,prime⟩ := Nat.exists_infinite_primes (limit+3)
  let m := r*(width+1).factorial
  have ge : r≤m := Nat.le_mul_of_pos_right r (Nat.factorial_pos (width+1))
  obtain ⟨b,c,h,maximal'⟩ := maximal (by omega : 3≤m+1)
  have large : r≤pick (m+1) := by
    by_contra! bad
    exact maximal' r bad (by omega) prime
  refine ⟨pick (m+1),by omega,b,h,?_⟩
  intro i lo hi
  by_cases small : pick (m+1)+i≤m+1
  · exact maximal' _ (by omega) small
  let d := pick (m+1)+i-m
  have pos : 2≤d := by unfold d;omega
  have bd : d≤width+1 := by unfold d;omega
  have dm : d ∣ m := dvd_trans (Nat.dvd_factorial (by omega) bd)
    (dvd_mul_left (width+1).factorial r)
  have dt : d ∣ pick (m+1)+i := by
    rw [show pick (m+1)+i=m+d by unfold d;omega]
    exact Nat.dvd_add dm (dvd_refl d)
  intro pr
  exact (Nat.prime_def_lt'.mp pr).2 d pos (by unfold d;omega) dt

theorem atGap {p q : ℕ} (base : 3≤p) (hp : p.Prime) (hq : 3≤q)
    (h : ∀ i, 0<i → i≤q-3 → ¬(p+i).Prime) :
    pick (p+q-3)=p := by
  obtain ⟨_,b,c,top⟩ := maximal (by omega : 3≤p+q-3)
  apply le_antisymm
  · by_contra! gt
    have no := h (pick (p+q-3)-p) (by omega) (by omega)
    rw [show p+(pick (p+q-3)-p)=pick (p+q-3) by omega] at no
    contradiction
  · by_contra! gt
    exact top p gt (by omega) hp

theorem manyFailures (limit : ℕ) :
    ∃ p, limit<p ∧ p.Prime ∧ 2 ∣ p+9 ∧ pick (p+9-3)=p ∧ ¬Good (p+9) := by
  obtain ⟨p,a,b,h,s⟩ := gap limit 6
  have eq := atGap (q:=9) b h (by decide) s
  have parity := h.eq_two_or_odd
  refine ⟨p,a,h,by omega,eq,?_⟩
  unfold Good
  rw [eq,show p+9-p=9 by omega]
  decide

theorem alwaysDrifts {n : ℕ} (hn : 6≤n) (he : 2 ∣ n) (l : Bits) :
    Drift (view (input n l [])) := by
  obtain ⟨p,ge,_,even,_,bad⟩ := manyFailures n
  apply (driftIff hn he l).mpr
  refine ⟨(p+9-n)/2,?_⟩
  rwa [show n+2*((p+9-n)/2)=p+9 by omega]

/-- Long intervals of individually supplied rows that fall into the
right-composite handler before any double-prime reset. -/
theorem longFailures (limit width : ℕ) :
    ∃ n, limit<n ∧ 6≤n ∧ 2 ∣ n ∧
      ∀ i, i<width → ¬Good (n+2*i) := by
  obtain ⟨a,_,a3,pa,ga⟩ := gap 0 (2*width+2)
  obtain ⟨b,big,b3,pb,gb⟩ := gap limit (a+2*width+2)
  have oa := pa.eq_two_or_odd
  have ob := pb.eq_two_or_odd
  refine ⟨b+a+2,by omega,by omega,by omega,?_⟩
  intro i hi
  let q := a+2+2*i
  have eq : pick (b+q-3)=b :=
    atGap b3 pb (by unfold q;omega) (fun j pos le => gb j pos (by unfold q at le;omega))
  have composite : ¬q.Prime := by
    rw [show q=a+(2+2*i) by unfold q;omega]
    exact ga _ (by omega) (by omega)
  unfold Good
  rwa [show b+a+2+2*i=b+q by unfold q;omega,eq,show b+q-b=q by omega]

end TM17.Cascade
#print axioms TM17.Cascade.gap
#print axioms TM17.Cascade.manyFailures
#print axioms TM17.Cascade.alwaysDrifts
#print axioms TM17.Cascade.longFailures
