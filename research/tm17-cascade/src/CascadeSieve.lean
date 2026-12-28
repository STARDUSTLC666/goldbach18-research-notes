import CascadeCoverage
/-! Every fixed lower-bound policy has bad rows. The right-hand
composite can avoid every trial divisor below a prescribed bound. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM17.Cascade

theorem shifted {p q : ℕ} (base : 3≤p) (hp : p.Prime) (size : 3≤q)
    (bad : ¬q.Prime) (gap' : ∀ i, 0<i → i≤q → ¬(p+i).Prime)
    {j : ℕ} (le : j≤q) (l : Bits) :
    pick (p+q-j)=p ∧ Run board (pair (p+q-j) j l []) (pair p q l []) ∧
      Drift (view (pair (p+q-j) j l [])) := by
  have e := atGap (q:=q-j+3) base hp (by omega) (fun i pos bd => gap' i pos (by omega))
  rw [show p+(q-j+3)-3=p+q-j by omega] at e
  have g := descend (by omega : 3≤p+q-j) j l []
  rw [e,show p+q-j+j-p=q by omega] at g
  refine ⟨e,g,?_⟩
  obtain ⟨t,h⟩ := g
  exact escapeDrift ((rightEscape hp size bad l).before h)

theorem blindSpot (limit bound : ℕ) :
    ∃ p r, limit<p ∧ p.Prime ∧ bound<r ∧ r.Prime ∧ 2∣p+r*r ∧
      ¬(r*r).Prime ∧ (∀ d, 2≤d → d≤bound → ¬d∣r*r) ∧
      ∀ j, j≤bound → ∀ l,
        pick (p+r*r-j)=p ∧
        Run board (pair (p+r*r-j) j l []) (pair p (r*r) l []) ∧
        Drift (view (pair (p+r*r-j) j l [])) := by
  obtain ⟨r,ge,hr⟩ := Nat.exists_infinite_primes (bound+3)
  obtain ⟨p,big,base,hp,g⟩ := gap limit (r*r)
  have gt : r<r*r := by
    have h := Nat.mul_le_mul_left r (show 2≤r by omega)
    omega
  have bad : ¬(r*r).Prime := fun h =>
    (Nat.prime_def_lt'.mp h).2 r (by omega) gt (dvd_mul_right r r)
  have even : 2∣p+r*r := by
    have := hr.eq_two_or_odd
    have rm : r*r%2=1 := by rw [Nat.mul_mod,show r%2=1 by omega]
    have := hp.eq_two_or_odd
    omega
  refine ⟨p,r,big,hp,by omega,hr,even,bad,?_,fun j le l => ?_⟩
  · intro d lo hi div
    have pr := Nat.minFac_prime (by omega : d≠1)
    have ne : ¬d.minFac ∣ r :=
      (Nat.prime_def_lt'.mp hr).2 _ pr.two_le
        (lt_of_le_of_lt (Nat.minFac_le (by omega : 0<d)) (by omega))
    exact pr.not_dvd_mul ne ne (dvd_trans (Nat.minFac_dvd d) div)
  exact shifted base hp (by omega) bad g (by omega) l

end TM17.Cascade
#print axioms TM17.Cascade.shifted
#print axioms TM17.Cascade.blindSpot
