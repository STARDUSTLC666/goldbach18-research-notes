import FlowBridge56
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Goldbach18.Rise56
open Cross49 Seed54
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b t i j : ℕ} {r s d n : ℕ}

lemma third (a : ℕ) (u : 3 < a) (d : 3 ∣ a) : ¬a.Prime := by
  intro h
  rcases (Nat.dvd_prime h).mp d with g|g <;> omega

/-- At odd total at most three advances can precede a terminal row.
For total three the source already has left argument one. -/
theorem odd_closes (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (odd : (p+q)%2=1) :
    ∃ t l, l≤p+q+6 ∧ run M (pair o p q) t=some (output z l) := by
  by_cases low : p+q≤3
  · obtain ⟨t,_,g⟩ := v.units q hq
    exact ⟨t,q+1,by omega,by rwa [show p=1 by omega]⟩
  let u := (p+q)%3
  let a := p+q+2*u
  have l : u≤2 := by unfold u;omega
  have b : ¬ a.Prime := third _ (by unfold a;omega)
    (Nat.dvd_of_mod_eq_zero (by unfold a u;omega))
  have no : Quiet a 2 := by
    intro i hi g h
    have e := g.two_le
    rcases g.eq_two_or_odd with z|z
    · subst i
      exact b h
    rcases h.eq_two_or_odd with y|y
    · exact b (by rwa [show a=i by omega])
    unfold a at *
    omega
  rcases horizon v hp hq u with ⟨j,h,t,_,g⟩|⟨t,_,g⟩
  · exact ⟨t,_,by omega,g⟩
  obtain ⟨n,y⟩ := terminal v no (by unfold a;omega) le_rfl
  exact ⟨t+n,a+2,by unfold a;omega,by rw [run_add,g];exact y⟩

theorem same_parity (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (hr : 1≤ r) (hs : 2≤ s)
    (hit : run M (pair o p q) n=some (pair o r s)) :
    (p+q)%2=(r+s)%2 := by
  by_cases u : (p+q)%2=1
  · obtain ⟨_,_,_,g⟩ := odd_closes v hp hq u
    obtain ⟨_,_,y⟩ := after (v.stops _) g hit
    obtain ⟨_,a⟩ := finish v p q hp hq g (v.stops _)
    obtain ⟨_,b⟩ := finish v r s hr hs y (v.stops _)
    have := Unit51.length_eq a
    have := Unit51.length_eq b
    omega
  by_contra e
  obtain ⟨t,l,_,g⟩ := odd_closes v hr hs (by omega)
  have y : run M (pair o p q) (n+t)=some (output z l) := by rw [run_add,hit];exact g
  obtain ⟨_,a⟩ := finish v p q hp hq y (v.stops _)
  obtain ⟨_,b⟩ := finish v r s hr hs g (v.stops _)
  have := Unit51.length_eq a
  have := Unit51.length_eq b
  omega

theorem even_hit (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (hr : 1≤ r) (hs : 2≤ s)
    (even : (p+q)%2=0) (hit : run M (pair o p q) n=some (pair o r s)) : (r+s)%2=0 :=
  (same_parity v hp hq hr hs hit).symm.trans even

theorem back_to_source (v : Valid M o z) (hp : 1≤p) (hq : 2≤q)
    (hr : 1≤ r) (hs : 2≤ s) (even : (p+q)%2=0) (even' : (r+s)%2=0)
    (hd : 0< d) (h : ∀ a : ℕ, ∃ t, run M (pair o (p+d*a) q) t=some (pair o r s)) :
    False := by
  let N := p+q+r+s+d
  have pos := Nat.factorial_pos N
  have big : N≤N.factorial := Nat.le_of_dvd pos
    (Nat.dvd_factorial (by unfold N;omega) le_rfl)
  have two : 2∣N.factorial := Nat.dvd_factorial (by decide) (by unfold N;omega)
  obtain ⟨j,e⟩ := Nat.dvd_factorial hd (show d≤N by unfold N;omega)
  obtain ⟨t,f⟩ := h j
  rw [←e] at f
  have eq : ∃ w, p+N.factorial+q=r+s+2*(w+1) := by
    refine ⟨(p+N.factorial+q-(r+s))/2-1,?_⟩
    unfold N at *
    omega
  obtain ⟨w,sum⟩ := eq
  have quiet (i : ℕ) (l : 2 ≤ i) (u : i < q) : ¬(p+N.factorial+q-i).Prime := by
    intro g
    have step : p+q-i ∣ N.factorial := Nat.dvd_factorial (by omega) (by unfold N;omega)
    have z : p+q-i ∣ p+N.factorial+q-i := by
      rw [show p+N.factorial+q-i=p+q-i+N.factorial by omega]
      exact dvd_add (dvd_refl _) step
    rcases (Nat.dvd_prime g).mp z with y|y <;> omega
  obtain ⟨t',a,g⟩ := ascends v hr hs (by omega) hq sum
    (x:=pair o (p+N.factorial) q) (n:=0) rfl f
  obtain ⟨u,b⟩ := to_pair v (by omega : 1≤p+N.factorial) hq quiet
  apply no_loop v (by omega : 1≤p+N.factorial) hq
  exact ⟨t+t'+u,by omega,by rw [run_add,run_add,f];change (run M (pair o r s) t').bind _=_;rw [g];exact b⟩

end Goldbach18.Rise56
#print axioms Goldbach18.Rise56.odd_closes
#print axioms Goldbach18.Rise56.same_parity
#print axioms Goldbach18.Rise56.even_hit
#print axioms Goldbach18.Rise56.back_to_source
