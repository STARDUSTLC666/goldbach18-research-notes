import SeedRepeat56
/-! Eliminate repetitions in either exterior blank region or in the
first terminal block, without charging for its possibly unbounded size. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Goldbach18.Seed56
open Cross49 Seed54
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b d : ℕ}
  {i j : ℤ} {c : Zone}

theorem large_quiet (hq : 2≤q) (hd : 0<d) (B : ℕ) :
    ∃ l, B<d*l ∧ Quiet p (q+d*l) := by
  let l := (p+q).factorial * (B+1)
  have ge : B+1≤d*l := by
    rw [show d*l = d*(p+q).factorial*(B+1) by unfold l; rw [Nat.mul_assoc]]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hd (Nat.factorial_pos _))
  refine ⟨l,ge,?_⟩
  intro t lt _ pr
  have dvd : p+q-t ∣ (p+q).factorial := Nat.dvd_factorial (by omega) (by omega)
  have dvd' : p+q-t ∣ p+(q+d*l)-t := by
    rw [show p+(q+d*l)-t=p+q-t+d*l by omega]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left dvd _) _)
  rcases (Nat.dvd_prime pr).mp dvd' with e|e <;> omega

theorem no_fixed (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (hd : 0<d)
    (y : Config k) (h : ∀ l : ℕ, ∃ n, run M (pair o p (q+d*l)) n=some y) : False := by
  have out (B : ℕ) : ∃ l n, B<d*l ∧ run M y n=some (output z (p+(q+d*l))) := by
    obtain ⟨l,big,a⟩ := large_quiet (p:=p) hq hd B
    obtain ⟨n,g⟩ := h l
    obtain ⟨t,w⟩ := terminal v a hp (by omega)
    obtain ⟨m,_,u⟩ := after (v.stops _) w g
    exact ⟨l,m,big,u⟩
  obtain ⟨l,n,_,g⟩ := out 0
  obtain ⟨l',n',b,h⟩ := out (d*l)
  have := (same v g h).2
  omega

theorem no_front (v : Valid M o z) (hp : 1≤p) (hq : 2≤q)
    (hb : 2≤b) (sum : p+q=a+b) (hd : 0<d)
    (h : ∀ l : ℕ, ∃ n, run M (pair o p (q+d*l)) n=some (pair o (a+d*l) b)) : False := by
  obtain ⟨l,big,a'⟩ := large_quiet (p:=p) hq hd p
  obtain ⟨n,g⟩ := h l
  obtain ⟨t,w⟩ := terminal v a' hp (by omega)
  obtain ⟨m,e,u⟩ := after (v.stops _) w g
  have quiet : Quiet (a+d*l) b := by
    rw [show p+(q+d*l)=a+d*l+b by omega] at u
    exact must_quiet v (by omega) hb u
  obtain ⟨j,f⟩ := down (b:=q+d*l) v quiet hb hp (by omega) (by omega)
  have hit : run M (pair o (a+d*l) b) (j+t)=some (output z (p+(q+d*l))) := by
    rw [run_add,f]
    exact w
  have tc := (same v u hit).1
  have zero : n=0 := by omega
  subst n
  have bad := congrFun (congrArg Prod.snd (Option.some.inj g)) ((p:ℤ)+1)
  simp only [pair,decide_eq_decide] at bad
  omega

theorem Record.family (h : Record M o p q a b c i j) (v : Valid M o z)
    (hp : 1≤p) (hq : 2≤q) (hb : 2≤b) (sum : p+q=a+b) (left : (p:ℤ)+2 ≤ i)
    (lt : i < j) (right : j ≤ (p:ℤ)+q+3) :
    c=.back ∧ Family M o p q a b (j-i).toNat := by
  have t := h.repeat_run left lt right
  have pos : 0<(j-i).toNat := by omega
  cases c <;> simp only [front,back,reduceCtorEq,↓reduceIte,zero_mul,add_zero] at t
  · exact (no_fixed v hp hq pos _ t).elim
  · exact (no_front v hp hq hb sum pos t).elim
  · exact ⟨rfl,t⟩
  · exact (no_fixed v hp hq pos _ t).elim

end Goldbach18.Seed56
#print axioms Goldbach18.Seed56.no_fixed
#print axioms Goldbach18.Seed56.no_front
#print axioms Goldbach18.Seed56.Record.family
