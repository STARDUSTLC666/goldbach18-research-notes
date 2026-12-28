import KitRule56
/-! For any finite control bound, two test inputs chosen in advance
can simultaneously exclude every reader up to that bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Goldbach18.Port56.Kit

theorem adjacent {D : ℕ} (pos : 0<D) (B : ℕ) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧ ¬(p+D).Prime := by
  by_contra! h
  obtain ⟨u,hi,pr⟩ := Nat.exists_infinite_primes (B+1)
  have extend (j : ℕ) : (u+j*D).Prime := by
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [Nat.succ_mul,←Nat.add_assoc]
      exact h _ (by omega) ih
  have div : u ∣ u+u*D := dvd_add (dvd_refl _) (dvd_mul_right _ _)
  have large := Nat.mul_pos pr.pos pos
  have small := pr.two_le
  rcases (Nat.dvd_prime (extend u)).mp div with e|e <;> omega

theorem universal {K D : ℕ} (pos : 0<D) (mul : ∀ a, 0<a → a≤K → a ∣ D) (B : ℕ) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧ ¬(p+D).Prime ∧
      ∀ ⦃f : Plug⦄ ⦃k : ℕ⦄, Reader f k → k≤K →
        ¬RightAtTwo f p ∨ ¬RightAtTwo f (p+D) := by
  obtain ⟨p,hi,pr,no⟩ := adjacent pos (B+K+2)
  refine ⟨p,by omega,pr,no,?_⟩
  intro f k d le
  obtain ⟨i,j,lt,b,e⟩ := d.collision
  obtain ⟨m,eq⟩ := mul (j-i) (by omega) (by omega)
  have same := d.repeat_at e lt (a:=p-2) (by omega) m
  rw [Nat.mul_comm,←eq,show p-2+D=p+D-2 by omega] at same
  by_cases a : RightAtTwo f p
  · right
    intro b
    have first := ((d.test.exact pr.two_le).mp a).mpr pr
    apply no
    apply ((d.test.exact (q:=p+D) (by omega)).mp b).mp
    refine ⟨first.1,?_⟩
    unfold Reader.language
    rw [←same]
    exact first.2
  exact .inl a

theorem all_controls (K B : ℕ) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧ ¬(p+K.factorial).Prime ∧
      ∀ ⦃f : Plug⦄ ⦃k : ℕ⦄, Reader f k → k≤K →
        ¬RightAtTwo f p ∨ ¬RightAtTwo f (p+K.factorial) :=
  universal (Nat.factorial_pos K) (fun _ pos le => Nat.dvd_factorial pos le) B

end Goldbach18.Port56.Kit
#print axioms Goldbach18.Port56.Kit.universal
#print axioms Goldbach18.Port56.Kit.all_controls
