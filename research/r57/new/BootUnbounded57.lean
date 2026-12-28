import BootTight57
/-! An explicit family of prime/composite collisions for any finite
tail transformation. This covers repeated queries in either direction.
There is no bound on the number of queries. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Goldbach18.Port56.Profile57
variable {k : ℕ} {f : Plug} {p : ℕ}

theorem periodic (tag : Fin k → Fin k) (n m : ℕ) (h : k ≤ n) :
    wave tag n = wave tag (n+m*k.factorial) := by
  funext x
  obtain ⟨a,d,hd,hi,e⟩ := orbit (show k ≤ k from le_rfl) tag x
  have c := Nat.dvd_factorial hd (show d ≤ k by omega)
  exact move e (by omega) (dvd_mul_of_dvd_right c m)

theorem mustFail (d : Profile f k) (h : k + 4 ≤ p) (t : p.Prime) :
    ¬(RightAtTwo f p ∧ RightAtTwo f (p+p*k.factorial)) := by
  rintro ⟨a,b⟩
  have z : ¬(p+p*k.factorial).Prime := by
    intro prime
    have v : p ∣ p+p*k.factorial := by
      exact dvd_add (dvd_refl p) (dvd_mul_right p _)
    have g := (Nat.dvd_prime prime).mp v
    have u := Nat.mul_pos t.pos (Nat.factorial_pos k)
    omega
  have r := d.depends (p-3) (p-3+p*k.factorial) (by omega) (by omega)
    (periodic _ _ _ (by omega))
  rw [show p-3+3=p by omega,show p-3+p*k.factorial+3=p+p*k.factorial by omega] at r
  exact d.progress.exclusive (by omega) ⟨r.mp (a.1 t),b.2 z⟩

theorem unbounded (d : Profile f k) (m : ℕ) :
    ∃ q, m ≤ q ∧ 2 ≤ q ∧ ¬RightAtTwo f q := by
  obtain ⟨p,h,t⟩ := Nat.exists_infinite_primes (m+k+4)
  by_cases v : RightAtTwo f p
  · exact ⟨p+p*k.factorial,by omega,by omega,fun b => mustFail d (by omega) t ⟨v,b⟩⟩
  exact ⟨p,by omega,by omega,v⟩

theorem impossible (d : Profile f k) : ¬pairRules (board f) 14 := by
  intro rules
  obtain ⟨q,_,b,y⟩ := unbounded d 2
  have z := rules 2 q le_rfl b
  exact y ⟨fun t => z.1 ⟨Nat.prime_two,t⟩,fun t => z.2 (fun u => t u.2)⟩

/-- With unboundedly many complete passes, any two tails with equal
profiles produce identical answers. An individual query can select
any starting slot, even adaptively. -/
inductive Decision (k : ℕ) where
  | give (g : Bool)
  | ask (i : Fin k) (next : Fin k → Decision k)

def eval (w : Fin k → Fin k) : Decision k → Bool
  | .give b => b
  | .ask i next => eval w (next (w i))

theorem adaptive (tag : Fin k → Fin k) (ok : Progress f)
    (program : ℕ → Decision k)
    (detect : ∀ n, 0 < n →
      (grows f 2 (n+3) ↔ ∃ t, eval (wave tag n) (program t)=true)) :
    ¬pairRules (board f) 14 := by
  apply impossible (k:=k)
  exact ⟨tag,ok,fun i j a b e => by rw [detect i a,detect j b,e]⟩

end Goldbach18.Port56.Profile57
#print axioms Goldbach18.Port56.Profile57.mustFail
#print axioms Goldbach18.Port56.Profile57.unbounded
#print axioms Goldbach18.Port56.Profile57.adaptive
