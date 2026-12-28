import SeedRay59
/-! The pure ray and every gapped ray with first argument at least two
are limits of genuine halting inputs, yet are themselves nonhalting. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Seed60
open Twin33 Seed54 Cross49 Rise56 Seed59 Unit50
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}


def Source (o : Fin k) (x : Config k) : Prop :=
  x=ray o ∨ ∃ p, 2 ≤ p ∧ x=stream o p

def Live (M : Machine k) (x : Config k) : Prop :=
  ∀ n, ∃ y, run M x n=some y

def Agree (x y : Config k) (r : ℤ) : Prop :=
  x.1=y.1 ∧ ∀ i : ℤ, i < r → x.2 i=y.2 i

def Shadow (M : Machine k) (x : Config k) : Prop :=
  ∀ r : ℤ, ∃ y, Agree x y r ∧ ∃ n w, run M y n=some w ∧ step M w=none

theorem long_prefix (v : Valid M o z) (hp : 2 ≤ p) (hq : 2 ≤ q) (h : Quiet p q)
    (low : n ≤ q) : ∃ y, run M (pair o p q) n=some y := by
  obtain ⟨j,g⟩ := down v h hq (a:=2) (b:=p+q-2) (by omega) hp (by omega)
  have bad : ¬(Nat.Prime 2 ∧ (p+q-2).Prime) := fun e => h 2 hp e.1 e.2
  obtain ⟨m,pos,f⟩ := (v.updates 2 (p+q-2) le_rfl (by omega)).2 bad
  have := prime_step v Nat.prime_two (by omega) (by omega) (by omega) pos f
  have w : run M (pair o p q) (j+m)=some (pair o (2-1) (p+q-2+1)) := by
    rw [run_add,g]
    exact f
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (show n ≤ j+m by omega)
  rw [e,run_add] at w
  obtain ⟨_,s,_⟩ := Option.bind_eq_some_iff.mp w
  exact ⟨_,s⟩

lemma quiet_above (p B : ℕ) : ∃ q, B ≤ q ∧ 2 ≤ q ∧ Quiet p q :=
  ⟨B+2+(p+(B+2)).factorial,by omega,by omega,silence (by omega) le_rfl⟩

theorem live (v : Valid M o z) (s : Source o x) : Live M x := by
  rcases s with rfl|⟨p,hp,rfl⟩
  · exact ray_total v
  intro n
  obtain ⟨q,h,hq,a⟩ := quiet_above p n
  obtain ⟨y,g⟩ := long_prefix v hp hq a h
  rw [← finite] at g
  exact Seed59.lift g (by omega)

theorem shadow (v : Valid M o z) (s : Source o x) : Shadow M x := by
  intro r
  obtain ⟨p,hp,h⟩ : ∃ p, 1 ≤ p ∧ ∀ q : ℕ, r.toNat ≤ q → Agree x (pair o p q) r := by
    rcases s with rfl|⟨p,hp,rfl⟩
    · refine ⟨r.toNat+1,by omega,fun q _ => ⟨rfl,?_⟩⟩
      intro i hi
      simp only [ray,pair,decide_eq_decide]
      omega
    refine ⟨p,by omega,fun q h => ⟨rfl,?_⟩⟩
    intro i hi
    simp only [stream,pair,decide_eq_decide]
    omega
  obtain ⟨q,b,hq,a⟩ := quiet_above p r.toNat
  obtain ⟨t,e⟩ := terminal v a hp hq
  exact ⟨_,h q b,t,_,e,v.stops _⟩

end Goldbach18.Seed60
#print axioms Goldbach18.Seed60.live
#print axioms Goldbach18.Seed60.shadow
