import BootOrbit57
/-! A progress lemma for any filling of the seven rows. The argument
of R56 FlowPair56 needs neither primality nor a fixed test language.
If all successful merges on a diagonal take the same time, no
successful pair can ever reach its ordinary target. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Goldbach18.Port56
open Cross49 Seed54
variable {f : Plug} {p q i j : ℕ} {y : Config 18}

theorem Progress.row (v : Progress f) (hp : 1 ≤ p) (hq : 2 ≤ q) :
    reaches (board f) (pair 14 p q) (output 17 (p+q)) ∨ grows f p q := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    rcases hp.eq_or_lt with h|h
    · subst p
      rw [Nat.add_comm 1 q]
      exact .inl ⟨6,by decide,unit f q⟩
    rcases v p q h hq with g|g
    · exact .inr g
    have w := ih (p-1) (by omega) (q:=q+1) (by omega) (by omega)
    unfold grows at w
    rw [show p-1+(q+1)=p+q by omega] at w
    exact w.imp g.trans g.trans

theorem Progress.horizon (v : Progress f) (hp : 1 ≤ p) (hq : 2 ≤ q) (w : ℕ) :
    (∃ u ≤ w, reaches (board f) (pair 14 p q) (output 17 (p+q+2*u))) ∨
    reaches (board f) (pair 14 p q) (pair 14 (p+q+2*w) 2) := by
  induction w with
  | zero =>
    rcases v.row hp hq with h|h
    · exact .inl ⟨0,le_rfl,h⟩
    exact .inr h
  | succ w ih =>
    rcases ih with ⟨u,l,h⟩|h
    · exact .inl ⟨u,by omega,h⟩
    rcases v.row (p:=p+q+2*w) (by omega) (q:=2) le_rfl with g|g
    · exact .inl ⟨w+1,le_rfl,by rw [show p+q+2*(w+1)=p+q+2*w+2 by omega];exact h.trans g⟩
    exact .inr (by rw [show p+q+2*(w+1)=p+q+2*w+2 by omega];exact h.trans g)

theorem Progress.noReturn (v : Progress f) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (old : run (board f) (pair 14 p q) i=some y)
    (new : run (board f) (pair 14 p q) j=some y) (l : i<j) : False := by
  classical
  rcases v.horizon hp hq j with ⟨u,_,t,_,h⟩|⟨t,_,h⟩
  · obtain ⟨_,e,_⟩ := after (halt f _) h new
    obtain ⟨r,m,g⟩ := Rise56.shorten old new l h (by omega)
    obtain ⟨_,a,_⟩ := after (halt f _) g h
    omega
  have hit : ∃ n, run (board f) (pair 14 p q) n=some (pair 14 (p+q+2*j) 2) := ⟨t,h⟩
  have c := Nat.find_spec hit
  have := Last.limit c (end_pair _ _ _) (by omega) (end_pair _ _ _)
  obtain ⟨r,m,g⟩ := Rise56.shorten old new l c (by omega)
  exact m.not_ge (Nat.find_min' hit g)

theorem Progress.noStop (v : Progress f) (h : grows f p q)
    (pos : 1 ≤ p+q) (z : reaches (board f) (pair 14 p q) (output 17 (p+q))) : False := by
  obtain ⟨_,_,w⟩ := h
  obtain ⟨_,_,g⟩ := z
  obtain ⟨_,_,u⟩ := after (halt f _) g w
  obtain ⟨_,t⟩ := v.finish (p:=p+q) (q:=2) (by omega) le_rfl u (halt f _)
  have := Unit51.length_eq t
  omega

structure Uniform (f : Plug) (S : ℕ → ℕ → Prop) (T : ℕ → ℕ) : Prop where
  pos : ∀ n, 4 ≤ n → 0 < T n
  hit : ∀ p q, 2 ≤ p → 2 ≤ q → S p q →
    run (board f) (pair 14 p q) (T (p+q))=some (pair 14 (p+q) 2)
  miss : ∀ p q, 2 ≤ p → 2 ≤ q → ¬S p q → drops f p q

namespace Uniform
variable {S : ℕ → ℕ → Prop} {T : ℕ → ℕ} (u : Uniform f S T)
include u

theorem progress : Progress f := by
  intro a b x y
  by_cases w : S a b
  · exact .inl ⟨_,u.pos _ (by omega),u.hit a b x y w⟩
  exact .inr (u.miss _ _ x y w)

lemma finishRow (hp : 1 ≤ p) (hq : 2 ≤ q) :
    reaches (board f) (pair 14 p q) (output 17 (p+q)) ∨
    ∃ t, run (board f) (pair 14 p q) (t + T (p+q))=some (pair 14 (p+q) 2) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    rcases hp.eq_or_lt with h|h
    · subst p
      rw [Nat.add_comm 1 q]
      exact .inl ⟨6,by decide,unit f q⟩
    by_cases w : S p q
    · exact .inr ⟨0,by rw [Nat.zero_add]; exact u.hit _ _ h hq w⟩
    have r := u.miss p q h hq w
    have z := ih (p-1) (by omega) (q:=q+1) (by omega) (by omega)
    rw [show p-1+(q+1)=p+q by omega] at z
    rcases z with z|⟨t,z⟩
    · exact .inl (r.trans z)
    obtain ⟨b,_,g⟩ := r
    exact .inr ⟨b+t,by rw [Nat.add_assoc,run_add,g];exact z⟩

theorem exactDrop (hp : 2 ≤ p) (hq : 2 ≤ q) :
    drops f p q ↔ ¬S p q := by
  refine ⟨fun r w => ?_,u.miss _ _ hp hq⟩
  have x := u.hit _ _ hp hq w
  have h := u.finishRow (p:=p-1) (q:=q+1) (by omega) (by omega)
  rw [show p-1+(q+1)=p+q by omega] at h
  rcases h with g|⟨t,g⟩
  · exact u.progress.noStop ⟨_,u.pos _ (by omega),x⟩ (by omega) (r.trans g)
  obtain ⟨b,hb,z⟩ := r
  have v : run (board f) (pair 14 p q) (b+(t+T (p+q)))=some (pair 14 (p+q) 2) := by
    rw [run_add,z]
    exact g
  exact u.progress.noReturn (by omega) hq x v (by omega)

end Uniform
namespace Wheel57

theorem uniform : Uniform rows (fun a b => sieve a ∧ sieve b) (fun n => 6*n+12) where
  pos := by intros;omega
  hit := fun _ _ hp hq w => sync hp hq w.1 w.2
  miss := fun _ _ hp hq => (works.updates _ _ hp hq).2

theorem exactDrop (hp : 2 ≤ p) (hq : 2 ≤ q) :
    drops rows p q ↔ ¬(sieve p ∧ sieve q) := uniform.exactDrop hp hq

theorem exactGrowth (hp : 2 ≤ p) (hq : 2 ≤ q) :
    grows rows p q ↔ ∃ a, 2 ≤ a ∧ a ≤ p ∧ sieve a ∧ sieve (p+q-a) := by
  refine ⟨?_,seek p q hp hq⟩
  intro g
  by_contra! h
  apply works.progress.noStop g (by omega)
  clear g
  have z : 1 ≤ p := by omega
  clear hp
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    rcases z.eq_or_lt with x|x
    · subst p
      rw [Nat.add_comm 1 q]
      exact ⟨6,by decide,unit rows q⟩
    have t : drops rows p q := (exactDrop x hq).mpr (by
      rintro ⟨a,b⟩
      exact h p x le_rfl a (by rwa [show p+q-p=q by omega]))
    have w := ih (p-1) (by omega) (q:=q+1) (by omega)
      (fun i a b c => by rw [show p-1+(q+1)=p+q by omega];exact h i a (by omega) c)
      (by omega)
    rw [show p-1+(q+1)=p+q by omega] at w
    exact t.trans w

end Wheel57
end Goldbach18.Port56
#print axioms Goldbach18.Port56.Progress.noReturn
#print axioms Goldbach18.Port56.Uniform.exactDrop
#print axioms Goldbach18.Port56.Wheel57.exactDrop
#print axioms Goldbach18.Port56.Wheel57.exactGrowth
