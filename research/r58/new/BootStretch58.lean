import BootStrip58
/-! Inserting ones inside a protected stretch. The physical head can
enter the stretch arbitrarily many times, from either side. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Strip58
open Seed55 Twin33 Cross48
variable {k : ℕ} {M : Machine k} {l h i j : ℤ} {a b : Fin k}
  {x y u v : A k} {n D : ℕ}

def Solid (l h : ℤ) (t : ℤ → Bool) := ∀ i, l ≤ i → i ≤ h → t i=true
def Out (l h : ℤ) (x : A k) := x.p<l ∨ h<x.p

inductive Dry (M : Machine k) (l h : ℤ) : A k → A k → ℕ → Prop where
  | stop {x : A k} (clean : Solid l h x.tape) : Dry M l h x x 0
  | next {x u y : A k} {n : ℕ} (clean : Solid l h x.tape)
      (e : Rel M x u) (rest : Dry M l h u y n) : Dry M l h x y (n+1)

def spread (h : ℤ) (D : ℕ) (t : ℤ → Bool) (i : ℤ) :=
  if i ≤ h then t i else if i ≤ h+D then true else t (i-D)
def bias (h : ℤ) (D : ℕ) (i : ℤ) : ℤ := if i ≤ h then 0 else D
def moved (h : ℤ) (D : ℕ) (i : ℤ) (x : A k) : A k :=
  ⟨x.q,x.p+bias h D i,spread h D x.tape⟩
abbrev expand (h : ℤ) (D : ℕ) (x : A k) := moved h D x.p x

lemma outsideStep (e : Rel M x u) (h : ℤ) (D : ℕ) :
    Rel M (expand h D x) (moved h D x.p u) := by
  obtain ⟨w,d,r,p,t⟩ := e
  refine ⟨w,d,?_,?_,?_⟩
  · have a : spread h D x.tape (x.p + bias h D x.p)=x.tape x.p := by
      unfold spread bias
      split_ifs <;> first | omega | simp
    change act M x.q (spread h D x.tape (x.p + bias h D x.p))=_
    rw [a]
    exact r
  · change u.p+bias h D x.p = x.p+bias h D x.p+dir d
    omega
  intro j
  change spread h D u.tape j=if j=x.p+bias h D x.p then w else spread h D x.tape j
  unfold spread bias
  simp only [t]
  split_ifs <;> first | rfl | omega

lemma solidSpread (g : Solid l h x.tape) (D : ℕ) : Solid l (h+D) (spread h D x.tape) := by
  intro i a b
  unfold spread
  split_ifs <;> first | rfl | omega | exact g _ (by omega) (by omega)

lemma Line.walk (w : Line M l h a i b j) {t : ℤ → Bool} (g : Solid l h t) :
    Goes M (Seed55.view ⟨a,i,t⟩) (Seed55.view ⟨b,j,t⟩) := by
  induction w with
  | refl => exact Goes.refl _ _
  | @next a b c i j u d x y z p _ ih =>
    have e : Rel M ⟨a,i,t⟩ ⟨b,j,t⟩ := by
      refine ⟨true,d,?_,p,?_⟩
      · change act M a (t i)=_
        rwa [g i x y]
      intro r
      change t r=if r=i then true else t r
      split
      · subst r; exact g _ x y
      rfl
    exact Goes.trans ⟨1,e.act_eq⟩ ih

lemma Dry.first (w : Dry M l h x y n) : Solid l h x.tape := by
  cases w with
  | stop a => exact a
  | next a _ _ => exact a

lemma Dry.last (w : Dry M l h x y n) : Solid l h y.tape := by
  induction w with
  | stop a => exact a
  | next _ _ _ ih => exact ih

lemma Dry.leave (w : Dry M l h x y n) (endOut : Out l h y) :
    ∃ m ≤ n, ∃ v, Out l h v ∧ Dry M l h v y m ∧
      x.tape=v.tape ∧ Line M l h x.q x.p v.q v.p := by
  induction w with
  | stop c => exact ⟨0,le_rfl,_,endOut,.stop c,rfl,.refl _ _⟩
  | @next x u y n c e w ih =>
    by_cases z : Out l h x
    · exact ⟨n+1,le_rfl,x,z,.next c e w,rfl,.refl _ _⟩
    have inside : l ≤ x.p ∧ x.p ≤ h := by unfold Out at z;omega
    obtain ⟨m,le,v,o,t,g,p⟩ := ih endOut
    obtain ⟨q,d,r,s,a⟩ := e
    have bit := w.first _ inside.1 inside.2
    rw [a,ite_eq_left rfl] at bit
    rw [c _ inside.1 inside.2,bit] at r
    refine ⟨m,by omega,v,o,t,?_,.next inside.1 inside.2 r s p⟩
    rw [←g]
    funext i
    rw [a]
    split
    · subst i; exact (c _ inside.1 inside.2).trans bit.symm
    rfl

theorem transfer (wide : l+k ≤ h+1) (many : ∀ d : ℕ, 0 < d → d ≤ k → d ∣ D)
    (e : Rel M x u) (outside : Out l h x) (back : Out l h v)
    (p : Line M l h u.q u.p v.q v.p) (same : u.tape=v.tape)
    (c : Solid l h u.tape) :
    Goes M (Seed55.view (expand h D x)) (Seed55.view (expand h D v)) := by
  have g : Line M l (h+D) u.q (u.p+bias h D x.p) v.q (v.p+bias h D v.p) := by
    have := e.distance
    unfold Out at outside back
    unfold bias
    split_ifs with y z z
    · simp only [add_zero]
      exact p.widen (by omega)
    · rw [add_zero]
      exact p.liftR (by omega) many
    · rw [add_zero]
      exact p.liftL (by omega) many
    exact p.shift _ (by omega) le_rfl
  have middle := g.walk (solidSpread c D)
  apply Goes.trans (show Goes M _ (Seed55.view (moved h D x.p u)) from
    ⟨1,(outsideStep e h D).act_eq⟩)
  unfold expand moved
  rw [←same]
  exact middle

theorem extend (wide : l+k ≤ h+1) (many : ∀ d : ℕ, 0 < d → d ≤ k → d ∣ D)
    (w : Dry M l h x y n) (outside : Out l h x) (endOut : Out l h y) :
    Goes M (Seed55.view (expand h D x)) (Seed55.view (expand h D y)) := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    cases w with
    | stop => exact Goes.refl _ _
    | next c e r =>
      obtain ⟨m,le,v,o,t,g,p⟩ := r.leave endOut
      exact (transfer wide many e outside o p g r.first).trans (ih m (by omega) t o)
end Goldbach18.Strip58
#print axioms Goldbach18.Strip58.transfer
#print axioms Goldbach18.Strip58.extend
