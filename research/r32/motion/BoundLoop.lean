import BoundSeed
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace New18.Room.Orbit31
open Control

structure Circuit (x : Conf) : Prop where
  atO : x.s=.O
  bound : ∃ B : ℕ, ∀ y, Go x y → mass y + y.l.length ≤ B
  back : ∀ y, Go x y → Go y x

variable {x : Conf}

lemma finite_bound (x : Conf) (n : ℕ) :
    ∃ B : ℕ, ∀ i≤n, mass (run step x i) + (run step x i).l.length ≤ B := by
  induction n with
  | zero =>
    exact ⟨mass x+x.l.length,fun i hi => by rw [show i=0 by omega];exact le_rfl⟩
  | succ n ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨m + (mass (run step x (n+1)) + (run step x (n+1)).l.length),?_⟩
    intro i hi
    by_cases e : i=n+1
    · subst i;omega
    have := h i (by omega)
    omega

lemma circuit_of_repeat (hO : x.s=.O) {p : ℕ} (hp : 0<p) (h : run step x p=x) :
    Circuit x := by
  have peel (i : ℕ) : ∃ j≤p, run step x i=run step x j := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases e : i≤p
      · exact ⟨i,e,rfl⟩
      obtain ⟨j,hj,u⟩ := ih (i-p) (by omega)
      exact ⟨j,hj,by conv => lhs; rw [show i=p+(i-p) by omega,run_add,h]
                     exact u⟩
  refine ⟨hO,?_,?_⟩
  · obtain ⟨B,b⟩ := finite_bound x p
    refine ⟨B,?_⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj,u⟩ := peel i
    rw [u];exact b _ hj
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,hj,u⟩ := peel i
  exact ⟨p-j,by rw [u,←run_add,Nat.add_sub_cancel' hj,h]⟩

lemma Circuit.exclude (cy : Circuit x) {y : Conf} (g : Go x y)
    (P : Conf → Prop) (a : P y) (keep : ∀ z, P z → P (step z)) (no : ∀ z, P z → z.s≠.O) :
    False := by
  have hold (i : ℕ) : P (run step y i) := by
    induction i with
    | zero => exact a
    | succ i ih => exact keep _ ih
  obtain ⟨i,h⟩ := cy.back _ g
  exact no _ (hold i) (by rw [h,cy.atO])

lemma Circuit.no_H (cy : Circuit x) (r : Tape) (g : Go x (L .H [] r)) : False := by
  apply cy.exclude g (fun y => ∃ t, y=L .H [] t) ⟨r,rfl⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨false::t,rfl⟩
  rintro _ ⟨t,rfl⟩
  intro e;cases e

lemma Circuit.no_P (cy : Circuit x) (r : Tape) (g : Go x (L .P [] r)) : False := by
  apply cy.exclude g (fun y => ∃ t, y=L .P [] t) ⟨r,rfl⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨true::t,rfl⟩
  rintro _ ⟨t,rfl⟩
  intro e;cases e

lemma Circuit.no_two (cy : Circuit x) (l r : Tape)
    (g : Go x (checkpoint l (true::true::false::r))) : False := by
  let a := R .M (true::false::l) (true::false::r)
  let b := R .F (true::true::false::l) (false::r)
  have v : Go x a := chain g (into (s:=.O) (a:=true) (b:=true) (t:=.M) rfl _ _)
  apply cy.exclude v (fun y => y=a ∨ y=b) (.inl rfl)
  · rintro _ (rfl|rfl)
    · exact .inr (rstep (s:=.M) (a:=true) (b:=true) (t:=.F) rfl _ _)
    · exact .inl rfl
  rintro _ (rfl|rfl) <;> intro e <;> cases e

lemma greatest {P : Tape → Tape → Prop} (f : Tape → Tape → ℕ)
    (seed : ∃ l r, P l r) (B : ℕ) (b : ∀ l r, P l r → f l r ≤ B) :
    ∃ l r, P l r ∧ ∀ a t, P a t → f a t≤f l r := by
  induction B with
  | zero =>
    obtain ⟨l,r,v⟩ := seed
    exact ⟨l,r,v,fun a t p => by have := b a t p;omega⟩
  | succ B ih =>
    by_cases e : ∃ l r, P l r ∧ f l r=B+1
    · obtain ⟨l,r,v,w⟩ := e
      exact ⟨l,r,v,fun a t p => by rw [w];exact b a t p⟩
    apply ih
    intro l r v
    have u := b l r v
    have c : f l r ≠ B+1 := fun h => e ⟨l,r,v,h⟩
    omega

structure Top (x : Conf) (M : ℕ) : Prop extends Circuit x where
  cap : ∀ a b, Go x (checkpoint a b) → marks a + marks b ≤ M

def High (x : Conf) (M : ℕ) (l r : Tape) :=
  Go x (checkpoint l r) ∧ marks l+marks r=M

lemma select_top (l r : Tape) (cy : Circuit (checkpoint l r)) :
    ∃ M a b, Top (checkpoint l r) M ∧ High (checkpoint l r) M a b := by
  obtain ⟨B,b⟩ := cy.bound
  let P := fun u v => Go (checkpoint l r) (checkpoint u v)
  have bd : ∀ u v, P u v → marks u+marks v≤B := by
    intro u v g
    have h := b _ g
    rw [mass_checkpoint] at h
    omega
  obtain ⟨a,t,g,h⟩ := greatest (P:=P) (fun u v => marks u+marks v) ⟨l,r,stay _⟩ B bd
  exact ⟨_,a,t,⟨cy,h⟩,g,rfl⟩

end New18.Room.Orbit31
#print axioms New18.Room.Orbit31.select_top
#print axioms New18.Room.Orbit31.circuit_of_repeat
