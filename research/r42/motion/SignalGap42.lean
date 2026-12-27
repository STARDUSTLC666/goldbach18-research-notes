import SignalGuard42
/-! Sparse positive acceptance versus the distance between checkpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace New18.Room.Probe42
open Head Fork41
variable {A : Type} {G : Guard A} {B k L t : ℕ}

def checkpoint (G : Guard A) (t : ℕ) :=
  ∃ a, G.ok a (run fullStep fullBlank t)

lemma first (G : Guard A) : checkpoint G 0 := G.initial

lemma speed (t : ℕ) : pos t≤(t:ℤ) := by
  rw [←Mark33.blank_drift]
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [drift,delta]
    split <;> omega

private theorem last_checkpoint (G : Guard A) (t : ℕ) (p : 0<t) :
    ∃ u<t, checkpoint G u ∧ ∀ j, 0<j → checkpoint G (u+j) → t≤u+j := by
  induction t,p using Nat.le_induction with
  | base => exact ⟨0,by decide,first G,fun j l _ => by omega⟩
  | succ t _ ih =>
    by_cases d : checkpoint G t
    · exact ⟨t,by omega,d,fun j l _ => by omega⟩
    obtain ⟨u,f,c,v⟩ := ih
    refine ⟨u,by omega,c,?_⟩
    intro j l b
    have := v j l b
    have e : t≠u+j := fun e => d (e.symm ▸ b)
    omega

/-- At the last checkpoint before entry to the D sweep, *every* positive
jump to a sparsely certified configuration incurs the following cost.
The lag t-u is explicit. -/
theorem crossing (G : Guard A) (k : ℕ) (p : 0<k) :
    ∃ t u, pos t=2*(k:ℤ)+3 ∧ u<t ∧ checkpoint G u ∧
      ∀ j, 0<j → ∀ S, admits G (run fullStep fullBlank (u+j)) S →
      t≤u+j ∧ k+(t-u)≤j+max 7 (3*S.card-9) := by
  obtain ⟨t,d,h⟩ := interval G k p
  have r := speed t
  obtain ⟨u,l,b,g⟩ := last_checkpoint G t (by omega)
  refine ⟨t,u,d,l,b,?_⟩
  intro j v S w
  have a := g j v (w _ ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩ (unchanged _))
  refine ⟨a,?_⟩
  by_cases e : u+j-t+8≤k
  · have y := h (u+j-t) e S
    rw [show t+(u+j-t)=u+j by omega] at y
    have q := (y w).2
    omega
  omega

def sparse (G : Guard A) (B : ℕ) :=
  ∀ t, checkpoint G t →
    ∃ S : Finset ℕ, S.card≤B ∧ admits G (run fullStep fullBlank t) S

def short (G : Guard A) (L : ℕ) :=
  ∀ u, checkpoint G u → ∃ j, 0<j ∧ j≤L ∧ checkpoint G (u+j)

/-- A fixed sparse budget forces checkpoint-free intervals of every length
arbitrarily late on the actual blank trajectory. -/
theorem holes (s : sparse G B) (N T : ℕ) :
    ∃ t≥T, ∀ i≤N, ¬checkpoint G (t+i) := by
  obtain ⟨t,d,h⟩ := interval G (N+T+3*B+8) (by omega)
  have := speed t
  refine ⟨t,by omega,?_⟩
  intro i l v
  obtain ⟨S,z,w⟩ := s _ v
  have r := (h i (by omega) S w).2
  omega

/-- Jumps may be nondeterministic, only the actual orbit matters for
the query and jump bounds. No simultaneous uniform bounds are possible. -/
theorem incompatible_bounds (G : Guard A) (s : sparse G B) (l : short G L) : False := by
  obtain ⟨t,u,_,d,b,r⟩ := crossing G (L+3*B+8) (by omega)
  obtain ⟨j,p,q,v⟩ := l u b
  obtain ⟨S,a,w⟩ := s _ v
  have := (r j p S w).2
  omega
end New18.Room.Probe42
#print axioms New18.Room.Probe42.crossing
#print axioms New18.Room.Probe42.holes
#print axioms New18.Room.Probe42.incompatible_bounds
