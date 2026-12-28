import FlowWord60
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow60
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58 Flow59
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}



/-- The exceptional ordinary size-four pair at the start of row one is
preceded by a long run of ones. It therefore cannot activate the test. -/
theorem forces (g : Trigger c t) :
    ∃ k : ℕ, Broken k ∧ c+1=k ∧ t+5=atRow k 4 := by
  obtain ⟨k,q,e,v,a,b⟩ := identifies g
  have y := Flow54.opening v.config (by decide)
  have m : 2≤k := by
    by_contra! h
    have z : k=1 := by omega
    subst k
    have u : Launch 1 (t+5) := ⟨y,v.head⟩
    obtain ⟨s,d⟩ := Flow58.source u
    have w := Flow59.marker (k:=0) s
    change Signal 0 (Flow54.start 1) at w
    rw [←d] at w
    have f := g.1.1
    rw [show c=0 by omega,w.2.2 _ (by omega) (by omega)] at f
    contradiction
  have h : Flow54.Echo 1 (t+5) := ⟨y,by rw [v.head];omega⟩
  have z := Flow54.forced h (by decide) v.head
  exact ⟨k,z,e,Flow54.unique_echo h (Flow54.simultaneous z (by decide) m).1 (by decide)⟩

theorem yields_trigger (z : Broken k) :
    ∃ t, Trigger ((k:ℤ)-1) t ∧ t+5=atRow k 4 := by
  have y := not_early z
  have r : 5+other k 5=2*k+4 := by unfold other;omega
  have b : 2 ≤ other k 5 := by unfold other;omega
  obtain ⟨t,_,h,a,d,m⟩ :=
    exact_phase (entered z r (by decide) b) (by decide) b (missed z r (by decide) b)
  have g : t+5=atRow k 4 := h.trans (row_next r (by decide) b).symm
  have p : 4+other k 4=2*k+4 := by unfold other;omega
  have q : 2 ≤ other k 4 := by unfold other;omega
  obtain ⟨u,_,l,_,j,_⟩ :=
    exact_phase (entered z p (by decide) q) (by decide) q (missed z p (by decide) q)
  rw [wait_four] at l
  exact ⟨t,⟨⟨a,d⟩,m,by rwa [show t+61=u+1 by omega]⟩,g⟩

theorem exact (c : ℤ) (t : ℕ) : Trigger c t ↔
    ∃ k : ℕ, Broken k ∧ c+1=k ∧ t+5=atRow k 4 := by
  refine ⟨forces,?_⟩
  rintro ⟨k,b,y,e⟩
  obtain ⟨u,m,g⟩ := yields_trigger b
  rwa [show t=u by omega,show c=(k:ℤ)-1 by omega]

theorem at_most_one (a : Trigger c t) (b : Trigger d u) : c=d ∧ t=u := by
  obtain ⟨k,x,y,z⟩ := forces a
  obtain ⟨j,r,s,w⟩ := forces b
  have e := same_layer x r
  subst j
  omega

theorem forbidden : FullNoRepeat ↔ ∀ c : ℤ, ∀ t : ℕ, ¬Trigger c t := by
  constructor
  · intro h c t g
    obtain ⟨k,z,_⟩ := forces g
    exact z.2 (raw_fresh.mp h (k+1) _ (by omega))
  intro h
  apply raw_fresh.mpr
  intro n
  by_contra a
  obtain ⟨k,_,b⟩ := broken_before a
  obtain ⟨t,g,_⟩ := yields_trigger b
  exact h _ t g

theorem four_samples : FullNoRepeat ↔ ∀ c : ℤ, ∀ t : ℕ,
    Flow41.square t c=false → Flow41.square (t+1) c=true →
    Flow41.square (t+5) c=false → Flow41.square (t+61) c=false := by
  rw [forbidden]
  constructor
  · intro h c t a b y
    exact (Bool.not_eq_true _).mp fun z => h c t ⟨⟨a,b⟩,y,z⟩
  rintro y c t ⟨⟨a,b⟩,h,z⟩
  rw [y c t a b h] at z
  contradiction
end New18.Room.Flow60

#print axioms New18.Room.Flow60.forces
#print axioms New18.Room.Flow60.yields_trigger
#print axioms New18.Room.Flow60.exact
#print axioms New18.Room.Flow60.at_most_one
#print axioms New18.Room.Flow60.forbidden
#print axioms New18.Room.Flow60.four_samples
