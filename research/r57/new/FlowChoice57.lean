import FlowOpposite57
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow57
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55 Flow56 Finset
variable {i j k t u a b n m r s p q L x T : ℕ}


theorem many_traps (z : short T) (c : pos T=k) (e : 8*x ≤ k)
    (l : testLength k x ≤ n) (h : n ≤ k^2/2) :
    x^2 ≤ (catalog (traps k T n) n).card := by
  classical
  have w : ∀ p : ℕ × ℕ, p∈targets x →
      ∃ t∈traps k T n, word (t+(n-testLength k x)) (testLength k x)=
        branch (level k p.1 p.2) (2*p.2) (testLength k x) := by
    rintro ⟨i,b⟩ d
    exact obstacle z c e d l h
  choose! t a b using w
  have g : (targets x).card=x^2 := by
    rw [targets,card_product,Nat.card_Icc,Nat.card_Ico,
      show x+1-1=x by omega,show 2*x-x=x by omega,pow_two]
  rw [←g]
  apply card_le_card_of_injOn (fun p => word (t p) n)
  · intro p u
    exact mem_image.mpr ⟨_,a p u,rfl⟩
  rintro ⟨i,q⟩ d ⟨j,r⟩ f eq
  have u := window_back eq l
  rw [b _ d,b _ f] at u
  obtain ⟨v,y⟩ := Flow57.decode (geometry e d).2.2.2.2.2.1 (geometry e f).2.2.2.2.2.1 u
  have := (geometry e d).2.2.2.2.1
  have := (geometry e f).2.2.2.2.1
  unfold level at *
  exact Prod.ext (show i=j by omega) (show q=r by omega)

/-- The observer knows every position, state and read bit in the
window, and also the current position and state. -/
abbrev Observer (n : ℕ) := (Fin n → ℤ × State × Bool) → ℤ → State → Bool

def prediction (f : Observer n) (t : ℕ) :=
  f (watch t n) (pos (t+n)) (visit (t+n)).1

def Home (k t n : ℕ) := (∀ i<n, (k:ℤ) ≤ pos (t+i)) ∧
    pos (t+n)=(k:ℤ)-1 ∧ (visit (t+n)).1=.I

noncomputable def lateStarts (k T n : ℕ) : Finset ℕ := by
  classical
  exact (Ico (Flow54.start k) (T-n)).filter fun t => Home k t n ∧ (visit (t+n)).2=false

noncomputable def wrong (k T : ℕ) (f : Observer n) : Finset ℕ := by
  classical
  exact (range (T-n)).filter fun t => Home k t n ∧ prediction f t ≠ (visit (t+n)).2

theorem trapped (a : t ∈ traps k T n) :
    t+n < Flow54.start k ∧ Home k t n ∧
    ∃ u∈lateStarts k T n, Barrier k t u n := by
  classical
  obtain ⟨_,e,u,p,d,b⟩ := mem_filter.mp a
  have x : Home k t n :=
    ⟨fun _ h => (b.right _ h).1,b.place.1,congrArg Prod.fst b.old⟩
  have y : Home k u n :=
    ⟨fun _ h => (b.right _ h).2,b.place.2,congrArg Prod.fst b.new⟩
  exact ⟨e,x,u,mem_filter.mpr ⟨mem_Ico.mpr ⟨p,by omega⟩,y,congrArg Prod.snd b.new⟩,b⟩

theorem trap_late (k T n : ℕ) : catalog (traps k T n) n ⊆ catalog (lateStarts k T n) n := by
  intro w h
  obtain ⟨t,p,rfl⟩ := mem_image.mp h
  obtain ⟨u,a,b⟩ := (trapped p).2.2
  exact mem_image.mpr ⟨u,a,watch_bit b.observe.symm⟩

theorem trap_miss (k T : ℕ) (f : Observer n) :
    catalog (traps k T n) n ⊆ catalog (wrong k T f) n := by
  classical
  intro w h
  obtain ⟨t,p,rfl⟩ := mem_image.mp h
  obtain ⟨q,y,u,a,b⟩ := trapped p
  obtain ⟨v,d,_⟩ := mem_filter.mp a
  obtain ⟨g,l⟩ := mem_Ico.mp v
  have ew : prediction f t=prediction f u := by
    rw [prediction,prediction,b.observe,b.old,b.new,b.place.1,b.place.2]
  by_cases m : prediction f t = (visit (t+n)).2
  · rw [ew,b.old] at m
    refine mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_range.mpr l,d,?_⟩,watch_bit b.observe.symm⟩
    rw [m,b.new];decide
  exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr (by omega),y,m⟩,rfl⟩

theorem same_square (z : short T) (c : pos T=k) (e : 8*x ≤ k)
    (l : testLength k x ≤ n) (h : n ≤ k^2/2) :
    x^2 ≤ (catalog (traps k T n) n).card ∧
    x^2 ≤ (catalog (lateStarts k T n) n).card ∧
    ∀ f : Observer n, x^2 ≤ (catalog (wrong k T f) n).card := by
  have y := many_traps z c e l h
  exact ⟨y,y.trans (card_le_card (trap_late _ _ _)),
    fun f => y.trans (card_le_card (trap_miss _ _ f))⟩

end New18.Room.Flow57
#print axioms New18.Room.Flow57.many_traps
#print axioms New18.Room.Flow57.trapped
#print axioms New18.Room.Flow57.trap_late
#print axioms New18.Room.Flow57.trap_miss
#print axioms New18.Room.Flow57.same_square
