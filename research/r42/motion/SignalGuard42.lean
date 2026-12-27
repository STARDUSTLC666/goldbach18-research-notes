import SignalLocal42
/-! A checkpoint proof may carry arbitrary auxiliary information and may
choose positive jumps of arbitrary length. Safety concerns the concrete
configurations admitted by each certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace New18.Room.Probe42
open Fork41 Head Rotor34
variable {A : Type} {x y : FullConf} {k m i : ℕ} {S : Finset ℕ}

structure Guard (A : Type) where
  ok : A → FullConf → Prop
  initial : ∃ a, ok a fullBlank
  forward : ∀ a x, ok a x → ∃ j b, 0<j ∧ ok b (run fullStep x j)
  safe : ∀ a x, ok a x → ¬ Locked x

variable {G : Guard A} {a : A}

/-- A positive witness for acceptance. All cells on the nonnegative
side can be inspected freely. Even the auxiliary proof can change.
Unobserved edits need only be covered when they affect at most six cells
in a single interval of length seven. -/
def admits (G : Guard A) (x : FullConf) (S : Finset ℕ) :=
  ∀ y, alike x y S → small x y → ∃ b, G.ok b y

lemma later (h : G.ok a x) (i : ℕ) :
    ∃ j b, i≤j ∧ G.ok b (run fullStep x j) := by
  induction i with
  | zero => exact ⟨0,a,le_rfl,h⟩
  | succ i ih =>
    obtain ⟨j,b,l,r⟩ := ih
    obtain ⟨s,c,p,g⟩ := G.forward _ _ r
    rw [←run_add] at g
    exact ⟨j+s,c,by omega,g⟩

theorem cannot_lock (h : G.ok a x) (i : ℕ) : ¬Locked (run fullStep x i) := by
  intro f
  obtain ⟨j,b,l,r⟩ := later h i
  have e := propagate ((locked_iff _).mp f) (j-i)
  rw [←run_add,show i+(j-i)=j by omega] at e
  exact G.safe _ _ r ((locked_iff _).mpr e)

theorem Guard.fresh (G : Guard A) : FullNoRepeat := by
  by_contra v
  obtain ⟨t,z⟩ := repeat_iff_signal.mp v
  obtain ⟨a,h⟩ := G.initial
  exact cannot_lock h _ (forecast z).1

def dyed (x : FullConf) : FullConf := (.D,x.2)

lemma accepted (f : admits G x S) (d : x.1=.D ∨ x.1=.Q) :
    restricted (dyed x) S := by
  intro y e l m p g
  let z : FullConf := (x.1,y.2)
  have r : alike x z S := ⟨rfl,e.2.1,e.2.2⟩
  obtain ⟨b,h⟩ := f z r l
  have o : y.2 0=true := by
    have v := g.2.1 m p le_rfl
    simpa [Landing] using v
  have u := (both_way (x:=z) d o).1
  have eq : fullStep y=fullStep z := by
    have l : y=(.D,z.2) := Prod.ext g.1 rfl
    exact (congrArg fullStep l).trans u
  have a : run fullStep y (m+20)=run fullStep z (m+20) := by
    rw [show m+20=1+(m+19) by omega,run_add,run_add fullStep z]
    change run fullStep (fullStep y) _=run fullStep (fullStep z) _
    rw [eq]
  have t := (word_lock g p).1
  rw [a] at t
  exact cannot_lock h _ t

lemma still_long (h : corridor k x) (l : i≤k) :
    let y := run fullStep x i
    (y.1=.D ∨ y.1=.Q) ∧ corridor (k-i) (dyed y) := by
  obtain ⟨a,_⟩ := backwards h.1 (fun j l => (h.2 j).mpr (by omega)) l
  dsimp only
  rw [a]
  refine ⟨?_,rfl,?_⟩
  · change (if i=0 then State.D else .Q)=.D ∨ (if i=0 then State.D else .Q)=.Q
    split <;> simp
  intro j
  change x.2 (-(j:ℤ)-i)=true ↔ _
  rw [show -(j:ℤ)-i= -((j+i:ℕ):ℤ) by omega,h.2]
  omega

/-- Every safe proof that resumes from the blank encounters these
intervals. The bound applies at any offset where the proof checkpoints. -/
theorem interval (G : Guard A) (k : ℕ) (p : 0<k) :
    ∃ t, pos t=2*(k:ℤ)+3 ∧ ∀ i, i+8≤k → ∀ S,
      admits G (run fullStep fullBlank (t+i)) S →
      k-i ∈ S ∧ (k-i+2)/3+3 ≤ S.card := by
  obtain ⟨t,d,h,_⟩ := enters (raw_fresh.mp G.fresh k) p
  refine ⟨t,d,?_⟩
  intro i l S a
  rw [run_add] at a
  obtain ⟨s,q⟩ := still_long h (i:=i) (by omega)
  exact necessity q (by omega) ((local_iff q).mp (accepted a s))
end New18.Room.Probe42
#print axioms New18.Room.Probe42.Guard.fresh
#print axioms New18.Room.Probe42.accepted
#print axioms New18.Room.Probe42.interval
