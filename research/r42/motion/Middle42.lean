import Menu42
import Ladder42
/-! Application to the first physical P crossing alone. Excluding even a
single prescribed position in each filled tape is already enough. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace New18.Room.Flow42
open FirstOrder Language Language.presburger
open Head Rotor34 Flow41
variable {I : Fence} {k : ℕ} {A : Set ℕ} {α : Type*}

/-- Exactly the P tape with its head one cell left of the midpoint
of the segment of ones, at the correct absolute position. -/
def Middle (I : Fence) (k : ℕ) := strip I k (k+2) (k+2)
def Avoid (I : Fence) := ∀ k, ¬Middle I k

lemma middle_actual (h : Stable I) (s : Start I) (b : Broken k) : Middle I k := by
  have e : k+2+(k+2)=2*k+4 := by omega
  have v := (snapshots b (p:=k+2) (by omega) (by omega)).tape
  have g := h.iterate s (point k (k+2))
  rw [zero_add,Mark33.blank_drift,v.2.1,read_whole e v] at g
  exact g

theorem every_top (h : Stable I) (s : Start I) (f : Avoid I) : ∀ k, top I k := by
  intro k
  have b : Good k := by
    by_contra m
    obtain ⟨j,_,l⟩ := broken_before m
    exact f j (middle_actual h s l)
  obtain ⟨t,v⟩ := b.stage
  have u := h.iterate s t
  rw [zero_add,Mark33.blank_drift,v.atPos,full_run,v.atPair,readout_pair] at u
  exact u

/-- No finite list of additive first-order tests can describe just
the P section of an inductive proof avoiding the first crossing.
Even selecting a test separately on each row cannot suffice. -/
theorem middle_obstruction [Finite α] (F : α → Label)
    (l : ∀ i, A.Definable presburger (grid (F i)))
    (h : Stable I) (s : Start I) (f : Avoid I) (a d : ℕ) (hd : 0<d) :
    ∃ b e : ℕ, 0<e ∧ ray b e ⊆ ray (2*a) (2*d) ∧
      ∀ k∈ray b e, ∀ i, ¬Agree (atP I) (F i) k := by
  obtain ⟨b,e,_,v,w,r⟩ := uniform_failure F l (2*a) (2*d) (by omega)
  refine ⟨b,e,v,w,?_⟩
  intro k m
  obtain ⟨n,y⟩ := w m
  have u : a+n*d+(a+n*d)=k := by rw [←y];ring
  apply r k m I (atP I) h h.inP (every_top h s f k)
  refine ⟨a+n*d,a+n*d,u,?_⟩
  rw [atP,u,show 2*(a+n*d)+2=k+2 by omega]
  exact f k

theorem single_middle (h : Stable I) (s : Start I)
    (d : A.Definable presburger (grid (atP I))) : ∃ k, Middle I k := by
  by_contra! f
  obtain ⟨b,e,_,_,r⟩ := middle_obstruction (fun _ : Unit => atP I) (fun _ => d) h s f 0 1
    (by decide)
  exact r b ⟨0,by simp⟩ () (fun _ _ _ => Iff.rfl)

/-- This statement uses just the full tape and the physical head.
In particular it applies to a purported invariant preserving balance. -/
theorem inevitable_tilt (h : Stable I) (s : Start I)
    (d : A.Definable presburger (grid (atP I))) :
    ∃ a x l, I a x ∧ 2≤l ∧ flat x l (l+2) := by
  obtain ⟨k,u⟩ := single_middle h s d
  exact ⟨_,_,k+2,u,by omega,as_bar.mpr rfl⟩

end New18.Room.Flow42
#print axioms New18.Room.Flow42.middle_actual
#print axioms New18.Room.Flow42.every_top
#print axioms New18.Room.Flow42.middle_obstruction
#print axioms New18.Room.Flow42.single_middle
#print axioms New18.Room.Flow42.inevitable_tilt
