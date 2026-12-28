import FlowLadder56
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow56
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55
open Finset
variable {i j k t u a b n m r s p q L x : ℕ}

/-- Exact prefix comparison between any two real rows sharing column i. -/
structure Fork (i r s : ℕ) : Prop where
  long : 4*(i+1)^3 < 3*length r i
  rise : length s i=length r i+2*(s-r)
  disjoint : later r i+length r i<later s i
  same : ∀ t<length r i, visit (later r i+t)=visit (later s i+t) ∧
    Motion.code (run fullStep fullBlank (later r i+t))=Motion.code (run fullStep fullBlank (later s i+t))
  frames : ∀ t≤length r i, Aligned fullBlank (later r i) (later s i) (Flow54.offset s r) t
  old : visit (later r i+length r i)=(.F,false)
  new : visit (later s i+length r i)=(.F,true)
  left : pos (later r i+length r i)=rim r
  right : pos (later s i+length r i)=s+2*r+7
  diff : ∀ t≤length r i, ∀ z, Flow41.square (later r i+t) z ≠
    Flow41.square (later s i+t) (z+Flow54.offset s r) ↔ extra s r z

lemma Cell.mask (v : Cell r i) (w : Cell s i) (b : r<s) (z : ℤ) :
    ¬agree fullBlank (later r i) (later s i) (Flow54.offset s r) z ↔ extra s r z := by
  change Flow41.square (later r i) z ≠ Flow41.square (later s i) (z+Flow54.offset s r) ↔ _
  rw [v.real.pair_tape,w.real.pair_tape]
  have := v.low
  simp only [fullPair,ne_eq,decide_eq_decide]
  unfold Flow54.tail extra rim Flow54.offset
  omega

theorem compare_rows (v : Cell r i) (w : Cell s i) (b : r<s) : Fork i r s := by
  have a := v.low
  have g : Good (i+1) := w.prior.mono (by omega)
  have e (t : ℕ) (u : t<length r i) : agree fullBlank (later r i) (later s i)
      (Flow54.offset s r) (drift fullBlank (later r i+t)) := by
    rw [Mark33.blank_drift]
    exact of_not_not fun x => (v.first g u).not_ge ((v.mask w b _).mp x).1
  have j (t : ℕ) (h : t≤length r i) :
      Aligned fullBlank (later r i) (later s i) (Flow54.offset s r) t := by
    apply align
    · rw [v.real.full,w.real.full];rfl
    · rw [w.real.place,v.real.place];unfold Flow54.offset;omega
    exact fun t ht => e _ (by omega)
  obtain ⟨o,l,d⟩ := v.endpoints
  have y := j _ le_rfl
  refine ⟨?_,?_,?_,fun t h => ⟨Prod.ext (j t h.le).state ((j t h.le).symbol.mpr (e t h)),
    (j t h.le).action_eq (e t h)⟩,j,o,?_,l,?_,?_⟩
  · have := (diagonal_first g v.positive).2.2
    unfold length;omega
  · unfold length;omega
  · have := Flow44.time_le (show r+1≤s from b)
    unfold Flow54.start at d
    unfold later atRow at *
    omega
  · have z : visit (later r i+length r i) ≠ visit (later s i+length r i) := by
      intro f
      have u := y.symbol.mp (congrArg Prod.snd f)
      rw [Mark33.blank_drift,l] at u
      exact (v.mask w b _).mpr ⟨le_rfl,by unfold Flow54.offset;omega⟩ u
    have h : (visit (later r i+length r i)).1=(visit (later s i+length r i)).1 := y.state
    rw [o] at z h
    generalize visit (later s i+length r i)=p at z h ⊢
    obtain ⟨u,c⟩ := p
    change State.F=u at h
    subst u
    cases c <;> first | rfl | contradiction
  · rw [← Mark33.blank_drift,y.head,Mark33.blank_drift,l]
    unfold Flow54.offset rim
    omega
  exact fun t u z => (not_congr ((j t u).tape z)).trans (v.mask w b z)

/-- An intermediate branch indicator can be sampled on *any* later row
of the column. Same row difference gives exactly twice the waiting time. -/
theorem three (v : Cell r i) (w : Cell s i) (z : Cell k i) (b : r<s) (c : s<k) :
    Fork i r s ∧ Fork i s k ∧ Fork i r k ∧
    visit (later k i+length r i+2*(s-r))=(.F,true) ∧
    pos (later k i+length r i+2*(s-r))=k+2*s+7 := by
  have e := compare_rows v w b
  have f := compare_rows w z c
  rw [Nat.add_assoc,←e.rise]
  exact ⟨e,f,compare_rows v z (by omega),f.new,f.right⟩

end New18.Room.Flow56
#print axioms New18.Room.Flow56.Cell.mask
#print axioms New18.Room.Flow56.compare_rows
#print axioms New18.Room.Flow56.three
