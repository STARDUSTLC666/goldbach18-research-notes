import PacketFrames
/-! A finite-prefix transfer lemma for any two-symbol machine.
On inputs equal to the left, only the first t cells to the right are needed to decide whether a run
of duration t has halted. Agreement on extra cells recovers the output. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Packet

section Locality
variable {d : ℕ} (m : Machine d) {x y z : Config d} {t a : ℕ}

def Near (x y : Config d) (a : ℕ) :=
  x.1=y.1 ∧ ∀ i : ℤ, i<(a:ℤ) → x.2 i=y.2 i

theorem oneMore (h : Near x y (a+1)) (f : step m x=some z) :
    ∃ v, step m y=some v ∧ Near z v a := by
  obtain ⟨⟨ink,dir,s⟩,test,rfl⟩ := Option.map_eq_some_iff.mp f
  have same := h.2 0 (by omega)
  rw [h.1,same] at test
  unfold step
  simp only [test,Option.map_some]
  refine ⟨_,rfl,rfl,?_⟩
  intro i hi
  cases dir
  · change (if i+(-1)=0 then ink else x.2 (i+(-1)))=
      (if i+(-1)=0 then ink else y.2 (i+(-1)))
    rw [h.2 _ (by omega)]
  change (if i+1=0 then ink else x.2 (i+1))=
    (if i+1=0 then ink else y.2 (i+1))
  rw [h.2 _ (by omega)]

theorem forward (h : Near x y (a+t)) (f : run m x t=some z) :
    ∃ v, run m y t=some v ∧ Near z v a := by
  induction t generalizing a z with
  | zero =>
    change some x=some z at f
    cases f
    exact ⟨y,rfl,h⟩
  | succ t ih =>
    change (run m x t).bind (step m)=some z at f
    change ∃ v, (run m y t).bind (step m)=some v ∧ Near z v a
    cases e : run m x t with
    | none => rw [e] at f;contradiction
    | some b =>
      rw [e,Option.bind_some] at f
      rw [show a+(t+1)=a+1+t by omega] at h
      obtain ⟨v,g,near⟩ := ih h e
      rw [g,Option.bind_some]
      exact oneMore m near f

theorem agreesUntil (h : Near x y t) :
    run m x t=none ↔ run m y t=none := by
  constructor
  · intro dead
    cases e : run m y t with
    | none => rfl
    | some z =>
      have f : Near y x (0+t) := by
        rw [Nat.zero_add]
        exact ⟨h.1.symm,fun _ hi => (h.2 _ hi).symm⟩
      obtain ⟨v,g,_⟩ := forward m f e
      rw [g] at dead
      contradiction
  intro dead
  cases e : run m x t with
  | none => rfl
  | some z =>
    obtain ⟨v,g,_⟩ := forward m (a:=0) (by rw [Nat.zero_add];exact h) e
    rw [g] at dead
    contradiction

end Locality

variable {k t a : ℕ}

theorem finiteAgreement (k t : ℕ) (h : t≤base k) :
    Near sparse (input (batches k)) t :=
  ⟨rfl,fun i hi => agree k i (by omega)⟩

theorem transfer (h : t≤base k) :
    run table sparse t=none ↔ run table (input (batches k)) t=none :=
  agreesUntil _ (finiteAgreement k t h)

theorem batchCriterion (k : ℕ) :
    (∃ t, run table (input (batches k)) t=none) ↔ ∃ j<k, ¬Has (target j) := by
  rw [finiteQueue (blockValid k)]
  constructor
  · rintro ⟨n,h,b⟩
    obtain ⟨j,lt,rfl⟩ := (blockMember k n).mp h
    exact ⟨j,lt,b⟩
  rintro ⟨j,lt,b⟩
  exact ⟨target j,(blockMember _ _).mpr ⟨j,lt,rfl⟩,b⟩

end TM17.Packet
#print axioms TM17.Packet.forward
#print axioms TM17.Packet.transfer
#print axioms TM17.Packet.batchCriterion

