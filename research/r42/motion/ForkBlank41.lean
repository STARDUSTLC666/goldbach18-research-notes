import ForkWord41
import ForkOrigin41
/-! A purely local observation on the blank trajectory, with a unique
start time and length. A start fixes both the lock delay and its site. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace New18.Room.Fork41
open Head Rotor34 Orbit31
variable {x : FullConf} {k m n t u i j : ℕ}

private lemma beyond (k j : ℕ) (r : Tape) :
    (readout (startD k r)).2 (-((k+3+j:ℕ):ℤ)-1) = halfRead tailBits j := by
  change cell (startD k r) (-((k+3+j:ℕ):ℤ)-1) = _
  rw [cell_left]
  simp only [startD,halfRead,w]
  rw [List.getElem?_append_right (by simp),List.length_replicate,Nat.add_sub_cancel_left]

theorem word_start (k : ℕ) (r : Tape) : Word (readout (startD k r)) (k+4) := by
  refine ⟨rfl,?_,?_⟩
  · intro i ip il
    change cell (startD k r) ((i:ℤ)-((k+4:ℕ):ℤ))=true
    by_cases a : i=k+4
    · rw [a,sub_self];rfl
    rw [show (i:ℤ)-((k+4:ℕ):ℤ)= -((k+3-i:ℕ):ℤ)-1 by omega,cell_left]
    simp only [startD,halfRead,w]
    rw [List.getElem?_append_left (by simp;omega),List.getElem?_replicate,
      ite_eq_left (by omega)]
    rfl
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · change (readout (startD k r)).2 ((0:ℤ)-((k+4:ℕ):ℤ)) = false
    rw [show (0:ℤ)-((k+4:ℕ):ℤ) = -((k+3+0:ℕ):ℤ)-1 by omega,beyond];rfl
  · change (readout (startD k r)).2 ((-1:ℤ)-((k+4:ℕ):ℤ)) = true
    rw [show (-1:ℤ)-((k+4:ℕ):ℤ) = -((k+3+1:ℕ):ℤ)-1 by omega,beyond];rfl
  · change (readout (startD k r)).2 ((-2:ℤ)-((k+4:ℕ):ℤ)) = true
    rw [show (-2:ℤ)-((k+4:ℕ):ℤ) = -((k+3+2:ℕ):ℤ)-1 by omega,beyond];rfl
  · change (readout (startD k r)).2 ((-3:ℤ)-((k+4:ℕ):ℤ)) = true
    rw [show (-3:ℤ)-((k+4:ℕ):ℤ) = -((k+3+3:ℕ):ℤ)-1 by omega,beyond];rfl
  · change (readout (startD k r)).2 ((-4:ℤ)-((k+4:ℕ):ℤ)) = false
    rw [show (-4:ℤ)-((k+4:ℕ):ℤ) = -((k+3+4:ℕ):ℤ)-1 by omega,beyond];rfl
  · change (readout (startD k r)).2 ((-5:ℤ)-((k+4:ℕ):ℤ)) = false
    rw [show (-5:ℤ)-((k+4:ℕ):ℤ) = -((k+3+5:ℕ):ℤ)-1 by omega,beyond];rfl

/-- Local trigger at time t, observed with no information about global stage or head position. -/
def Hit (x : FullConf) (t n : ℕ) := 0<n ∧ Word (run fullStep x t) n

theorem Hit.lock (h : Hit x t n) :
    firstLocked x (t+n+20) ∧ drift x (t+n+20)=drift x t - n - 2 := by
  obtain ⟨r,w⟩ := word_go h.2 h.1
  have e := word_entry h.2 h.1
  rw [←run_add,←Nat.add_assoc] at e
  refine ⟨(first_iff_portal x (t+n+19)).mpr e.portal,?_⟩
  rw [drift_join,drift_join,run_add,r,(corner_end h.2.2.2).2,west_move w]
  omega

theorem lock_unique (h : firstLocked x i) (g : firstLocked x j) : i=j := by
  rcases lt_trichotomy i j with l|l|l
  · exact (g.2 _ l h.1).elim
  · exact l
  exact (h.2 _ l g.1).elim

private theorem ordered (h : Hit x t n) (g : Hit x u m) : t≤u := by
  have b := lock_unique h.lock.1 g.lock.1
  by_contra! bad
  have p := h.1
  have a := at_index g.2 (i:=t-u) (by omega)
  rw [ite_eq_right (by omega : t-u≠0),←run_add,show u+(t-u)=t by omega] at a
  have e : (run fullStep x t).1=.Q := by rw [a];rfl
  have c := h.2.1
  rw [e] at c
  contradiction

/-- Even on an arbitrary two-sided tape there is at most one such segment. -/
theorem unique_hit (h : Hit x t n) (g : Hit x u m) : t=u ∧ n=m := by
  have b := lock_unique h.lock.1 g.lock.1
  have a := ordered h g
  have c := ordered g h
  omega

theorem first_repeats (h : firstLocked fullBlank i) : ¬FullNoRepeat := by
  intro v
  apply v i (i+2) (by omega)
  exact h.1.1.symm

theorem Hit.repeats (h : Hit fullBlank t n) : ¬FullNoRepeat :=
  first_repeats h.lock.1

theorem mandatory (h : ¬FullNoRepeat) :
    ∃ t k : ℕ, 2≤k ∧ pos t=2*(k:ℤ)+7 ∧
      run step blank t=startD k (w (k-1)) ∧ Hit fullBlank t (k+4) := by
  rw [raw_fresh] at h
  obtain ⟨b,hb⟩ := not_forall.mp h
  obtain ⟨k,_,q⟩ := broken_before hb
  obtain ⟨t,a,p⟩ := compulsory q
  have v : 2≤k := by
    have l := broken_pos q
    by_contra! b
    have y : k=1 := by omega
    subst k
    exact q.2 ⟨3,3,by decide,by decide,rfl,by decide,rfl,rfl⟩
  refine ⟨t,k,v,p,a,by omega,?_⟩
  rw [full_run,a]
  exact word_start _ _

theorem detect_iff : ¬FullNoRepeat ↔ ∃ t n, Hit fullBlank t n := by
  constructor
  · intro h
    obtain ⟨t,k,_,_,_,b⟩ := mandatory h
    exact ⟨t,_,b⟩
  rintro ⟨t,n,h⟩
  exact h.repeats

theorem first_iff_hit : firstLocked fullBlank i ↔
    ∃ t n, Hit fullBlank t n ∧ i=t+n+20 := by
  constructor
  · intro h
    have r := first_repeats h
    obtain ⟨t,n,b⟩ := detect_iff.mp r
    exact ⟨t,n,b,lock_unique h b.lock.1⟩
  rintro ⟨t,n,h,rfl⟩
  exact h.lock.1

/-- On the blank trajectory the local trigger forces both unobserved
tails, the head positions, every intermediate D/Q merger and the lock time. -/
theorem reconstruct (h : Hit fullBlank t n) :
    6≤n ∧ pos t=2*(n:ℤ)-1 ∧ run step blank t=startD (n-4) (w (n-5)) ∧
    (∀ j<n, Ambiguous (run fullStep fullBlank (t+j))) ∧
    firstLocked fullBlank (t+n+20) ∧ drift fullBlank (t+n+20)=(n:ℤ)-3 := by
  obtain ⟨u,k,p,s,r,f⟩ := mandatory h.repeats
  obtain ⟨rfl,rfl⟩ := unique_hit f h
  refine ⟨by omega,by omega,?_,?_,f.lock.1,?_⟩
  · rw [Nat.add_sub_cancel,show k+4-5=k-1 by omega];exact r
  · intro j l
    rw [run_add]
    exact mergers f.2 l
  rw [f.lock.2,Mark33.blank_drift,s]
  omega
end New18.Room.Fork41
#print axioms New18.Room.Fork41.unique_hit
#print axioms New18.Room.Fork41.detect_iff
#print axioms New18.Room.Fork41.first_iff_hit
#print axioms New18.Room.Fork41.reconstruct
