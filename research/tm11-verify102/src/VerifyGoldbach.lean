import VerifyUnique
/-! Two kinds of certificates. A single pair or an infinite stream of
pairs can be checked. The shape of the proposed sums is an external
condition. Nothing in this machine generates or checks those sums. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Verify
variable {f : ℕ → ℕ} {k n p q t : ℕ}

def Has (n : ℕ) := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n
def Strong := ∀ n : ℕ, 4≤n → Even n → Has n
def Bad (n : ℕ) := 4≤n ∧ Even n ∧ ∀ p q : ℕ, p.Prime → q.Prime → p+q≠n
def target (k : ℕ) := 4+2*k
def Admissible (f : ℕ → ℕ) :=
  Legal f ∧ ∀ i, f (2*i)+f (2*i+1)=target i

theorem lower (i : ℕ) : 4≤target i := by unfold target;omega

theorem isBad (h : ¬Has (target k)) : Bad (target k) :=
  ⟨lower _,⟨k+2,by unfold target;omega⟩,fun p q hp hq e => h ⟨p,q,hp,hq,e⟩⟩

theorem enumerate (h : 4≤n) (e : Even n) : ∃ i, target i=n := by
  obtain ⟨j,eq⟩ := e
  exact ⟨j-2,by unfold target;omega⟩

theorem checkedPair (vp : 2≤p) (vq : 2≤q) :
    (∃ t, run table (input [p,q]) t=none) ↔ ¬(p.Prime ∧ q.Prime) := by
  have v : valid [p,q] := by
    intro i hi
    simp at hi
    rcases hi with rfl|rfl <;> assumption
  rw [finiteQueue v]
  constructor
  · rintro ⟨i,m,b⟩ ⟨a,c⟩
    simp at m
    rcases m with rfl|rfl <;> contradiction
  intro b
  by_cases h : p.Prime
  · exact ⟨q,by simp,fun g => b ⟨h,g⟩⟩
  exact ⟨p,by simp,h⟩

theorem noPair (n : ℕ) :
    ¬Has n ↔ ∀ p : ℕ, 2≤p → p+2≤n → ∃ t, run table (input [p,n-p]) t=none := by
  constructor
  · intro b p lo hi
    apply (checkedPair lo (by omega : 2≤n-p)).mpr
    exact fun h => b ⟨p,n-p,h.1,h.2,by omega⟩
  rintro b ⟨p,q,hp,hq,rfl⟩
  have h := b p hp.two_le (Nat.add_le_add_left hq.two_le _)
  rw [Nat.add_sub_cancel_left] at h
  exact (checkedPair hp.two_le hq.two_le).mp h ⟨hp,hq⟩

theorem width (v : Admissible f) (k : ℕ) : base f (2*k)=k*k+7*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,baseStep,baseStep,ih]
    have c := v.2 k
    unfold target at c
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega

theorem twoMarks (v : Admissible f) (k : ℕ) :
    (feed (batches f (2*k)) []).length=k*k+7*k ∧
    (feed (batches f (2*k)) []).count true=2*k := by
  rw [size,width v,countBatches]
  exact ⟨rfl,rfl⟩

theorem certificate (v : Admissible f) (h : ¬Stops f) : Strong := by
  have a := (allPrime v.1).mp h
  intro n lo e
  obtain ⟨i,rfl⟩ := enumerate lo e
  exact ⟨_,_,a (2*i),a (2*i+1),v.2 _⟩

/-- Counterexamples enforce failure on every admissible tape at or before
the second check of the counterexample row. Earlier bad guesses are allowed. -/
theorem counterForces (v : Admissible f) (b : Bad (target k)) :
    ∃ t, t≤clock f (2*k+2) ∧ run table (stream f) t=none := by
  have one : ¬((f (2*k)).Prime ∧ (f (2*k+1)).Prime) :=
    fun h => b.2.2 _ _ h.1 h.2 (v.2 k)
  have fail : ∃ i, ¬(f i).Prime := by
    by_cases h : (f (2*k)).Prime
    · exact ⟨_,fun g => one ⟨h,g⟩⟩
    exact ⟨_,h⟩
  obtain ⟨j,h⟩ := firstOf fail
  have lt : j<2*k+2 := by
    by_contra! big
    exact one ⟨h.1 _ (by omega),h.1 _ (by omega)⟩
  have now := (outputAt (v.1 j) h).2.2.2.2.2
  have next (k : ℕ) : clock f (k+1)=clock f k+cost (f k)+1 := by
    have app (xs : List ℕ) : ticks (xs++[f k])=ticks xs+cost (f k)+1 := by
      induction xs with
      | nil => simp [ticks]
      | cons x xs ih => rw [List.cons_append,ticks,ticks,ih];omega
    unfold clock
    rw [batches,app]
  have mono : Monotone (clock f) := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | step _ ih => rw [next];omega
  have bound := mono (show j+1≤2*k+2 by omega)
  rw [next] at bound
  exact ⟨_,bound,(now _).mpr (by unfold elapsed;omega)⟩

end TM17.Verify
#print axioms TM17.Verify.noPair
#print axioms TM17.Verify.twoMarks
#print axioms TM17.Verify.certificate
#print axioms TM17.Verify.counterForces
