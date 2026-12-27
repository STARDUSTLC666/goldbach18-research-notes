import TimeNoO
import TimeTotal
import AllCycles
/-! A universal polynomial deadline for a physical interval. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace New18.Room.Time32
open Motion NoPort Orbit31
variable {x : FullConf} {c : Conf} {a : ℤ} {t u n m : ℕ}

def block (m : ℕ) := 7*m+limitM m+m+1
def deadline (m : ℕ) := ((m+2)^4+2)*block m

theorem needs_visit (w : Windowed x n m c)
    (safe : ∀ i ≤ n, a ≤ drift x i ∧ drift x i < a+(m:ℤ))
    (free : ∀ i ≤ n, ¬swings (run fullStep x i)) (b : t+block m ≤ n) :
    ∃ j, t≤j ∧ j<t+block m ∧ (run step c j).s=.O := by
  by_contra! no
  let u := t+7*m+limitM m+m
  have eq : t+block m=u+1 := by unfold u block;omega
  have g : Gap x c u m t a := by
    have l : u≤n := by omega
    refine ⟨⟨w.canonical,fun j h => w.width j (h.trans l),fun j h => w.state j (h.trans l),
      fun j h => w.head j (h.trans l)⟩,fun i h => safe i (h.trans l),
      fun i h => free i (h.trans l),?_⟩
    intro j h h'
    exact no j h (by omega)
  have k (s : State) : level s ≤ 6 := by cases s <;> decide +kernel
  exact (lt_irrefl u) (g.short le_rfl (k _))

lemma count_le (c : Conf) (b : t≤u) : count c t ≤ count c u := by
  induction u with
  | zero => rw [show t=0 by omega]
  | succ u ih =>
    rcases b.lt_or_eq with h|e
    · exact (ih (by omega)).trans (by rw [count];omega)
    rw [e]

theorem visits_need (w : Windowed x n m c)
    (safe : ∀ i ≤ n, a ≤ drift x i ∧ drift x i < a+(m:ℤ))
    (free : ∀ i ≤ n, ¬swings (run fullStep x i)) (b : t*block m ≤ n) :
    t ≤ count c (t*block m) := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [Nat.add_mul,one_mul] at b ⊢
    obtain ⟨j,l,v,f⟩ := needs_visit w safe free b
    have d := (ih (by omega)).trans (count_le c l)
    apply le_trans _ (count_le c (show j+1≤t*block m+block m by omega))
    rw [count,ite_eq_left f]
    omega

theorem forced (x : FullConf) (m : ℕ) (a : ℤ)
    (safe : ∀ i ≤ deadline m, a ≤ drift x i ∧ drift x i < a+(m:ℤ)) :
    ∃ i ≤ deadline m, swings (run fullStep x i) := by
  by_contra! no
  obtain ⟨c,w⟩ := clip_prefix x _ m a safe
  have l := visits_need w safe no (t:=(m+2)^4+2) le_rfl
  have b := (l.trans (count_le c (Nat.le_succ _))).trans
    (count_bound c (deadline m) m w.width w.canonical)
  omega

theorem local_by_deadline (x : FullConf) (m : ℕ) (a : ℤ)
    (safe : ∀ i ≤ deadline m, a ≤ drift x i ∧ drift x i < a+(m:ℤ)) :
    localPair (run fullStep x (deadline m)) := by
  obtain ⟨i,hi,f⟩ := forced x m a safe
  have g := propagate f (deadline m-i)
  rw [← run_add,Nat.add_sub_of_le hi] at g
  exact (local_iff _).mp ((locked_iff _).mpr g)

theorem deadline_eq (m : ℕ) :
    deadline m = ((m+2)^4+2)*((m+2)^2*(2*m+7)+9*m+1) := by
  unfold deadline block limitM work
  ring

end New18.Room.Time32
#print axioms New18.Room.Time32.needs_visit
#print axioms New18.Room.Time32.visits_need
#print axioms New18.Room.Time32.forced
#print axioms New18.Room.Time32.local_by_deadline
#print axioms New18.Room.Time32.deadline_eq
