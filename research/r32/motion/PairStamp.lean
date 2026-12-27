import CheckpointExact
import TickFinal
/-! On a valid layer, the clock reading for any visited pair is the
end-of-layer reading minus the cost of the remaining trials. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace New18.Checkpoint
open Tick
variable {p q t i j k : ℕ}

def rank (p q : ℕ) := (p+q-4)/2
def stamp (p q : ℕ) := schedule (rank p q + 1) - layer p q

lemma index_eq (h : Valid p q) : 2 * rank p q + 4 = p+q := by
  have := h.1
  have := h.2.1
  have := h.2.2.1
  unfold rank
  omega

lemma descent_time (h : Valid p q) (k r : ℕ) (hr : 2≤r) (eq : q=k+r) :
    ∃ u, At (pair (p+k) r) (pair p q) u ∧ u+layer p q=layer (p+k) r := by
  induction k generalizing r with
  | zero =>
    rw [Nat.zero_add] at eq
    rw [eq,Nat.add_zero]
    exact ⟨0,rfl,by omega⟩
  | succ k ih =>
    have hp := h.1
    have no : ¬((p+(k+1)).Prime ∧ r.Prime) := by
      intro ok
      have := h.2.2.2.2 _ _ ok.1 ok.2 (by omega)
      omega
    obtain ⟨u,e,g⟩ := ih (r+1) (by omega) (by omega)
    have hit := turn_time (show 2≤p+(k+1) by omega) hr
    rw [ite_eq_right no,show p+(k+1)-1=p+k by omega] at hit
    have rec_step (a : ℕ) (ha : 2≤a) (f : ¬(a.Prime ∧ r.Prime)) :
        layer a r = turn a r + layer (a-1) (r+1) := by
      obtain ⟨v,rfl⟩ : ∃ v, a=v+2 := ⟨a-2,by omega⟩
      rw [layer,ite_eq_right f,show v+2-1=v+1 by omega]
    refine ⟨_,join hit e,?_⟩
    rw [rec_step _ (by omega) no,show p+(k+1)-1=p+k by omega,Nat.add_assoc,g]

theorem on_time (h : Valid p q) :
    run fullStep fullBlank (stamp p q) = fullPair p q ∧
    stamp p q + layer p q = schedule (rank p q + 1) := by
  have e := index_eq h
  have r := h.2.1
  have prev : Prior (rank p q) := fun n a => h.2.2.2.1 n (by omega)
  have a := arrive prev
  obtain ⟨u,b,c⟩ := descent_time h (q-2) 2 (by decide) (by omega)
  rw [show p+(q-2)=2*rank p q+2 by omega] at b c
  have v : schedule (rank p q+1) = schedule (rank p q)+u+layer p q := by
    rw [schedule,width,←c,Nat.add_assoc]
  have z : stamp p q = schedule (rank p q)+u := by rw [stamp,v,Nat.add_sub_cancel]
  rw [z,full_pair_iff]
  exact ⟨join a b,v.symm⟩

theorem unique_time (a : run fullStep fullBlank i = fullPair p q)
    (b : run fullStep fullBlank j = fullPair p q) : i=j := by
  rw [full_pair_iff] at a b
  rcases lt_trichotomy i j with l|e|l
  · exact False.elim (safe_before_O ordinary_checked l (t:=i) le_rfl (by rw [a];rfl) (a.trans b.symm))
  · exact e
  exact False.elim (safe_before_O ordinary_checked l (t:=j) le_rfl (by rw [b];rfl) (b.trans a.symm))

theorem visit_iff (t p q : ℕ) :
    run fullStep fullBlank t = fullPair p q ↔ Valid p q ∧ t = stamp p q := by
  constructor
  · intro a
    have h := (exact_pair p q).mp ⟨t,a⟩
    exact ⟨h,unique_time a (on_time h).1⟩
  rintro ⟨h,rfl⟩
  exact (on_time h).1

theorem end_advance (k : ℕ) :
    (2*k+4)^5 + 4*(2*(k+1)+4)^4 < (2*(k+1)+4)^5 := by
  linarith only [Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3),Nat.zero_le (k^4)]

theorem sharp_deadline (k : ℕ) : schedule (k+1) < (2*k+4)^5 := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [schedule]
    exact (Nat.add_le_add ih.le (width_le (k+1))).trans_lt (end_advance k)

theorem stamp_lt (h : Valid p q) : stamp p q < (p+q)^5 := by
  have a := sharp_deadline (rank p q)
  rw [index_eq h] at a
  exact (Nat.sub_le _ _).trans_lt a

theorem visit_lt (x : run fullStep fullBlank t = fullPair p q) : t < (p+q)^5 := by
  obtain ⟨h,rfl⟩ := (visit_iff t p q).mp x
  exact stamp_lt h

theorem bounded (p q : ℕ) :
    (∃ t, run fullStep fullBlank t = fullPair p q) ↔
      ∃ t < (p+q)^5, run fullStep fullBlank t = fullPair p q :=
  ⟨fun ⟨t,e⟩ => ⟨t,visit_lt e,e⟩,fun ⟨t,_,e⟩ => ⟨t,e⟩⟩

end New18.Checkpoint
#print axioms New18.Checkpoint.on_time
#print axioms New18.Checkpoint.unique_time
#print axioms New18.Checkpoint.visit_iff
#print axioms New18.Checkpoint.sharp_deadline
#print axioms New18.Checkpoint.visit_lt
#print axioms New18.Checkpoint.bounded
