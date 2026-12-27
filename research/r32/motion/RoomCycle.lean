import RoomExact
/-! Once a complete orbit closes with zero net displacement inside
a certified interval, its least positive physical period is two. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace New18.Room
open Motion
variable {x : FullConf} {m n p : ℕ} {a : ℤ}

def Closed (x : FullConf) (p : ℕ) := run fullStep x p=x ∧ drift x p=0

lemma drift_join (x : FullConf) (u v : ℕ) :
    drift x (u+v)=drift x u + drift (run fullStep x u) v := by
  induction v with
  | zero => simp [drift]
  | succ v ih =>
    rw [←Nat.add_assoc,drift,ih,run_add,drift,add_assoc]

theorem Closed.repeat_run (h : Closed x p) (j : ℕ) :
    run fullStep x (p*j)=x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ,run_add,ih,h.1]

theorem Closed.repeat_band (h : Closed x p) (v : 0<p)
    (room : ∀ i≤p, a≤drift x i ∧ drift x i<a+m) (i : ℕ) :
    a≤drift x i ∧ drift x i<a+m := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases b : i≤p
    · exact room _ b
    have e : drift x i=drift x (i-p) := by
      conv => lhs;rw [show i=p+(i-p) by omega]
      rw [drift_join,h.2,h.1,zero_add]
    rw [e]
    exact ih _ (by omega)

theorem Exact.locked_cycle (e : Exact m n) (v : 0<p) (h : Closed x p)
    (room : ∀ i≤p, a≤drift x i ∧ drift x i<a+m) : Locked x := by
  have l := e.captured x a (fun i _ => h.repeat_band v room i)
  have a := propagate ((locked_iff _).mp l) (p*n-n)
  have b : n≤p*n := Nat.le_mul_of_pos_left _ v
  rw [←run_add,Nat.add_sub_cancel' b,h.repeat_run] at a
  exact (locked_iff _).mpr a

theorem Locked.periods (h : Locked x) (i : ℕ) : Closed x i ↔ i%2=0 := by
  have c : Closed x 2 := h
  induction i using Nat.twoStepInduction with
  | zero => exact iff_of_true ⟨rfl,rfl⟩ rfl
  | one =>
    apply iff_of_false _ (by decide)
    intro a
    have z := a.2
    change (0:ℤ)+delta x=0 at z
    unfold delta at z
    split at z <;> omega
  | more i ih _ =>
    rw [show i+2=2+i by omega,Closed,run_add,drift_join,c.1,c.2,zero_add,
      Nat.add_comm 2 i,Nat.add_mod_right]
    exact ih

theorem Exact.only_even (e : Exact m n) (v : 0<p) (h : Closed x p)
    (room : ∀ i≤p, a≤drift x i ∧ drift x i<a+m) (i : ℕ) :
    Closed x i ↔ i%2=0 :=
  (e.locked_cycle v h room).periods i

end New18.Room
#print axioms New18.Room.Exact.locked_cycle
#print axioms New18.Room.Exact.only_even
