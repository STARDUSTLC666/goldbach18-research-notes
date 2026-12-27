import TimeClip
import ReturnRank
/-! A monotone sweep cannot fit m transitions in m adjacent cells.
The terminal read needed to recognize F0 is preserved by clipping. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace New18.Room.Time32
open Motion

theorem changes {x : FullConf} {c : Conf} {n m t : ℕ} {a : ℤ}
    (w : Windowed x n m c) (safe : ∀ i ≤ n, a ≤ drift x i ∧ drift x i < a+(m:ℤ))
    (bt : t+m≤n) (d : Bool) : ∃ i<m, goDir (run step c (t+i)) ≠ d := by
  by_contra! no
  have disp (i : ℕ) (u : i≤m) :
      drift x (t+i) = drift x t+(i:ℤ)*(if d then 1 else -1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e := no i (by omega)
      rw [w.dir _ (by omega)] at e
      rw [←Nat.add_assoc,drift,ih (by omega),delta,e,Nat.cast_succ,add_mul,one_mul,add_assoc]
  have lo := safe t (by omega)
  have hi := safe (t+m) bt
  rw [disp _ le_rfl] at hi
  cases d <;> simp at hi <;> omega

theorem hit_window {x : FullConf} {c : Conf} {n m t : ℕ}
    (w : Windowed x n m c) (bt : t+1≤n) (s : (run step c t).s=.F)
    (b : (run step c t).h=false) (v : (run step c (t+1)).h=true) :
    swings (run fullStep x t) := by
  rw [←hit_iff]
  have z : fullStep (run fullStep x t)=run fullStep x (t+1) := rfl
  rw [z,←w.state _ (by omega),←w.head _ (by omega),←w.head _ bt,s,b,v]
  rfl

end New18.Room.Time32
#print axioms New18.Room.Time32.changes
#print axioms New18.Room.Time32.hit_window
