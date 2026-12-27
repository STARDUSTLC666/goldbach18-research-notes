import TimeRise
import TimeCount
import TimeClip
/-! A fourth-degree upper bound on the actual number of O visits
in any finite prefix confined to a fixed physical interval. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace New18.Room.Time32

theorem count_bound (x : Conf) (n m : ℕ)
    (h : ∀ i ≤ n, (run step x i).l.length+(run step x i).r.length+1 ≤ m)
    (can : Canonical x) : count x (n+1) ≤ (m+2)^4+1 := by
  apply count_ranked x n _ (score m)
  · exact fun i u => Wide.lt (h i u)
  intro i j u lt b a e gap
  exact (successive can u lt a e gap).lt (h i (by omega))

def visits (x : FullConf) : ℕ → ℕ
  | 0 => 0
  | t+1 => visits x t + if (run fullStep x t).1=.O then 1 else 0

lemma Windowed.visits_eq {x : FullConf} {n m : ℕ} {c : Conf}
    (w : Windowed x n m c) (k : ℕ) (u : k≤n+1) : visits x k = count c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [visits,count,ih (by omega),w.state k (by omega)]

theorem visits_bound (x : FullConf) (n m : ℕ) (a : ℤ)
    (safe : ∀ i ≤ n, a ≤ drift x i ∧ drift x i < a+(m:ℤ)) :
    visits x (n+1) ≤ (m+2)^4+1 := by
  obtain ⟨c,w⟩ := clip_prefix x n m a safe
  rw [w.visits_eq (n+1) le_rfl]
  exact count_bound c n m w.width w.canonical

end New18.Room.Time32
#print axioms New18.Room.Time32.count_bound
#print axioms New18.Room.Time32.visits_bound
