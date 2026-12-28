import FlowPressure56
import Window48
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow56
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55
open Finset
variable {i j k t u a b n m r s p q L x : ℕ}

variable {y M w v : ℕ}

/-- Beyond a fivefold change of scale a completed scan stands between
the ranges of columns. This allows separation through the full fork,
even if distinct columns within one panel can share a suffix. -/
lemma between (a : 2^23≤x) (u : i<2*x) (d : 5*x≤j) : 2*i+2<tip j := by
  have t := Flow48.pool_count (x:=4*x) (by omega)
  have e : 0 < (Flow48.pool (4*x)).card := by
    by_contra! z
    rw [show (Flow48.pool (4*x)).card=0 by omega,Nat.mul_zero] at t
    omega
  obtain ⟨q,l⟩ := card_pos.mp e
  obtain ⟨g,h,r⟩ := Flow48.mem_pool.mp l
  exact lt_of_lt_of_le (by omega) ((top j).max _ (by omega) (by omega) g)

theorem reverse (f : Grid x L w i k) (z : Grid y M v j k)
    (a : 2^23≤x) (d : 5*x≤y) (e : 3*y≤k)
    (p : r∈rows x L i) (q : s∈rows y M j) :
    stamp r i r < later s j ∧ stamp s j s < later k j ∧
    stamp k j s < later k i ∧ stamp k i r < later k 1 := by
  have l := f.panel.range _ p
  have u := z.panel.range _ q
  have t := f.panel.place
  have g := z.panel.place
  have c := f.panel.all _ p i le_rfl (by omega)
  have h := z.panel.all _ q j le_rfl (by omega)
  have b := z.prior k (mem_insert_self _ _) j le_rfl (by omega)
  have B := f.prior k (mem_insert_self _ _) i le_rfl (by omega)
  have l1 := f.forks r (mem_insert_of_mem p) k (mem_insert_self _ _) (by omega)
    i le_rfl (by omega)
  have l2 := z.forks s (mem_insert_of_mem q) k (mem_insert_self _ _) (by omega)
    j le_rfl (by omega)
  have tipJ := between a t.2 (show 5*x≤j by omega)
  have tipI := (top i).max 5 (by decide) (by omega) rfl
  refine ⟨?_,l2.disjoint,?_,?_⟩
  · have m := c.endpoints.2.2.trans_le (Flow44.time_le (show r+1≤s by omega))
    have : Flow54.start s≤later s j := by unfold Flow54.start later atRow;omega
    exact m.trans_le this
  · have := l2.rise
    apply lt_trans (show stamp k j s < later k j+length k j by unfold stamp;omega)
    rw [b.extend]
    exact (Decode49.next_start b.at_tip.slot).trans_le (row_earlier (by omega : 2*i+2≤tip j-1))
  have := l1.rise
  apply lt_trans (show stamp k i r < later k i+length k i by unfold stamp;omega)
  rw [B.extend]
  exact (Decode49.next_start B.at_tip.slot).trans_le (row_earlier (by omega : 2*1+2≤tip i-1))

/-- All scales are realized simultaneously in the prefix ending just
before the trigger. The clock lower bound also holds in passing runs. -/
theorem triggered (z : short t) (e : pos t=k) (a : 65536≤x.log2) (d : 3*x≤k) :
    Compressed x (depth x) t ∧
    x ≤ 4*(clear x (depth x) (width x)).card ∧
    (∀ i∈clear x (depth x) (width x), Grid x (depth x) (width x) i k) ∧
    4*Flow54.start (2*x)+3*x^4*depth x≤4*t := by
  have b := Flow54.forced ((short_iff t).mp z) (by decide) e
  obtain ⟨c,p,q,w⟩ := parameters a
  have g := measured c w p q b d
  have h := large_clock a (b.1.mono d)
  have l : Flow54.start (3*x)≤Flow54.start k := Flow44.time_le d
  rw [R56time z e b]
  have y : Flow54.start k≤later k 1 := by unfold Flow54.start later atRow;omega
  exact ⟨⟨_,_,_,_,_,_,g⟩,g.large,fun _ v => grids c w b d v,by omega⟩

end New18.Room.Flow56
#print axioms New18.Room.Flow56.between
#print axioms New18.Room.Flow56.reverse
#print axioms New18.Room.Flow56.triggered
