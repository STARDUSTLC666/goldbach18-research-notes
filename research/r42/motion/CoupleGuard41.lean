import CoupleSolid41
import GuardTurn
import Checkpoint
/-! No intervening standard pair inside one actual rotor transition.
Use only raw guarded paths and the masked scan traces. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace New18.Room.Flow41
open Control Rotor34 Guard
variable {p q n : ℕ}

lemma scanned (l r : Tape) (h : 2≤n) :
    ∃ t k, 0<t ∧ k+Contact36.cut n=n+1 ∧
      At (entry l r n) (finish l r k (Contact36.cut n)) t := by
  obtain ⟨t,k,u,f,b,⟨m,y,v,e,x⟩,_⟩ := Contact36.block_count l r h
  refine ⟨t,k,u,f,b.reach,?_⟩
  intro i a z
  obtain ⟨_,d⟩ := x.erase (by rw [e];decide)
  rw [show i=1+(i-1) by omega,run_add]
  exact Or.inl (d _ (by omega))

lemma open_scan (l r : Tape) (h : 2≤n) (g : Free n) :
    ∃ t, 0<t ∧ At (entry l r n) (finish l r (n+1) 0) t := by
  obtain ⟨t,k,u,f,a⟩ := scanned l r h
  rw [show Contact36.cut n=0 from g] at f a
  rw [show k=n+1 by omega] at a
  exact ⟨_,u,a⟩

lemma shut_scan (l r : Tape) (h : 2≤n) (g : ¬Free n) :
    ∃ t k b, 0<t ∧ k+b=n ∧ At (entry l r n) (finish l r k (b+1)) t := by
  obtain ⟨t,k,u,f,a⟩ := scanned l r h
  have w : ∃ b, Contact36.cut n=b+1 := ⟨_,(Nat.sub_add_cancel (Nat.pos_of_ne_zero g)).symm⟩
  obtain ⟨b,e⟩ := w
  rw [e] at f a
  exact ⟨_,_,_,u,by omega,a⟩

def next (p q : ℕ) : ℕ×ℕ :=
  if Flow40.tests p q then (p+q,2) else (p-1,q+1)

theorem next_pair (a : 2≤p) (b : 2≤q) :
    ∃ t, 0<t ∧ At (pair p q) (pair (next p q).1 (next p q).2) t := by
  rw [←at_pair]
  by_cases h : Free p
  · obtain ⟨i,u,x⟩ := open_scan [false] (rtape q) a h
    have w := Guard.join x (Guard.second p q) (Or.inl (by intro y;cases y))
    by_cases f : Free q
    · obtain ⟨j,_,y⟩ := open_scan (ltape p) (z 2) b f
      rw [next,ite_eq_left (show Flow40.tests p q from ⟨h,f⟩)]
      exact ⟨_,Nat.add_pos_left (by omega : 0< i+1) _,
        Guard.join w (Guard.join y (Guard.up b) (Or.inl (by intro e;cases e))) (second_away _ _)⟩
    obtain ⟨j,k,r,_,e,y⟩ := shut_scan (ltape p) (z 2) b f
    have d := Guard.rewind_right p k r
    rw [e] at d
    rw [next,ite_eq_right (show ¬Flow40.tests p q from fun v => f v.2)]
    exact ⟨_,Nat.add_pos_left (by omega : 0< i+1) _,
      Guard.join w (Guard.join y
        (Guard.join d (Guard.down a) (Or.inl (by intro v;cases v)))
        (Or.inl (by intro v;cases v))) (second_away _ _)⟩
  obtain ⟨i,k,r,u,e,x⟩ := shut_scan [false] (rtape q) a h
  have d := Guard.rewind [false] (rtape q) k r
  rw [e] at d
  rw [next,ite_eq_right (show ¬Flow40.tests p q from fun v => h v.1)]
  exact ⟨_,Nat.add_pos_left u _,
    Guard.join x (Guard.join d (Guard.down a) (Or.inl (by intro v;cases v)))
      (Or.inl (by intro v;cases v))⟩

end New18.Room.Flow41
#print axioms New18.Room.Flow41.scanned
#print axioms New18.Room.Flow41.next_pair
