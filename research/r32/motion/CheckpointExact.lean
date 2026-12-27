import GuardTurn
import Checkpoint
/-! Characterize the actual orbit at every time, including possible
internal returns between the previously verified endpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace New18.Checkpoint
variable {p q : ℕ}

theorem ordinary_first : First := by
  intro p q a b
  obtain ⟨e,h⟩ := Guard.turn_time a b
  refine ⟨Tick.turn p q,Tick.turn_pos p q,e,?_⟩
  intro i l u x y eq
  have m := h i l u
  rw [eq] at m
  rcases m with f|f|f
  · exact f rfl
  · cases f
  exact f rfl

theorem exact_pair (p q : ℕ) :
    (∃ t, run fullStep fullBlank t = fullPair p q) ↔ Valid p q :=
  full_reach_iff ordinary_first p q

theorem crossed (hp : 1≤p) (lt : p<q) :
    (∃ t, run fullStep fullBlank t = fullPair p q) ↔ FirstBad (p+q) := by
  rw [exact_pair]
  refine ⟨fun v => valid_bad v lt.le ?_,valid_of_bad hp (by omega)⟩
  rintro ⟨a,b⟩
  have := v.2.2.2.2 q p b a (by omega)
  omega

theorem midpoint (p : ℕ) (hp : 1≤p) :
    (∃ t, run fullStep fullBlank t = fullPair p (p+2)) ↔ FirstBad (2*p+2) := by
  rw [crossed hp (by omega),show p+(p+2)=2*p+2 by omega]

theorem avoids_midpoint : FullNoRepeat ↔
    ∀ p : ℕ, 1≤p → ∀ t, run fullStep fullBlank t ≠ fullPair p (p+2) := by
  rw [full_equivalence]
  refine ⟨fun gb p hp t h => ?_,fun f => ?_⟩
  · have bad := (midpoint p hp).mp ⟨t,h⟩
    exact bad.2.2.1 (gb _ bad.1 bad.2.1)
  by_contra fail
  obtain ⟨n,h⟩ := exists_first_bad fail
  have e := h.1
  have l := h.2.1
  obtain ⟨p,lo,rfl⟩ : ∃ p, 1≤p ∧ n=2*p+2 := ⟨(n-2)/2,by omega,by omega⟩
  obtain ⟨t,w⟩ := (midpoint p lo).mpr h
  exact f p lo t w

def Both (a b : ℕ) : Prop := ∃ i j : ℕ, i<j ∧
  run fullStep fullBlank i = fullPair (max a b) (min a b) ∧
  run fullStep fullBlank j = fullPair (min a b) (max a b)

theorem ordered (hp : 2≤p) (lt : p<q) : Both p q ↔ FirstBad (p+q) := by
  rw [Both,min_eq_left lt.le,max_eq_right lt.le]
  constructor
  · rintro ⟨_,j,_,_,w⟩
    exact (crossed (by omega) lt).mp ⟨j,w⟩
  intro bad
  have v := valid_of_bad (by omega) (by omega) bad
  have w : Valid q p := valid_of_bad (by omega) hp (by rwa [Nat.add_comm])
  obtain ⟨i,a⟩ := sufficient w
  obtain ⟨j,b⟩ := descent v (q-p) p hp (by omega)
  rw [show p+(q-p)=q by omega] at b
  have g : 0<j := by
    by_contra! e
    rw [show j=0 by omega,run] at b
    have := (injective b).1
    omega
  exact ⟨i,i+j,by omega,(full_pair_iff _ _ _).mpr a,
    (full_pair_iff _ _ _).mpr (by rw [run_add,a,b])⟩

theorem mirrored (hp : 2≤p) (hq : 2≤q) (cp : p.Coprime q) :
    Both p q ↔ FirstBad (p+q) := by
  rcases lt_trichotomy p q with l|e|l
  · exact ordered hp l
  · subst q
    rw [Nat.coprime_self] at cp
    omega
  rw [show Both p q = Both q p by unfold Both;rw [max_comm,min_comm],Nat.add_comm p q]
  exact ordered hq l
end New18.Checkpoint
#print axioms New18.Checkpoint.ordinary_first
#print axioms New18.Checkpoint.exact_pair
#print axioms New18.Checkpoint.crossed
#print axioms New18.Checkpoint.avoids_midpoint
#print axioms New18.Checkpoint.mirrored
