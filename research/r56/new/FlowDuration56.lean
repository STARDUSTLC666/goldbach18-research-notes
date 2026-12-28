import FlowRows56
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow56
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55
open Finset
variable {i j k t u a b n m r s p q L x : ℕ}

lemma baseline (l : x≤r) : x^3<drag r := by
  have y := Flow54.size r
  have := Nat.pow_le_pow_left (show x≤r+1 by omega) 3
  omega

theorem duration (p : 0<x) (h : x≤ i) (v : i≤r) :
    Flow54.start r+(r-i)*x^3≤later r i := by
  induction v using Nat.decreasingInduction with
  | self => simp [Flow54.start,later,atRow]
  | of_succ i u ih =>
    have y := ih (by omega)
    have a := ordered (show 0 < i by omega) (show i< i+1 by omega) u
    have t := baseline (show x≤ i+1 by omega)
    rw [show r-i=r-(i+1)+1 by omega,add_mul,one_mul]
    omega

def wait (r : ℕ) := Flow54.start (r+1)-Flow54.start r

lemma tally (a : i≤j) :
    Flow54.start i + (∑ r∈Ico i j,wait r) = Flow54.start j := by
  induction j,a using Nat.le_induction with
  | base => simp
  | succ j u ih =>
    have e : Ico i (j+1)=insert j (Ico i j) := by
      ext t
      simp only [mem_insert,mem_Ico]
      omega
    have z : Flow54.start j ≤ Flow54.start (j+1) := Flow44.time_le (by omega)
    rw [e,sum_insert (by simp),add_comm (wait j),←Nat.add_assoc,ih,wait]
    omega

theorem payment (c : Scale x L m n) (g : Good (3*x)) :
    4*Flow54.start (2*x) + 3*x^4*L ≤ 4*Flow54.start (3*x) := by
  have y := c.alive
  have z := c.space
  let B := Ico (2*x) (3*x) \ thin x L
  have big : 3*x≤4*B.card := by
    have v : Ico (2*x) (3*x) ⊆ B ∪ thin x L := by
      intro s h
      by_cases w : s∈thin x L
      · exact mem_union_right _ w
      exact mem_union_left _ (mem_sdiff.mpr ⟨h,w⟩)
    have d := (card_le_card v).trans (card_union_le _ _)
    rw [Nat.card_Ico] at d
    have := rare c
    omega
  have low (r : ℕ) (u : r∈B) : L*x^3 ≤ wait r := by
    obtain ⟨e,f⟩ := mem_sdiff.mp u
    obtain ⟨l,b⟩ := mem_Ico.mp e
    have v := deep b (g.mono b) f (r-L) (by omega) (by omega) (by omega)
    have d := duration (show 0<x by omega) (show x≤r-L by omega) (show r-L≤r by omega)
    rw [show r-(r-L)=L by omega] at d
    have := v.stops
    unfold wait
    omega
  have w := (sum_le_sum low).trans (sum_le_sum_of_subset
    (show B⊆Ico (2*x) (3*x) from sdiff_subset))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at w
  have e := tally (show 2*x ≤ 3*x by omega)
  nlinarith only [w,e,Nat.mul_le_mul_right (L*x^3) big]

end New18.Room.Flow56
#print axioms New18.Room.Flow56.baseline
#print axioms New18.Room.Flow56.duration
#print axioms New18.Room.Flow56.tally
#print axioms New18.Room.Flow56.payment
