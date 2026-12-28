import FlowCount57
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow57
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55 Flow56 Finset
variable {i j k t u a b n m r s p q L x T : ℕ}


variable {A B : Finset ℕ}

lemma equal_word (h : ∀ i<n, (visit (t+i)).2=(visit (u+i)).2) : word t n=word u n := by
  apply List.ext_getElem
  · rw [word_size,word_size]
  intro i l _
  have a : i<n := by rwa [word_size] at l
  rw [observed a,observed a,h i a]

lemma old_config (p : i<j) (c : run fullStep fullBlank i = run fullStep fullBlank j)
    (t : ℕ) : ∃ u<j, run fullStep fullBlank t = run fullStep fullBlank u := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases l : t<j
    · exact ⟨t,l,rfl⟩
    obtain ⟨u,a,e⟩ := ih (i+(t-j)) (by omega)
    rw [run_add,c,←run_add,Nat.add_sub_of_le (show j≤t by omega)] at e
    exact ⟨u,a,e⟩

theorem repeat_bound (p : i<j) (c : run fullStep fullBlank i = run fullStep fullBlank j)
    (A : Finset ℕ) (n : ℕ) : (catalog A n).card ≤ j := by
  have v : catalog A n ⊆ catalog (range j) n := by
    intro z l
    obtain ⟨t,_,rfl⟩ := mem_image.mp l
    obtain ⟨u,a,y⟩ := old_config p c t
    refine mem_image.mpr ⟨u,mem_range.mpr a,equal_word ?_⟩
    intro m _
    rw [visit,visit,run_add fullStep fullBlank u,run_add fullStep fullBlank t,y]
  exact (card_le_card v).trans (card_image_le.trans_eq (card_range _))

theorem characterize : FullNoRepeat ↔
    ∀ x, x^3 ≤ (catalog (times x) (8*x+1)).card := by
  refine ⟨fun h x => cubic (raw_fresh.mp h _),?_⟩
  intro h i j p c
  have y := (h (j+1)).trans (repeat_bound p c _ _)
  have z := Nat.pow_le_pow_right (show 0<j+1 by omega) (show 1≤3 by decide)
  rw [pow_one] at z
  omega

theorem avoid_subcubic : FullNoRepeat ↔
    ∀ C : ℕ, ∃ A : Finset ℕ, ∃ n : ℕ, 0<n ∧ C*n^2 < (catalog A n).card := by
  constructor
  · intro z C
    let x := 81*C+1
    refine ⟨times x,8*x+1,by omega,lt_of_lt_of_le ?_ (characterize.mp z x)⟩
    have a := Nat.pow_le_pow_left (show 8*x+1 ≤ 9*x by unfold x;omega) 2
    have y : 0 < x^2 := Nat.pow_pos (by unfold x;omega)
    have e := Nat.mul_le_mul_left C a
    have h := Nat.mul_lt_mul_of_pos_right (show 81*C < x by unfold x;omega) y
    nlinarith only [e,h]
  intro z i j p c
  obtain ⟨a,n,l,e⟩ := z j
  have w := repeat_bound p c a n
  have y := Nat.le_mul_of_pos_right j (show 0 < n^2 from Nat.pow_pos l)
  omega

end New18.Room.Flow57
#print axioms New18.Room.Flow57.repeat_bound
#print axioms New18.Room.Flow57.characterize
#print axioms New18.Room.Flow57.avoid_subcubic
