import TimeWord
/-! Bound the number of positive visits using strict increase at successive
visits. The possible initial visit at time zero carries no rank constraint. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace New18.Room.Time32

theorem count_ranked (x : Conf) (n B : ℕ) (r : Conf → ℕ)
    (bound : ∀ i ≤ n, r (run step x i) < B)
    (rise : ∀ i j, 0 < i → i < j → j ≤ n →
      (run step x i).s = .O → (run step x j).s = .O →
      (∀ t, i < t → t < j → (run step x t).s ≠ .O) →
      r (run step x i) < r (run step x j)) :
    count x (n+1) ≤ B+1 := by
  have keep (u : ℕ) (hu : u ≤ n) : count x (u+1) ≤ 1 ∨
      ∃ i, 0 < i ∧ i ≤ u ∧ (run step x i).s = .O ∧
        (∀ t, i < t → t ≤ u → (run step x t).s ≠ .O) ∧
        count x (u+1) ≤ r (run step x i)+2 := by
    induction u with
    | zero =>
      left
      rw [count,count]
      split <;> omega
    | succ u ih =>
      have a := ih (by omega)
      rw [count]
      split
      · rename_i hit
        right
        refine ⟨u+1,by omega,le_rfl,hit,by intros;omega,?_⟩
        rcases a with small|⟨i,pos,hi,prev,clear,v⟩
        · omega
        have h := rise i (u+1) pos (by omega) hu prev hit
          (fun t lo top => clear t lo (by omega))
        omega
      rename_i miss
      rcases a with small|⟨i,pos,hi,prev,clear,v⟩
      · left;omega
      refine .inr ⟨i,pos,by omega,prev,?_,by omega⟩
      intro t lo top
      rcases (show t ≤ u ∨ t=u+1 by omega) with h|rfl
      · exact clear t lo h
      exact miss
  rcases keep n le_rfl with small|⟨i,_,hi,_,_,v⟩
  · omega
  have b := bound i hi
  omega
end New18.Room.Time32
#print axioms New18.Room.Time32.count_ranked
