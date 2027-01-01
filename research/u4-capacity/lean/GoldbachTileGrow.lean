import GoldbachTileGraph

/-!
# Greedy growth of a complete bipartite graph with many common neighbours
-/

namespace TileGrow
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileGraph

theorem step {E : Finset (ℕ × ℕ)} {V X Y : Finset ℕ} {d B : ℝ}
    (hd : 0 < d) (hb : 0 < B) (hv : (V.card:ℝ) ≤ d*B)
    (hx : (X.card:ℝ) ≤ d) (hy : Y ⊆ high E V d) (hn : 0 < (Y.card:ℝ)) :
    ∃ x ∈ V \ X, (Y.card:ℝ) ≤ ((right E Y x).card:ℝ)*B := by
  have hs : (Y.card:ℝ)*d ≤ ∑ x ∈ V \ X, ((right E Y x).card:ℝ) := by
    rw [transpose]
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum fun y (h : y ∈ Y) => free (hy h) hx)
  have hne : (V \ X).Nonempty := by
    by_contra! h
    rw [h,sum_empty] at hs
    exact (mul_pos hn hd).not_ge hs
  apply exists_le_of_sum_le (f:=fun _ => (Y.card:ℝ))
    (g:=fun x => ((right E Y x).card:ℝ)*B) hne
  rw [sum_const,nsmul_eq_mul,← sum_mul]
  have hw := (Nat.cast_le.mpr (card_le_card (sdiff_subset (s:=V) (t:=X)))).trans hv
  exact (mul_le_mul_of_nonneg_right hw hn.le).trans
    ((by ring : d*B*Y.card = Y.card*d*B).le.trans (mul_le_mul_of_nonneg_right hs hb.le))

theorem grow {E : Finset (ℕ × ℕ)} {V : Finset ℕ} {d B : ℝ}
    (hd : 0 < d) (hb : 0 < B) (hv : (V.card:ℝ) ≤ d*B)
    (hm : d ≤ ((high E V d).card:ℝ)) (r : ℕ) (hr : (r:ℝ) ≤ d) :
    ∃ X ⊆ V, X.card = r ∧ ∃ Y ⊆ high E V d, d ≤ (Y.card:ℝ)*B^r ∧ X ×ˢ Y ⊆ E := by
  induction r with
  | zero => exact ⟨∅,empty_subset _,card_empty,_,Subset.rfl,by simpa,by simp⟩
  | succ r ih =>
    have hle : (r:ℝ) ≤ d := (Nat.cast_le.mpr (Nat.le_succ r)).trans hr
    obtain ⟨X,hv',hx,Y,hy,hc,he⟩ := ih hle
    have hn : 0 < (Y.card:ℝ) := pos_of_mul_pos_left (hd.trans_le hc) (by positivity)
    obtain ⟨x,hx',hn'⟩ := step hd hb hv (by rwa [hx]) hy hn
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx'
    refine ⟨insert x X,insert_subset h₁ hv',by rw [card_insert_of_notMem h₂,hx],
      right E Y x,(filter_subset _ _).trans hy,?_,?_⟩
    · exact hc.trans ((mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ B^r)).trans_eq
        (by rw [pow_succ];ring))
    · rintro ⟨i,j⟩ h
      obtain ⟨hi,hj⟩ := mem_product.mp h
      obtain ⟨hj,hij⟩ := mem_filter.mp hj
      rcases mem_insert.mp hi with hi|hi
      · change i = x at hi
        subst i
        exact hij
      exact he (mem_product.mpr ⟨hi,hj⟩)

theorem rectangle {E : Finset (ℕ × ℕ)} {V : Finset ℕ} {Z B s : ℝ} {r : ℕ}
    (hz : 0 < Z) (hb : 0 < B) (hv : (V.card:ℝ) ≤ Z) (he : E ⊆ V ×ˢ V)
    (h : 3*Z*(Z/B) < (E.card:ℝ)) (hr : (r:ℝ) ≤ Z/B) (hs : s*B^r ≤ Z/B) :
    ∃ X Y : Finset ℕ, X.card = r ∧ s ≤ (Y.card:ℝ) ∧ X ×ˢ Y ⊆ E := by
  have hd : 0 < Z/B := by positivity
  obtain ⟨X,_,hx,Y,_,hy,hh⟩ := grow hd hb (by rwa [div_mul_cancel₀ _ hb.ne'])
    (many hd hv he h) r hr
  exact ⟨X,Y,hx,le_of_mul_le_mul_right (hs.trans hy) (by positivity),hh⟩

end
end TileGrow
