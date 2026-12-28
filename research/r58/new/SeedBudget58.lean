import SeedRow57
/-! Count compulsory decrements before the first possible prime pair,
over an arbitrary interval of row heads. No first-return assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Seed58
open Seed57 Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

variable {m B : ℕ}

lemma prefix_to (v : Valid M o z) (ha : 2 ≤ a) (m : ℕ)
    (g : run M (pair o a 2) n = some (pair o (a+2*(m+1)) 2)) :
    ∃ t u, n=t+u ∧ run M (pair o a 2) t=some (pair o (a+2*m) 2) ∧
      run M (pair o (a+2*m) 2) u=some (pair o (a+2*(m+1)) 2) := by
  rcases advance v ha m with ⟨j,b,lt,stop⟩|⟨t,mid⟩
  · have := exclusive v ha (m+1) g stop
    omega
  obtain ⟨u,_,rest⟩ := ascends v (w:=0) (by omega) le_rfl (by omega) le_rfl
    (by omega) g mid
  rw [Nat.add_sub_cancel] at rest
  have e : run M (pair o a 2) (t+u) = some (pair o (a+2*(m+1)) 2) := by
    rw [run_add,mid]
    exact rest
  exact ⟨t,u,unique_time v (by omega) le_rfl g e,mid,rest⟩

lemma budget (v : Valid M o z) (ha : 2 ≤ a) (size : 2*B ≤ a)
    (D : Finset ℕ) (free : ∀ j, j < m → j ∉ D → ∀ i, i < B →
      ¬ ((a+2*j-i).Prime ∧ (2+i).Prime))
    (g : run M (pair o a 2) n = some (pair o (a+2*m) 2)) :
    m*(a*B) ≤ n + ∑ j ∈ range m, if j ∈ D then a*B else 0 := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    obtain ⟨t,u,rfl,mid,rest⟩ := prefix_to v ha m g
    have c := ih (fun j hj => free j (by omega)) mid
    rw [sum_range_succ,Nat.succ_mul]
    by_cases skip : m ∈ D
    · rw [ite_eq_left skip]
      omega
    have cost := bridge_strict v (W:=a) (w:=0) (by omega) le_rfl (by omega) le_rfl
      (by omega) (free m (by omega) skip) (.inl (by intros; omega)) (by omega) rest
    rw [ite_eq_right skip]
    omega

theorem rows (v : Valid M o z) (ha : 2 ≤ a) (size : 2*B ≤ a)
    (g : run M (pair o a 2) n = some (pair o (a+2*m) 2)) :
    (m - (a+2*m).primeCounting * (B+1).primeCounting) * (a*B) ≤ n := by
  let S := (a+2*m).primesLE ×ˢ (B+1).primesLE
  let D := S.image (fun x => (x.1+x.2-(a+2))/2)
  have cover (j : ℕ) (hj : j < m) (miss : j ∉ D) (i : ℕ) (hi : i < B) :
      ¬ ((a+2*j-i).Prime ∧ (2+i).Prime) := by
    rintro ⟨p,q⟩
    apply miss
    apply mem_image.mpr
    refine ⟨(a+2*j-i,2+i),mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact Nat.mem_primesLE.mpr ⟨by omega,p⟩
    · exact Nat.mem_primesLE.mpr ⟨by omega,q⟩
    simp only
    omega
  have fast := budget v ha size D cover g
  rw [←sum_filter,sum_const,nsmul_eq_mul] at fast
  have cut : ((range m).filter (fun j => j ∈ D)).card ≤ S.card := by
    apply le_trans _ (show D.card ≤ S.card from card_image_le)
    exact card_le_card (fun _ h => (mem_filter.mp h).2)
  rw [show S.card=(a+2*m).primeCounting*(B+1).primeCounting by
    simp [S,Nat.primesLE_card_eq_primeCounting]] at cut
  have charge := Nat.mul_le_mul_right (a*B) cut
  rw [Nat.sub_mul]
  exact Nat.sub_le_iff_le_add.mpr (fast.trans (Nat.add_le_add_left charge _))

end Goldbach18.Seed58
#print axioms Goldbach18.Seed58.budget
#print axioms Goldbach18.Seed58.rows

