import SeedCost56
/-! Counting the exact lengths avoids losing an alphabet symbol and
summation gives the full leading coefficient of the logarithm. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Goldbach18.Seed56
open Finset
variable {k n q R l : ℕ}

def string (o : Fin k) (l : ℕ) (s : List (Fin k)) (i : Fin l) := s[i.val]?.getD o

theorem decode {s t : List (Fin k)} {o : Fin k} (hs : s.length=l) (ht : t.length=l)
    (eq : string o l s = string o l t) : s=t := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < l
  · have e := congrFun eq ⟨i,hi⟩
    simp only [string,List.getElem?_eq_getElem (show i<s.length by omega),
      List.getElem?_eq_getElem (show i<t.length by omega),Option.getD_some] at e
    rw [List.getElem?_eq_getElem (show i<s.length by omega),
      List.getElem?_eq_getElem (show i<t.length by omega),e]
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

def Keys.level (h : Keys k R q n) (l : ℕ) := h.S.filter fun i => (h.L i).length=l

theorem Keys.count (h : Keys k R q n) (o : Fin k) (l : ℕ) :
    (h.level l).card ≤ R*k^l := by
  let U := range R ×ˢ (univ : Finset (Fin l → Fin k))
  have size : U.card=R*k^l := by simp [U]
  rw [←size]
  apply card_le_card_of_injOn (fun i => (h.C i,string o l (h.L i)))
  · intro i hi
    exact mem_product.mpr ⟨mem_range.mpr (h.bound i (mem_filter.mp hi).1),mem_univ _⟩
  intro i hi j hj e
  obtain ⟨si,li⟩ := mem_filter.mp hi
  obtain ⟨sj,lj⟩ := mem_filter.mp hj
  exact h.distinguish i si j sj (congrArg Prod.fst e) (decode li lj (congrArg Prod.snd e))

def deficit (k t : ℕ) := ∑ l ∈ range t, (t-l)*k^l

theorem Keys.exact_cost (h : Keys k R q n) (o : Fin k) (t : ℕ) :
    q*t ≤ n+R*deficit k t := by
  have E : (∑ i ∈ h.S, (t-(h.L i).length)) =
      ∑ l ∈ range t, (t-l)*(h.level l).card := by
    calc
      _ = ∑ i ∈ h.S, ∑ l ∈ range t, if (h.L i).length=l then (t-l) else 0 := by
        apply sum_congr rfl
        intro i _
        simp only [sum_ite_eq,mem_range]
        split <;> omega
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro l _
        rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]
        rfl
  calc
    _ = ∑ _i ∈ h.S, t := by simp [h.size]
    _ ≤ ∑ i ∈ h.S, ((h.L i).length+(t-(h.L i).length)) := by
      apply sum_le_sum
      intro i _
      omega
    _ ≤ _ := by
      rw [sum_add_distrib,E]
      apply Nat.add_le_add h.charge
      unfold deficit
      rw [mul_sum]
      apply sum_le_sum
      intro l _
      rw [mul_left_comm R]
      exact Nat.mul_le_mul_left _ (h.count o l)

theorem deficit_succ (k t : ℕ) : deficit k (t+1) = (t+1)+k*deficit k t := by
  unfold deficit
  rw [sum_range_succ',mul_sum,add_comm]
  simp only [Nat.sub_zero,pow_zero,mul_one,add_right_inj]
  apply sum_congr rfl
  intro l _
  rw [Nat.add_sub_add_right,pow_succ]
  ring

theorem deficit_le (hk : 2≤k) (t : ℕ) : deficit k t + (t+2) ≤ 2*k^t := by
  induction t with
  | zero => simp [deficit]
  | succ t ih =>
    rw [deficit_succ,pow_succ]
    have e := Nat.mul_le_mul_right (t+2) hk
    have m := Nat.mul_le_mul_left k ih
    nlinarith

end Goldbach18.Seed56
#print axioms Goldbach18.Seed56.Keys.exact_cost
#print axioms Goldbach18.Seed56.deficit_le
