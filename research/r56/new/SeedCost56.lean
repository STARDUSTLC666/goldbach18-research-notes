import SeedKey56
/-! Short lists can be padded to their maximum allowed length. The
remaining words cost at least one more crossing than that length. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Seed56
open Cross49 Seed55 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n r R l : ℕ}

theorem recover_le {s t : List (Fin k)} (hs : s.length ≤ l) (ht : t.length ≤ l)
    (eq : word l s = word l t) : s=t := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < l
  · exact congrFun eq ⟨i,hi⟩
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

def Keys.short (h : Keys k R q n) (l : ℕ) := h.S.filter fun i => (h.L i).length ≤ l

theorem Keys.small (h : Keys k R q n) (l : ℕ) :
    (h.short l).card ≤ R*(k+1)^l := by
  let U := range R ×ˢ (univ : Finset (Fin l → Option (Fin k)))
  have size : U.card=R*(k+1)^l := by simp [U]
  rw [←size]
  apply card_le_card_of_injOn (fun i => (h.C i,word l (h.L i)))
  · intro i hi
    exact mem_product.mpr ⟨mem_range.mpr (h.bound i (mem_filter.mp hi).1),mem_univ _⟩
  intro i hi j hj e
  obtain ⟨si,li⟩ := mem_filter.mp hi
  obtain ⟨sj,lj⟩ := mem_filter.mp hj
  exact h.distinguish i si j sj (congrArg Prod.fst e) (recover_le li lj (congrArg Prod.snd e))

theorem Keys.price (h : Keys k R q n) (l : ℕ) : (q-R*(k+1)^l)*(l+1) ≤ n := by
  calc
    _ ≤ (h.S \ h.short l).card*(l+1) := by
      rw [card_sdiff_of_subset (show h.short l⊆h.S from filter_subset _ _),h.size]
      exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (h.small l) _)
    _ = ∑ _i ∈ h.S \ h.short l, (l+1) := by simp
    _ ≤ ∑ i ∈ h.S \ h.short l, (h.L i).length := by
      apply sum_le_sum
      intro i hi
      obtain ⟨si,ne⟩ := mem_sdiff.mp hi
      by_contra! low
      exact ne (mem_filter.mpr ⟨si,by omega⟩)
    _ ≤ ∑ i ∈ h.S, (h.L i).length := sum_le_sum_of_subset (sdiff_subset)
    _ ≤ n := h.charge

theorem cost (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b)
    (sum : p+q=a+b) (g : run M (pair o p q) n=some (pair o a b))
    (hr : 0<r) (avoid : ∀ d, 0<d → d<r → ¬ Family M o p q a b d) (l : ℕ) :
    (q-((q/r+4)*(k+1)^l))*l ≤ n := by
  have _pos := ha
  obtain ⟨h⟩ := grouped v hp hq hb sum g hr avoid
  exact (Nat.mul_le_mul_left _ (Nat.le_succ l)).trans (h.price l)

end Goldbach18.Seed56
#print axioms Goldbach18.Seed56.Keys.price
#print axioms Goldbach18.Seed56.cost
