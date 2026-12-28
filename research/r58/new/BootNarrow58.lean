import BootChallenge58
/-! On a rising path, omit just one initial cell in the count.
If a window starts exactly at the terminal head, slide it one
place to the right. The resulting windows remain disjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Goldbach18.Strip58
open Seed55 Seed54 Seed56 Cross49 Finset
variable {k n p q a b : ℕ} {M : Machine k} {o z : Fin k} {l : ℤ} {f : ℕ → A k}

theorem narrow (valid : Valid M o z)
    (hp : 1 ≤ p) (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (rise : p+q < a+b) (w : Trace M o p q a b n f)
    (lo : (p:ℤ)+2 ≤ l) (hi : l+k-1 ≤ (p:ℤ)+q+2) (ne : (f n).p ≠ l) :
    ∃ i, i < n ∧ l ≤ (f i).p ∧ (f i).p ≤ l+k-1 ∧ erase f i := by
  by_contra! none
  have hk : 0 < k := by have := o.isLt;omega
  have clean : Solid l (l+k-1) (f 0).tape := by
    intro j u v
    rw [contents w.src,w.start,decide_eq_true_eq]
    omega
  have g := still w.path clean none
  have e := g.last l le_rfl (by omega)
  have d := g.last (l+k-1) (by omega) le_rfl
  rw [contents w.dst,decide_eq_true_eq] at e d
  obtain ⟨j,_,quiet⟩ := large_quiet (p:=p) hq (Nat.factorial_pos k) 0
  obtain ⟨t,tape⟩ := terminal valid quiet hp (by omega)
  have path := extend (by omega : l+k ≤ l+k-1+1)
    (D:=k.factorial*j)
    (fun i e f => dvd_mul_of_dvd_left (Nat.dvd_factorial e f) j)
    g (Or.inl (by rw [w.start];omega)) (Or.inl (by omega))
  rw [backPair w.src (by rw [w.start];omega) (by rw [w.start];omega)] at path
  rcases d with d|d
  · rw [frontPair w.dst (by omega) (by omega)] at path
    obtain ⟨_,r⟩ := path
    obtain ⟨_,_,u⟩ := after (valid.stops _) tape r
    obtain ⟨_,eq⟩ := finish valid _ _ (by omega) hb u (valid.stops _)
    have := Unit51.length_eq eq
    omega
  rw [backPair w.dst (by omega) (by omega)] at path
  obtain ⟨_,r⟩ := path
  obtain ⟨_,_,u⟩ := after (valid.stops _) tape r
  obtain ⟨_,eq⟩ := finish valid _ _ ha (by omega) u (valid.stops _)
  have := Unit51.length_eq eq
  omega

theorem denseRise (valid : Valid M o z)
    (hp : 1 ≤ p) (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (rise : p+q < a+b) (w : Trace M o p q a b n f) :
    q/k ≤ (erased f p q n).card := by
  let m := q/k
  let raw (i : Fin m) : ℤ := (p:ℤ)+2+↑(i.val*k)
  let base (i : Fin m) := raw i + if raw i < (f n).p then 0 else 1
  have lo (i : Fin m) : (p:ℤ)+2 ≤ base i := by unfold base raw;split <;> omega
  have endAt (i : Fin m) : base i+k-1 ≤ (p:ℤ)+q+2 := by
    have u : (i.val+1)*k ≤ q :=
      (Nat.mul_le_mul_right _ i.isLt).trans (Nat.div_mul_le_self _ _)
    rw [Nat.succ_mul] at u
    unfold base raw
    split <;> omega
  have point (i : Fin m) : ∃ t, t < n ∧ base i ≤ (f t).p ∧
      (f t).p ≤ base i+k-1 ∧ erase f t :=
    narrow valid hp hq ha hb rise w (lo i) (endAt i) (by unfold base;split <;> omega)
  choose t ht using point
  let g (i : Fin m) := (f (t i)).p
  have strict : StrictMono g := by
    intro i j ij
    have u : (i.val+1)*k ≤ j.val*k := Nat.mul_le_mul_right _ ij
    rw [Nat.succ_mul] at u
    have v := (ht i).2.2.1
    have r := (ht j).2.1
    unfold g
    unfold base raw at v r
    split_ifs at v r <;> omega
  have sub : univ.image g ⊆ erased f p q n := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,s,h,e⟩ := ht i
    exact mem_image.mpr ⟨t i,mem_filter.mpr ⟨mem_range.mpr v,
      (lo i).trans s,h.trans (endAt i),e⟩,rfl⟩
  have bound := card_le_card sub
  rwa [card_image_of_injective _ strict.injective,card_univ,Fintype.card_fin] at bound

theorem mergeCount (valid : Valid M o z) (hp : p.Prime) (hq : q.Prime) :
    Writes M o p q (p+q) 2 (q/k) :=
  ⟨(valid.updates p q hp.two_le hq.two_le).1 ⟨hp,hq⟩,
    fun _ _ w => denseRise valid (by have := hp.two_le;omega) hq.two_le
      (by have := hp.two_le;omega) le_rfl (by omega) w⟩
end Goldbach18.Strip58
#print axioms Goldbach18.Strip58.narrow
#print axioms Goldbach18.Strip58.denseRise
#print axioms Goldbach18.Strip58.mergeCount
