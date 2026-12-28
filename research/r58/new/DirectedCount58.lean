import DirectedPort58
/-! Counting disjoint windows for a two-input test and for arbitrary
rising paths in a machine of directional capacity c. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Goldbach18.Strip58
open Seed55 Seed54 Seed56 Cross49 Finset Port56
variable {k c n p q a b D : ℕ} {M : Machine k} {o z : Fin k} {f : ℕ → A k}
  {l : ℤ} {g : Plug}

theorem packWindows (u : ℕ)
    (win : ∀ l : ℤ, (p:ℤ)+2 ≤ l → l+u-1 ≤ (p:ℤ)+q+2 → (f n).p ≠ l →
      ∃ i, i < n ∧ l ≤ (f i).p ∧ (f i).p ≤ l+u-1 ∧ erase f i) :
    q/u ≤ (erased f p q n).card := by
  let m := q/u
  let raw (i : Fin m) : ℤ := (p:ℤ)+2+↑(i.val*u)
  let base (i : Fin m) := raw i + if raw i < (f n).p then 0 else 1
  have lo (i : Fin m) : (p:ℤ)+2 ≤ base i := by unfold base raw;split <;> omega
  have endAt (i : Fin m) : base i+u-1 ≤ (p:ℤ)+q+2 := by
    have tmp : (i.val+1)*u ≤ q :=
      (Nat.mul_le_mul_right _ i.isLt).trans (Nat.div_mul_le_self _ _)
    rw [Nat.succ_mul] at tmp
    unfold base raw
    split <;> omega
  have point (i : Fin m) : ∃ t, t < n ∧ base i ≤ (f t).p ∧
      (f t).p ≤ base i+u-1 ∧ erase f t :=
    win (base i) (lo i) (endAt i) (by unfold base;split <;> omega)
  choose t ht using point
  let g (i : Fin m) := (f (t i)).p
  have strict : StrictMono g := by
    intro i j ij
    have tmp : (i.val+1)*u ≤ j.val*u := Nat.mul_le_mul_right _ ij
    rw [Nat.succ_mul] at tmp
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

theorem Room.narrow (room : Room M c) (valid : Valid M o z)
    (hp : 1 ≤ p) (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (rise : p+q < a+b) (w : Trace M o p q a b n f)
    (lo : (p:ℤ)+2 ≤ l) (hi : l+↑(c+1:ℕ)-1 ≤ (p:ℤ)+q+2) (ne : (f n).p ≠ l) :
    ∃ i, i < n ∧ l ≤ (f i).p ∧ (f i).p ≤ l+↑(c+1:ℕ)-1 ∧ erase f i := by
  by_contra! none
  have clean : Solid l (l+↑(c+1:ℕ)-1) (f 0).tape := by
    intro j u v
    rw [contents w.src,w.start,decide_eq_true_eq]
    omega
  have g := still w.path clean none
  have e := g.last l le_rfl (by omega)
  have d := g.last (l+↑(c+1:ℕ)-1) (by omega) le_rfl
  rw [contents w.dst,decide_eq_true_eq] at e d
  obtain ⟨j,_,quiet⟩ := large_quiet (p:=p) hq (Nat.factorial_pos (max c 1)) 0
  obtain ⟨t,tape⟩ := terminal valid quiet hp (by omega)
  have path := room.extend (by omega : l+↑c ≤ l+↑(c+1:ℕ)-1)
    (D:=(max c 1).factorial*j)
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

theorem Room.rise (room : Room M c) (valid : Valid M o z)
    (hp : 1 ≤ p) (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (rise : p+q < a+b) (w : Trace M o p q a b n f) :
    q/(c+1) ≤ (erased f p q n).card :=
  packWindows (c+1) (fun _ => room.narrow valid hp hq ha hb rise w)

theorem Room.mergeCount (room : Room M c) (valid : Valid M o z)
    (hp : p.Prime) (hq : q.Prime) :
    Writes M o p q (p+q) 2 (q/(c+1)) :=
  ⟨(valid.updates p q hp.two_le hq.two_le).1 ⟨hp,hq⟩,
    fun _ _ w => room.rise valid (by have := hp.two_le;omega) hq.two_le
      (by have := hp.two_le;omega) le_rfl (by omega) w⟩

theorem Probe.count (pr : Progress g) (hq : q.Prime)
    (many : ∀ d : ℕ, 0 < d → d ≤ max 10 1 → d ∣ D)
    (bad : ¬(q+D).Prime) (first : RightAtTwo g q) (later : RightAtTwo g (q+D)) :
    Writes (board g) 14 2 q (2+q) 2 (q/11) := by
  refine ⟨first.1 hq,?_⟩
  intro n f tr
  apply packWindows
  intro l lo hi ne
  obtain ⟨i,e,u,v,t⟩ := required pr hq.two_le many bad later tr l (by omega) (by omega) ne
  exact ⟨i,e,u,by omega,t⟩

theorem Probe.small (pr : Progress g) (first : RightAtTwo g 13) (later : RightAtTwo g 2533) :
    Writes (board g) 14 2 13 15 2 1 :=
  count (q:=13) pr (by decide +kernel) shorter (by decide +kernel) first later

theorem Probe.three (pr : Progress g) (first : RightAtTwo g 41) (later : RightAtTwo g 2561) :
    Writes (board g) 14 2 41 43 2 3 :=
  count (q:=41) pr (by decide +kernel) shorter (by decide +kernel) first later

theorem Probe.large (valid : Valid (board g) 14 17) :
    Writes (board g) 14 2 524287 524289 2 47662 :=
  (capacity g).mergeCount (p:=2) (q:=524287) valid Nat.prime_two (by norm_num)

end Goldbach18.Strip58
#print axioms Goldbach18.Strip58.packWindows
#print axioms Goldbach18.Strip58.Room.rise
#print axioms Goldbach18.Strip58.Room.mergeCount
#print axioms Goldbach18.Strip58.Probe.count
#print axioms Goldbach18.Strip58.Probe.small
#print axioms Goldbach18.Strip58.Probe.three
#print axioms Goldbach18.Strip58.Probe.large
