import SparseUnion
import WeightedWindow
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 200000
namespace Lens.Focus
variable {n d b : ℕ}
theorem tally_lower (hd : 2^2048≤d) (h : Vast d n)
    (g : tally (levels d) ((n-3)/6) false ≤ b) :
    n ≤ 39*b*n.log2^2 := by
  have dl : 2≤d := (show (2:ℕ)≤2^2048 by decide +kernel).trans hd
  have lo : 8192 ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : (8:ℕ)≠0)).mp
    apply le_trans _ h
    exact (show (8192:ℕ)^8≤2^4000 by decide +kernel).trans
      (Nat.le_mul_of_pos_right _ (show 0<d^39 by positivity))
  have up : 39*d.log2 ≤ 8*n.log2 := by
    have l : 2^(4000+d.log2*39)<2^((n.log2+1)*8) := by
      rw [pow_add,pow_mul 2 d.log2,pow_mul 2 (n.log2+1)]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.log2_self_le (by omega : d ≠ 0)) 39)).trans_lt
          (h.trans_lt ((Nat.pow_lt_pow_iff_left (by decide : (8:ℕ)≠0)).mpr Nat.lt_log2_self))
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp l
    omega
  have c : (n-3)/6 ≤ 153*b*d.log2^2 := by
    let m := (n-3)/6
    have a := (sharp hd (entrance hd h)).trans (Nat.cast_le.mpr g)
    have x := mul_le_mul_of_nonneg_right (LogMass.lower dl) (show 0≤(m:ℚ) by positivity)
    have y := mul_le_mul_of_nonneg_right a (sq_nonneg (d.log2:ℚ))
    change m ≤ _
    exact_mod_cast (by unfold m at *; linarith only [x,y] :
      (m:ℚ) ≤ 153*b*(d.log2:ℚ)^2)
  have y := Nat.mul_le_mul_left b (Nat.pow_le_pow_left up 2)
  rw [mul_pow,mul_pow] at y
  linarith only [c,y,show 90*n≤541*((n-3)/6) by omega,Nat.zero_le (b*n.log2^2)]
end Lens.Focus
namespace Gold32
open Finset Frontier Gold28 Gold29
variable {n d : ℕ}
private lemma fold_focus (s : Finset ℕ) (f : ∀ x∈s, 2≤x ∧ 2≤n-x ∧ Clear d x (n-x)) :
    ∃ t : Finset ℕ, s.card ≤ 2*t.card ∧
      ∀ x∈t, 2≤x ∧ x≤n-x ∧ Clear d x (n-x) := by
  let t := s.image fun x => min x (n-x)
  have sub : s ⊆ t ∪ t.image (fun a => n-a) := by
    intro x hx
    have p := (f x hx).2.1
    have mem : min x (n-x)∈t := mem_image_of_mem _ hx
    by_cases h : x≤n-x
    · rw [min_eq_left h] at mem
      exact mem_union_left _ mem
    rw [min_eq_right (by omega)] at mem
    exact mem_union_right _ (mem_image.mpr ⟨n-x,mem,by omega⟩)
  refine ⟨t,?_,?_⟩
  · have a := (card_le_card sub).trans (card_union_le _ _)
    have b : (t.image fun a => n-a).card ≤ t.card := card_image_le
    omega
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨l,r,c⟩ := f u hu
  by_cases h : u≤n-u
  · rw [min_eq_left h]
    exact ⟨l,h,c⟩
  rw [min_eq_right (by omega),show n-(n-u)=u by omega]
  exact ⟨r,by omega,fun p pr le => (c p pr le).symm⟩

/-- Keep a factor of two if both admissible classes modulo six are used. -/
theorem weighted_source_at {f : ℕ} (ev : n%2=0) (lo : 2^20000≤n) (hd : 2^4000≤d)
    (h : 2^4000*d^39≤n^8) (hf : f=1 ∨ f=2 ∧ n%3=0) :
    ∃ S : Finset ℕ, Source n d S ∧
      (f:ℚ)*pruneWeight d n*n ≤ 78*(S.card:ℚ)*(n.log2:ℚ)^2 := by
  have dl : 2^2048 ≤ d := (Nat.pow_le_pow_right (by decide) (by decide : 2048≤4000)).trans hd
  have hn : 4≤n := le_trans (show (2:ℕ)^2 ≤ 2^20000 from Nat.pow_le_pow_right (by decide) (by decide)) lo
  let m := (n-3)/6
  let q : ℚ := f*pruneWeight d n
  have hi : 2+6*m+1≤n := by unfold m;omega
  have w : ∃ s : Finset ℕ, q*(Lens.tally (Lens.levels d) m false:ℚ) ≤ s.card ∧
      ∀ a∈s, 2≤a ∧ a<2+6*m ∧ Clear d a (n-a) := by
    unfold q
    rcases hf with rfl|⟨rfl,h3⟩
    · rw [Nat.cast_one,one_mul]
      exact weighted_window ev le_rfl hi d
    rw [Nat.cast_ofNat]
    exact weighted_double ev le_rfl hi d h3
  obtain ⟨s,u,v⟩ := w
  obtain ⟨t,g,k⟩ := fold_focus (n:=n) (d:=d) s (by
    intro a ha
    obtain ⟨l,r,c⟩ := v a ha
    exact ⟨l,by omega,c⟩)
  refine ⟨t,?_,?_⟩
  · intro a ha
    obtain ⟨x,y,z⟩ := k a ha
    exact ⟨x,y,by omega,z⟩
  have a : (n:ℚ) ≤ 39*(Lens.tally (Lens.levels d) m false:ℚ)*(n.log2:ℚ)^2 := by
    exact_mod_cast Lens.Focus.tally_lower dl h le_rfl
  have b : q*(Lens.tally (Lens.levels d) m false:ℚ) ≤ 2*(t.card:ℚ) :=
    u.trans (by exact_mod_cast g)
  have nq : 0≤q := mul_nonneg (by positivity) (product_pos d n).le
  change q*n ≤ _
  linarith only [mul_le_mul_of_nonneg_left a nq,mul_le_mul_of_nonneg_right b (sq_nonneg (n.log2:ℚ))]

theorem weighted_source (ev : n%2=0) (lo : 2^20000≤n) :
    ∃ (d : ℕ) (S : Finset ℕ), 2^4000≤d ∧
      2^4000*d^39 ≤ n^8 ∧ n^8 < 2^4000*(d+1)^39 ∧ n < (d+1)^5 ∧
      Source n d S ∧ pruneWeight d n*n ≤ 78*(S.card:ℚ)*(n.log2:ℚ)^2 := by
  obtain ⟨d,hd,h,u,r⟩ := Almost.radius39 lo
  obtain ⟨S,s,b⟩ := weighted_source_at ev lo hd h (f:=1) (.inl rfl)
  rw [Nat.cast_one,one_mul] at b
  exact ⟨d,S,hd,h,u,r,s,b⟩

lemma large_bits (lo : 2^20000≤n) : 2048≤n.log2 := by
  have pos : 0<n := lt_of_lt_of_le (by positivity) lo
  exact le_trans (by decide : 2048≤20000) ((Nat.le_log2 pos.ne').mpr lo)

end Gold32
#print axioms Lens.Focus.tally_lower
#print axioms Gold32.weighted_source_at
#print axioms Gold32.weighted_source
#print axioms Gold32.large_bits
