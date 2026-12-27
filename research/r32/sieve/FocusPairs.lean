import FocusCount
set_option autoImplicit false
set_option exponentiation.threshold 200000
set_option maxHeartbeats 3000000
namespace Frontier.Almost
open Finset OddCert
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

/-- At n ≥ 2^20000, the root of n^8 / 2^4000 of degree 39 is
at least the ordinary fifth root, and the ratio grows unboundedly. -/
lemma radius39 (lo : 2^20000 ≤ n) : ∃ d : ℕ, 2^4000 ≤ d ∧
    2^4000*d^39 ≤ n^8 ∧ n^8 < 2^4000*(d+1)^39 ∧ n < (d+1)^5 := by
  obtain ⟨d,h,up⟩ := integer_root (n^8/2^4000) (by decide : 1≤39)
  have pos : 0 < (2:ℕ)^4000 := by positivity
  have l : 2^4000*d^39 ≤ n^8 := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le pos).mp h
  have u : n^8 < 2^4000*(d+1)^39 := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul pos).mp up
  have hd : 2^4000 ≤ d := by
    have b : 2^4000*(2^4000:ℕ)^39 ≤ n^8 := by
      rw [←pow_mul,←pow_add]
      have a := Nat.pow_le_pow_left lo 8
      rwa [←pow_mul] at a
    have v := Nat.lt_of_mul_lt_mul_left (b.trans_lt u)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (by decide : (39:ℕ)≠0)).mp v)
  refine ⟨d,hd,l,u,?_⟩
  apply (Nat.pow_lt_pow_iff_left (by decide : (8:ℕ)≠0)).mp
  refine u.trans_le ?_
  rw [← pow_mul,show 5*8=1+39 by rfl,pow_add,pow_one]
  exact Nat.mul_le_mul_right _ (hd.trans (Nat.le_succ _))

theorem abundant39 (ev : n%2=0) (lo : 2^20000≤n) :
    ∃ (d : ℕ) (s : Finset ℕ), 2^4000*d^39 ≤ n^8 ∧ n^8 < 2^4000*(d+1)^39 ∧
      n ≤ 78*s.card*n.log2^2 ∧
      ∀ a∈s, 2≤a ∧ a≤n-a ∧ a+(n-a)=n ∧ Clear d a (n-a) ∧
        a.primeFactorsList.length ≤ 4 ∧ (n-a).primeFactorsList.length ≤ 4 := by
  obtain ⟨d,h,l,up,r⟩ := radius39 lo
  have hd : 2^2048 ≤ d := (Nat.pow_le_pow_right (by decide) (by decide : 2048≤4000)).trans h
  have hn : 4≤n := le_trans (show (2:ℕ)^2 ≤ 2^20000 from Nat.pow_le_pow_right (by decide) (by decide)) lo
  obtain ⟨s,u,v⟩ := window (m:=(n-3)/6) ev (by decide : 2 ≤ 2) (by omega) d
  obtain ⟨t,w,k⟩ := fold_focus (n:=n) (d:=d) s (fun a ha =>
    ⟨(v a ha).1,(v a ha).2.2⟩)
  refine ⟨d,t,l,up,Lens.Focus.count hd l (u.trans w),?_⟩
  intro a ha
  obtain ⟨x,b,c⟩ := k a ha
  have f : Rough d a := ⟨x,fun p hp z _ => (c p hp z).1⟩
  have g : Rough d (n-a) := ⟨by omega,fun p hp z _ => (c p hp z).2⟩
  change n < (d+1)^(4+1) at r
  exact ⟨x,b,by omega,c,count_le f (by decide) (by omega),count_le g (by decide) (by omega)⟩
end Frontier.Almost
#print axioms Frontier.Almost.radius39
#print axioms Frontier.Almost.abundant39
