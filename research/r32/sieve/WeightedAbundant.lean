import WeightedAvoid
import WeightedDyad
/-! Lift the full source past a positive proportion of the available
binary layers and still retain at least half its weight. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 200000
namespace Gold32
open Finset Frontier Gold28 OddCert
variable {n d L : ℕ} {S : Finset ℕ}

theorem lift_source (hd : 2≤d) (sq : d^4≤n) (dn : n<(d+1)^5) (g : 2048≤n.log2)
    (s : Source n d S) (b : pruneWeight d n*n ≤ 78*(S.card:ℚ)*(n.log2:ℚ)^2)
    (len : 1560000*L≤d.log2) :
    ∃ T⊆S, S.card ≤ 2*T.card ∧
      pruneWeight d n*n ≤ 156*(T.card:ℚ)*(n.log2:ℚ)^2 ∧ Source n (d*2^L) T := by
  let u := d*2^L
  let E := (Ioc d u).filter Nat.Prime
  have h (p : ℕ) (hp : p∈E) : d<p ∧ p≤u ∧ p.Prime := by
    obtain ⟨a,hp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp a
    exact ⟨l,r,hp⟩
  have x := Nat.log2_self_le (by omega : d≠0)
  have sq' : u^2≤n := by
    have y : u ≤ d^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_left d ((Nat.pow_le_pow_right (by decide) (by omega : L≤d.log2)).trans x)
    exact (Nat.pow_le_pow_left y 2).trans (by rwa [←pow_mul])
  have deep : Deep n d E := fun p hp =>
    ⟨(h p hp).1,(h p hp).2.2,(Nat.pow_le_pow_left (h p hp).2.1 2).trans sq'⟩
  have cost : 780000*mass E≤1 := by
    have pos : 0<(d.log2:ℚ) := by exact_mod_cast
      (show 1≤d.log2 from (Nat.le_log2 (by omega)).mpr hd)
    apply le_of_mul_le_mul_right _ pos
    have a := (span_mass (L:=L) x h).1
    have c : 1560000*(L:ℚ)≤d.log2 := by exact_mod_cast len
    linarith only [a,c]
  obtain ⟨f,z,t,ok⟩ := avoid_source dn g s b deep cost
  refine ⟨S\struck n S E,sdiff_subset,f,z,?_⟩
  intro a ha
  obtain ⟨v,y,e,w⟩ := t a ha
  refine ⟨v,y,e,fun p pr le => ?_⟩
  by_cases dp : p≤d
  · exact w p pr dp
  exact ok a ha p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,le⟩,pr⟩)

theorem abundant_spread (ev : n%2=0) (lo : 2^20000≤n) :
    ∃ (d : ℕ) (T : Finset ℕ), 2^4000≤d ∧
      2^4000*d^39 ≤ n^8 ∧ n^8 < 2^4000*(d+1)^39 ∧ n < (d+1)^5 ∧
      pruneWeight d n*n ≤ 156*(T.card:ℚ)*(n.log2:ℚ)^2 ∧
      Source n (d*2^(d.log2/1560000)) T ∧
      ∀ a∈T, a.primeFactorsList.length ≤ 4 ∧ (n-a).primeFactorsList.length ≤ 4 := by
  obtain ⟨d,S,hd,h,w,dn,s,b⟩ := weighted_source ev lo
  have dl : 2≤d := (by decide +kernel : (2:ℕ)≤2^4000).trans hd
  have sq : d^4≤n := by
    apply (Nat.pow_le_pow_iff_left (by decide : (8:ℕ)≠0)).mp
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by omega : 0<d) (by decide : 4*8≤39)).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0<(2:ℕ)^4000)).trans h)
  obtain ⟨T,sub,_,count,source⟩ :=
    lift_source dl sq dn (large_bits lo) s b (Nat.mul_div_le _ _)
  refine ⟨d,T,hd,h,w,dn,count,source,?_⟩
  intro a ha
  obtain ⟨x,y,_,c⟩ := s a (sub ha)
  have f : Rough d a := ⟨x,fun p hp z _ => (c p hp z).1⟩
  have e : Rough d (n-a) := ⟨x.trans y,fun p hp z _ => (c p hp z).2⟩
  change n<(d+1)^(4+1) at dn
  exact ⟨Almost.count_le f (by decide) (by omega),Almost.count_le e (by decide) (by omega)⟩

end Gold32
#print axioms Gold32.lift_source
#print axioms Gold32.abundant_spread
