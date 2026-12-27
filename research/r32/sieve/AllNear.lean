import Wheel83
/-! Both logarithmic estimates valid for every row length, including zero. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Gold32
open Finset Gold29 Frontier
variable {n d k j : ℕ} {S : Finset ℕ}

private lemma scale {a b c x y f : ℕ} (h : a*x≤b*y) (e : b*f≤a*c) (ha : 0<a) :
    x*f ≤ c*y := by
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    a*(x*f) = a*x*f := by ring
    _ ≤ b*y*f := Nat.mul_le_mul_right _ h
    _ = b*f*y := by ring
    _ ≤ a*c*y := Nat.mul_le_mul_right _ e
    _ = a*(c*y) := by ring

private lemma moderate (lo : 128≤k) (hi : k≤385) (kj : k≤j) :
    3*k^2≤8*(5100*(j.log2+3)) ∧ 3*(k-82)^2≤8*(3156*(j.log2+3)) := by
  by_cases u : 256≤k
  · have a : 8≤j.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    have b := Nat.pow_le_pow_left hi 2
    have c := Nat.pow_le_pow_left (show k-82≤303 by omega) 2
    omega
  have a : 7≤j.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have b := Nat.pow_le_pow_left (show k≤255 by omega) 2
  have c := Nat.pow_le_pow_left (show k-82≤173 by omega) 2
  omega

private lemma big (l : 386≤k) : 3156*k^2 ≤ (k-82)^2*5100 := by
  have h := Nat.pow_le_pow_left (show 304*k≤386*(k-82) by omega) 2
  rw [mul_pow,mul_pow] at h
  omega

/-- Jointly retain the unshifted logarithm and the better asymptotic constant. -/
theorem layer_all (pd : d.Prime) (hd : 83<d) (size : n<d^6)
    (hn : 0<n) (hi : n<2^(2*j)) (hj : 2≤j) (kj : (width n d).log2≤j)
    (ok : ∀ a∈S, Lost n d a) :
    (S.card-1)*(width n d).log2^2 ≤ 5100 * lanes n * (j.log2+3) * width n d ∧
    (S.card-1)*((width n d).log2-82)^2 ≤ 3156 * lanes n * (j.log2+3) * width n d := by
  let k := (width n d).log2
  let t := j.log2+3
  let y := lanes n*width n d
  change (S.card-1)*k^2 ≤ 5100 * lanes n * t * width n d ∧
    (S.card-1)*(k-82)^2 ≤ 3156 * lanes n * t * width n d
  rw [show 5100*lanes n*t*width n d=5100*t*y by unfold y;ring,
    show 3156*lanes n*t*width n d=3156*t*y by unfold y;ring]
  by_cases l : 386≤k
  · have h := layer_log pd (by omega) size hn hi l ok
    have u : (k-82)^2*(S.card-1) ≤ 3156*(t*y) := by
      unfold y t k
      convert h using 1 <;> ring
    constructor
    · rw [mul_assoc]
      exact scale u (big l) (pow_pos (by omega) _)
    rw [mul_comm,mul_assoc]
    exact u
  by_cases a : 128≤k
  · obtain ⟨x,z⟩ := moderate a (by omega) kj
    have c : 8*(S.card-1) ≤ 3*y := by
      rw [show 3*y=3*lanes n*width n d by unfold y;ring]
      exact medium pd hd a ok
    exact ⟨scale c x (by decide),scale c z (by decide)⟩
  have r : 1≤j.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have c : 1*(S.card-1)≤1*y := by
    have h := layer_plain pd (by omega) ok
    unfold y
    omega
  have b := Nat.pow_le_pow_left (show k≤127 by omega) 2
  have f := Nat.pow_le_pow_left (show k-82≤45 by omega) 2
  exact ⟨scale c (by unfold t;omega) (by decide),scale c (by unfold t;omega) (by decide)⟩

theorem last_all (ev : n%2=0) (l : Last n d) :
    ((stock n (d-1)).card-1)*(width n d).log2^2 ≤
      5100 * lanes n * ((n.log2+1).log2+3) * width n d ∧
    ((stock n (d-1)).card-1)*((width n d).log2-82)^2 ≤
      3156 * lanes n * ((n.log2+1).log2+3) * width n d := by
  have lo := (first_fact l).2
  have hi : n<2^(2*(n.log2+1)) := Nat.lt_log2_self.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have a : 1≤n.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have w : width n d ≤ n := by
    have g (t : ℕ) : (t+5-d)/6≤t := by omega
    exact (g _).trans (Nat.div_le_self _ _)
  exact layer_all (first_fact l).1 (by have := bound1453 ev l;omega) (New18.upper6 ev l)
    (by omega) hi (by omega) (by have a := Lens.bits_mono w;unfold Lens.bits at a;omega) (stock_lost l)

theorem near_all (ev : n%2=0) (l : Last n d) (upper : n≤2*d^2) :
    ((stock n (d-1)).card-1)*(width n d).log2^2 ≤
      5100 * lanes n * ((d.log2+2).log2+3) * width n d ∧
    ((stock n (d-1)).card-1)*((width n d).log2-82)^2 ≤
      3156 * lanes n * ((d.log2+2).log2+3) * width n d := by
  have hi : n<2^(2*(d.log2+2)) := by
    have v : d^2 < (2^(d.log2+1))^2 :=
      (Nat.pow_lt_pow_iff_left (show 2≠0 by decide)).mpr Nat.lt_log2_self
    rw [show 2*(d.log2+2)=2+(d.log2+1)*2 by omega,pow_add,pow_mul]
    omega
  have hd := bound1453 ev l
  have q : n/d < 2*d+1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
    rw [add_mul,one_mul,mul_assoc,←pow_two]
    omega)
  have w : width n d≤d := by unfold width;omega
  exact layer_all (first_fact l).1 (by omega) (New18.upper6 ev l)
    (by have := (first_fact l).2;omega) hi (by omega)
    (by have a := Lens.bits_mono w;unfold Lens.bits at a;omega) (stock_lost l)

end Gold32
#print axioms Gold32.layer_all
#print axioms Gold32.last_all
#print axioms Gold32.near_all
