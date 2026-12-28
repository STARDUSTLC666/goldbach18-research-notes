import Thin70

/-! Uniform sparsity for genuine prime splits using a bounded summand.
The rows are numbered from zero, so that row n has even sum 2n+4. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Uniform
open Finset
open scoped Classical

def Small (B n : ℕ) : Prop :=
  ∃ p q : ℕ, p+q=2*n+4 ∧ p.Prime ∧ q.Prime ∧ min p q≤B

/-- Upper Banach density zero in a form using just natural numbers. -/
def Sparse (P : ℕ → Prop) : Prop :=
  ∀ k : ℕ, ∃ T : ℕ, ∀ x N : ℕ, T ≤ N →
    k * ((Ico x (x+N)).filter P).card < N

theorem Sparse.mono {P Q : ℕ → Prop} (h : Sparse Q) (sub : ∀ n, P n → Q n) : Sparse P := by
  intro k
  obtain ⟨T,ht⟩ := h k
  refine ⟨T,fun x N le => lt_of_le_of_lt (Nat.mul_le_mul_left k (card_le_card ?_)) (ht x N le)⟩
  exact fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1,sub n (mem_filter.mp hn).2⟩

theorem countSmall (B x N : ℕ) {a : ℕ} (ha : 0<a) :
    ((Ico x (x+N)).filter (Small B)).card ≤
    (B+1) * (a+1 + a.totient * ((2*N+B)/a+1)) := by
  let y := 2*x+4-B
  let P := (Ico y (y+(2*N+B))).filter Nat.Prime
  let D := range (B+1) ×ˢ P
  let S := (Ico x (x+N)).filter (Small B)
  have sub : S ⊆ D.image (fun z : ℕ × ℕ => (z.1+z.2-4)/2) := by
    intro n hn
    obtain ⟨h,p,q,eq,hp,hq,le⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ico.mp h
    have big : (max p q).Prime := by rcases max_choice p q with e|e <;> simp [e,hp,hq]
    have mem : max p q ∈ P := by
      apply mem_filter.mpr
      refine ⟨mem_Ico.mpr ?_,big⟩
      unfold y
      omega
    refine mem_image.mpr ⟨(min p q,max p q),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le le),mem⟩,?_⟩
    dsimp
    omega
  apply (le_trans (card_le_card sub) card_image_le).trans
  rw [show D=range (B+1) ×ˢ P from rfl,card_product,card_range]
  exact Nat.mul_le_mul_left _ (primeWindow ha _ _)

theorem boundedSparse (B : ℕ) : Sparse (Small B) := by
  intro k
  let m := k*(B+1)
  obtain ⟨a,pos,small⟩ := smallModulus (4*m)
  refine ⟨B + 4*m*(a+1+a.totient) + 1,?_⟩
  intro x N big
  have d := (Nat.mul_le_mul_right ((2*N+B)/a) small).trans (Nat.mul_div_le _ _)
  have est :
      4*(k*((Ico x (x+N)).filter (Small B)).card) ≤
        4*m*(a+1+a.totient) + 4*m*a.totient*((2*N+B)/a) := by
    refine (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left k (countSmall B x N pos))).trans_eq ?_
    unfold m
    ring
  omega

end TM17.Uniform
#print axioms TM17.Uniform.Sparse.mono
#print axioms TM17.Uniform.countSmall
#print axioms TM17.Uniform.boundedSparse
