import AtlasProof
import Mathlib.Data.Fintype.EquivFin
/-! Distinct states at fourteen times, with two arbitrary labels left over. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
namespace TM17.Atlas
open Bound16 (anchors readBit direction writeBit)
variable {m : Machine 16} {q : Q} {k : ℕ}

def clash : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | d+1,i,j =>
    common (16+i) (16+j) &&
      (conflict (16+i) (16+j) || clash d (i+1) (j+1))

theorem impossible {i j d : ℕ} (h : Consistent m q) (c : clash d i j=true) :
    q (16+i)≠q (16+j) := by
  induction d generalizing i j with
  | zero => contradiction
  | succ d ih =>
    rw [clash,Bool.and_eq_true,Bool.or_eq_true] at c
    intro e
    obtain ⟨w,r,f⟩ := lockstep h c.1 e
    rcases c.2 with g|g
    · simp only [conflict, Bool.or_eq_true, decide_eq_true_eq,Bool.and_eq_true] at g
      rcases g with g|g
      · omega
      · simp [w,r] at g
    · exact ih g f

theorem cluster : ∀ i j : Fin 14, i≠j →
    clash 5 (anchors i.val) (anchors j.val) = true := by decide +kernel
theorem extendOne {n : ℕ} (hn : n<16) {f : Fin n → Fin 16} (h : Function.Injective f) :
    ∃ u : Fin (n+1) → Fin 16, Function.Injective u ∧ ∀ i : Fin n, u i.castSucc=f i := by
  have out : ∃ z, ∀ i, z≠f i := by
    by_contra! bad
    have g : Function.Surjective f := by
      intro z
      obtain ⟨i,e⟩ := bad z
      exact ⟨i,e.symm⟩
    have t := Fintype.card_le_of_surjective f g
    simp at t
    omega
  obtain ⟨z,miss⟩ := out
  let u := fun i : Fin (n+1) => if a : i.val<n then f ⟨i,a⟩ else z
  refine ⟨u,?_,?_⟩
  · intro i j eq
    unfold u at eq
    split_ifs at eq
    · exact Fin.ext (congrArg (fun z : Fin n => z.val) (h eq))
    · exact (miss _ eq.symm).elim
    · exact (miss _ eq).elim
    · exact Fin.ext (by omega)
  intro i
  simp [u]

theorem extend (h : Consistent m q) :
    ∃ u : Fin 16 → Fin 16, Function.Bijective u ∧
    ∀ i : Fin 14, u i.castSucc.castSucc = q (16+anchors i.val) := by
  have hi : Function.Injective (fun i : Fin 14 => q (16+anchors i.val)) := by
    intro i j g
    by_contra ne
    exact impossible h (cluster i j ne) g
  obtain ⟨v,hv,gv⟩ := extendOne (by decide) hi
  obtain ⟨u,hu,gu⟩ := extendOne (by decide) hv
  refine ⟨u,(Fintype.bijective_iff_injective_and_card u).mpr ⟨hu,rfl⟩,?_⟩
  intro i
  exact (gu i.castSucc).trans (gv i)

def put (u : Fin 16 → Fin 16) (q : Q) (i : ℕ) :=
  if h : i<16 then u ⟨i,h⟩ else q i

theorem classifyWord (h : Consistent m q) (missing : ∃ s b, act m s b=none) :
    ∃ (u : Fin 16 → Fin 16) (b : Fin 48), Function.Bijective u ∧
      Fits (put u q) b.val 194 := by
  obtain ⟨u,bij,lab⟩ := extend h
  by_contra bad
  have exc : ∀ b, b<48 → ¬Fits (put u q) b 194 :=
    fun b hb a => bad ⟨u,⟨b,hb⟩,bij,a⟩
  have co : Consistent m (put u q) := by
    intro i lo hi
    simp only [put, dite_eq_right (by omega : ¬i<16),dite_eq_right (by omega : ¬i+1<16)]
    exact h _ lo hi
  have inj : ∀ i j, i<16 → j<16 → put u q i=put u q j → i=j := by
    intro i j a b e
    simp only [put,dite_eq_left a,dite_eq_left b] at e
    have eq : (⟨i,a⟩ : Fin 16)=⟨j,b⟩ := bij.1 e
    exact congrArg Fin.val eq
  have surj : ∀ s, ∃ j, j<16 ∧ s=put u q j := by
    intro s
    obtain ⟨j,rfl⟩ := bij.2 s
    exact ⟨j.val,j.isLt,by simp [put]⟩
  let p : Counter := ⟨m,put u q,co,inj,surj,missing,exc⟩
  apply exhausted p
  constructor
  intro i lo
  change put u q (16+anchors i)=put u q i
  simp only [put,dite_eq_right (by omega : ¬16+anchors i<16),dite_eq_left (by omega : i<16)]
  exact (lab ⟨i,lo⟩).symm
end TM17.Atlas
#print axioms TM17.Atlas.classifyWord
