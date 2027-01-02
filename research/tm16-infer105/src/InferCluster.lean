import InferReader
import Mathlib.Data.Fintype.EquivFin
/-! Thirteen incompatible suffixes fix all but three state names. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
namespace Infer105
variable {z : Sample} {m : Machine 16} {q : Q}

def clash (z : Sample) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | d+1,i,j =>
    common z (16+i) (16+j) &&
      (conflict z (16+i) (16+j) || (!(digit z (16+i) == 8) && clash z d (i+1) (j+1)))

theorem impossible {i j d : ℕ} (h : Consistent z m q) (c : clash z d i j=true) :
    q (16+i)≠q (16+j) := by
  induction d generalizing i j with
  | zero => contradiction
  | succ d ih =>
    rw [clash,Bool.and_eq_true,Bool.or_eq_true] at c
    intro e
    rcases c.2 with g|g
    · simp only [conflict,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at g
      rcases g with g|g
      · omega
      · exact incompatible h g.1 e (by simpa only [Bool.or_eq_true] using g.2)
    · rw [Bool.and_eq_true] at g
      have v := lockstep h c.1 e
      have l : digit z (16+i) ≠ 8 := by simpa using g.1
      have f : q (16+i+1)=q (16+j+1) := by
        simp only [answer,ite_eq_right l] at v
        split at v <;> simp_all
      exact ih g.2 f

def Cluster (z : Sample) : Prop := ∀ i j : Fin 13, i≠j →
    clash z 12 (anchors z i.val) (anchors z j.val) = true

def Impossible (z : Sample) : Prop :=
  ∀ (m : Machine 16) (q : Q), Consistent z m q →
    (∀ i j, i<16 → j<16 → q i=q j → i=j) →
    (∀ s, ∃ j, j<16 ∧ s=q j) →
    (¬Classified m) →
    (∀ i, i<13 → q (16+anchors z i)=q i) → False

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

theorem extend (cluster : Cluster z) (h : Consistent z m q) :
    ∃ u : Fin 16 → Fin 16, Function.Bijective u ∧
    ∀ i : Fin 13, u i.castSucc.castSucc.castSucc = q (16+anchors z i.val) := by
  have hi : Function.Injective (fun i : Fin 13 => q (16+anchors z i.val)) := by
    intro i j g
    by_contra ne
    exact impossible h (cluster i j ne) g
  obtain ⟨v,hv,gv⟩ := extendOne (by decide) hi
  obtain ⟨w,hw,gw⟩ := extendOne (by decide) hv
  obtain ⟨u,hu,gu⟩ := extendOne (by decide) hw
  refine ⟨u,(Fintype.bijective_iff_injective_and_card u).mpr ⟨hu,rfl⟩,?_⟩
  intro i
  exact (gu i.castSucc.castSucc).trans ((gw i.castSucc).trans (gv i))

def put (u : Fin 16 → Fin 16) (q : Q) (i : ℕ) :=
  if h : i<16 then u ⟨i,h⟩ else q i

theorem infer (cluster : Cluster z) (deny : Impossible z) (h : Consistent z m q) : Classified m := by
  by_contra hole
  obtain ⟨u,bij,lab⟩ := extend cluster h
  have co : Consistent z m (put u q) := by
    intro i a
    have lo : 16≤i := (of_decide_eq_true a).1
    simp only [put, dite_eq_right (by omega : ¬i<16),dite_eq_right (by omega : ¬i+1<16)]
    exact h i a
  have inj : ∀ i j, i<16 → j<16 → put u q i=put u q j → i=j := by
    intro i j a b e
    simp only [put,dite_eq_left a,dite_eq_left b] at e
    have eq : (⟨i,a⟩ : Fin 16)=⟨j,b⟩ := bij.1 e
    exact congrArg Fin.val eq
  have surj : ∀ s, ∃ j, j<16 ∧ s=put u q j := by
    intro s
    obtain ⟨j,rfl⟩ := bij.2 s
    exact ⟨j.val,j.isLt,by simp [put]⟩
  apply deny m _ co inj surj hole
  intro i lo
  simp only [put,dite_eq_right (by omega : ¬16+anchors z i<16),dite_eq_left (by omega : i<16)]
  exact (lab ⟨i,lo⟩).symm
end Infer105
