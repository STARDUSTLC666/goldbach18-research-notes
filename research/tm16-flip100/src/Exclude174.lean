import Unfold174
import Mathlib.Data.Fintype.EquivFin
/-! Distinct states at fourteen times, with three arbitrary labels left over. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
namespace FlipBound
variable {m : Machine 17} {q : Q} {k : ℕ}

def clash : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | d+1,i,j =>
    common (17+i) (17+j) &&
      (conflict (17+i) (17+j) || clash d (i+1) (j+1))

theorem impossible {i j d : ℕ} (h : Consistent m q) (c : clash d i j=true) :
    q (17+i)≠q (17+j) := by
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
    clash 12 (anchors i.val) (anchors j.val) = true := by decide +kernel
theorem extendOne {n : ℕ} (hn : n<17) {f : Fin n → Fin 17} (h : Function.Injective f) :
    ∃ u : Fin (n+1) → Fin 17, Function.Injective u ∧ ∀ i : Fin n, u i.castSucc=f i := by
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
    ∃ u : Fin 17 → Fin 17, Function.Bijective u ∧
    ∀ i : Fin 14, u i.castSucc.castSucc.castSucc = q (17+anchors i.val) := by
  have hi : Function.Injective (fun i : Fin 14 => q (17+anchors i.val)) := by
    intro i j g
    by_contra ne
    exact impossible h (cluster i j ne) g
  obtain ⟨z,hz,gz⟩ := extendOne (by decide) hi
  obtain ⟨v,hv,gv⟩ := extendOne (by decide) hz
  obtain ⟨u,hu,gu⟩ := extendOne (by decide) hv
  refine ⟨u,(Fintype.bijective_iff_injective_and_card u).mpr ⟨hu,rfl⟩,?_⟩
  intro i
  exact (gu i.castSucc.castSucc).trans ((gv i.castSucc).trans (gz i))

def put (u : Fin 17 → Fin 17) (q : Q) (i : ℕ) :=
  if h : i<17 then u ⟨i,h⟩ else q i

theorem exclude (h : Consistent m q) (missing : ∃ s b, act m s b=none) : False := by
  obtain ⟨u,bij,lab⟩ := extend h
  have co : Consistent m (put u q) := by
    intro i lo hi
    simp only [put, dite_eq_right (by omega : ¬i<17),dite_eq_right (by omega : ¬i+1<17)]
    exact h _ lo hi
  have inj : ∀ i j, i<17 → j<17 → put u q i=put u q j → i=j := by
    intro i j a b e
    simp only [put,dite_eq_left a,dite_eq_left b] at e
    have eq : (⟨i,a⟩ : Fin 17)=⟨j,b⟩ := bij.1 e
    exact congrArg Fin.val eq
  have surj : ∀ s, ∃ j, j<17 ∧ s=put u q j := by
    intro s
    obtain ⟨j,rfl⟩ := bij.2 s
    exact ⟨j.val,j.isLt,by simp [put]⟩
  let p : Counter := ⟨m,put u q,co,inj,surj,missing⟩
  apply noExtension p
  constructor
  intro i lo
  change put u q (17+anchors i)=put u q i
  simp only [put,dite_eq_right (by omega : ¬17+anchors i<17),dite_eq_left (by omega : i<17)]
  exact (lab ⟨i,lo⟩).symm
end FlipBound
#print axioms FlipBound.exclude
