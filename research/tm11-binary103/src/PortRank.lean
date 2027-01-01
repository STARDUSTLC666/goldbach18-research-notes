import PortTrap
/-! A lower bound with no prescribed wrap instruction or output wiring. -/
set_option autoImplicit false
namespace TM16.Port
open ZeroStart TM16.Nine
variable {σ : Type} {P : Rules σ} {q : Labels σ} {c : Code}

def idx (i : Fin 10) : Fin 11 := ⟨i.val,by omega⟩

theorem ten (h : Bare P q c) (ne : q.m ≠ q.k) :
    Function.Injective (fun i : Fin 10 => port q (ix (idx i))) := by
  intro i j hq
  have a := aliases h (idx i) (idx j) hq
  have h₁ : ∀ t, idx t ≠ 10 := by decide +kernel
  have sameIdx : idx i = idx j → i = j :=
    fun e => Fin.ext (congrArg (@Fin.val 11) e)
  change port q (ix (idx i)) = port q (ix (idx j)) at hq
  simp only [same,twin,h₁,false_or,or_false] at a
  rcases a with e | ⟨u,v|⟨v,_⟩⟩ | ⟨u,v|⟨v,_⟩⟩
  · exact sameIdx e
  · exact sameIdx (u.trans v.symm)
  · rw [u,v] at hq
    exact False.elim (ne hq)
  · exact sameIdx (v.trans u.symm)
  · rw [u,v] at hq
    exact False.elim (ne hq.symm)

theorem filled (h : Bare P q c) (s : Gate) (ns : s ≠ .entry)
    (wrap : P q.m c.w ≠ none) (out : P q.k (!c.v) ≠ none)
    (b : Bool) : P (port q s) b ≠ none := by
  have hf := forced h s b
  cases he : spec c s b with
  | some a =>
    obtain ⟨w,d,j⟩ := a
    have act : P (port q s) b = some (w,d,port q j) := by simpa [he,conforms] using hf
    simp [act]
  | none =>
    rcases openCell _ _ he with ⟨rfl,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · contradiction
    · exact wrap
    · exact out

theorem rank11 [Fintype σ] (h : Bare P q c)
    (wrap : P q.m c.w ≠ none) (out : P q.k (!c.v) ≠ none)
    (s : Gate) (l r : Bits) (ok : Clean c s l r) (n : ℕ)
    (halt : Stops (tick P) ⟨port q s,l,r⟩ n) : 11 ≤ Fintype.card σ := by
  have ne : q.m ≠ q.k := fun mk => trap h mk s l r ok n halt
  have inj := ten h ne
  have le : 10 ≤ Fintype.card σ := by simpa using Fintype.card_le_of_injective _ inj
  by_contra bad
  have sz : Fintype.card σ = 10 := by omega
  have cover := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by simp [sz]⟩).2
  obtain ⟨⟨q',l',r'⟩,_,last⟩ := halt
  obtain ⟨i,rfl⟩ := cover q'
  have noE : ∀ i, ix (idx i) ≠ .entry := by decide +kernel
  exact filled h _ (noE i) wrap out (front r') (by simpa [tick] using last)

end TM16.Port
#print axioms TM16.Port.rank11
