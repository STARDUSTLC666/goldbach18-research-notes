import Direction106
import Fresh106
/-! A sweep needs at least 456 distinct marked cells even if every
unobserved write is chosen favourably. The estimate is independent of
the initial content outside the visited region. -/
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace R106
def Many (x : ℤ → Bool) (n : ℕ) :=
  ∃ f : Fin n → ℤ, Function.Injective f ∧ ∀ i, x (f i)=true

def Fresh (u : Log) (i : ℕ) := ∀ j, j<i → u.pos i≠u.pos j
theorem untouched {u : Log} {i : ℕ} (l : i≤1433) (fresh : Fresh u i) :
    u.tape 0 (u.pos i)=(u.color (state i) ^^ (edge i%2==1)) := by
  have a (j : ℕ) (h : j≤i) : u.tape j (u.pos i)=u.tape 0 (u.pos i) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [u.update _ (by omega),ite_eq_right (fresh j (by omega)),ih (by omega)]
  exact (a i le_rfl).symm.trans (u.seen i l)

theorem before (i j : ℕ) (hi : i≤1433) (hj : j<i) : height j≤peak i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have a := (climb ⟨i,by omega⟩).2
    change height i ≤ peak (i+1) ∧ peak i ≤ peak (i+1) at a
    by_cases e : j=i
    · exact e.symm ▸ a.1
    exact Nat.le_trans (ih (by omega) (by omega)) a.2

variable {u : Log}
def Sweep (u : Log) := Agrees u common common ∨ Agrees u common 0

theorem bound (h : Sweep u) (j i : ℕ) (ji : j≤i) (lim : i≤1433) :
    (height i : ℤ) - height j ≤ (if u.dir 0 then u.pos i-u.pos j else u.pos j-u.pos i) := by
  induction i with
  | zero => have : j=0 := by omega
            subst j;simp
  | succ i ih =>
    by_cases e : j=i+1
    · subst j;simp
    have a := ih (by omega) (by omega)
    have b : (height (i+1) : ℤ)=height i + sign (bit common (edge i)) := (climb ⟨i,by omega⟩).1
    rw [b,u.step i (by omega)]
    have c : bit common 0=true := by decide
    cases x : bit common (edge i) with
    | false =>
      cases u.dir (edge i) <;> simp only [sign, Bool.false_eq_true,ite_true,ite_false] <;>
        split_ifs at a ⊢ <;> omega
    | true =>
      rcases h with h|h
      · have p := h _ (small i) x
        have y := (h 0 (by decide) c).trans c
        rw [x] at p
        simp only [y,ite_true] at a
        simp only [y,ite_true,p,sign];omega
      · have p : u.dir (edge i)=false := (h _ (small i) x).trans (by simp [bit])
        have y : u.dir 0=false := (h 0 (by decide) c).trans (by decide)
        rw [y,ite_eq_right (by decide : false≠true)] at a
        simp only [y, Bool.false_eq_true, ite_false,p,sign,ite_true];omega

theorem record (h : Sweep u) {i : ℕ} (l : i≤1433) (p : peak i < height i) : Fresh u i := by
  intro j t e
  have a := bound h j i (by omega) l
  rw [e] at a
  have := before i j l t
  simp at a
  omega

theorem distinct {i j : ℕ} (a : Fresh u i) (b : Fresh u j) (e : u.pos i=u.pos j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (b i h e.symm).elim
  · exact h
  · exact (a j h e).elim

theorem cost (h : Sweep u) : Many (u.tape 0) 456 := by
  have pair (j : Fin 456) :
      ∃ i, rank i=j.val ∧ Fresh u i ∧ u.tape 0 (u.pos i)=true := by
    obtain ⟨a,b,c,d,e,p,q,f,g⟩ := paired j
    have r := record h a c
    have s := record h b d
    cases x : u.color (state (low j.val))
    · refine ⟨_,g,s,?_⟩
      rw [untouched b s,←e,x,q];rfl
    · refine ⟨_,f,r,?_⟩
      rw [untouched a r,x,p];rfl
  choose i hi using pair
  refine ⟨fun j => u.pos (i j),?_,fun j => (hi j).2.2⟩
  intro a b e
  have t := distinct (hi a).2.1 (hi b).2.1 e
  exact Fin.ext ((hi a).1.symm.trans ((congrArg rank t).trans (hi b).1))

theorem sparse (u : Log) (few : ¬Many (u.tape 0) 456) :
    Agrees u full right ∨ Agrees u full left := by
  rcases directions u with h|h|h
  · exact .inl h
  · exact .inr h
  exact (few (cost h)).elim
end R106
#print axioms R106.sparse
