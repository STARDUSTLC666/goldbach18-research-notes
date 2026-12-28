import FoldData
/-! The observations are only the write bit and movement direction.
The input bits used in the identifiability proof follow automatically. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Fold.Data
variable {k : ℕ} {M : Machine k} {s : Fin k} {i : ℕ}

def memory (i : ℕ) : ℤ → Bool
  | .negSucc j => (L i).testBit j
  | .ofNat j => (R i).testBit j

theorem initial : memory 0=(fun _ => false) := by
  have x : L 0=0 := by decide +kernel
  have y : R 0=0 := by decide +kernel
  funext z
  cases z <;> simp [memory,x,y]

theorem checked (u : i<1541) :
    act program (q i) (rd i)=some (wr i,rt i,q (i+1)) ∧ cellsCheck i=true := by
  obtain ⟨h,g⟩ := Bool.and_eq_true_iff.mp (verified ⟨i,u⟩)
  exact ⟨of_decide_eq_true h,g⟩

theorem input (u : i<1541) : memory i 0=rd i :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (checked u).2).1

theorem withStep (u : i<1541) (s v : Fin k)
    (h : act M s (rd i)=some (wr i,rt i,v)) :
    step M (s,memory i)=some (v,memory (i+1)) := by
  rw [←input u] at h
  apply Option.map_eq_some_iff.mpr
  refine ⟨_,h,?_⟩
  refine Prod.ext rfl ?_
  funext z
  change (if z+(if rt i then (1:ℤ) else -1)=0 then wr i
    else memory i (z+(if rt i then (1:ℤ) else -1)))=memory (i+1) z
  have ok := (Bool.and_eq_true_iff.mp (checked u).2).2
  cases d : rt i with
  | false =>
    rw [d] at ok
    have eq : L (i+1)=L i/2 ∧ R (i+1)=Nat.bit ((L i).testBit 0) (Nat.bit (wr i) (R i/2)) :=
      of_decide_eq_true ok
    cases z with
    | negSucc j =>
      change (L i).testBit (j+1)=(L (i+1)).testBit j
      rw [eq.1,Nat.testBit_div_two]
    | ofNat j =>
      cases j with
      | zero =>
        change (L i).testBit 0=(R (i+1)).testBit 0
        rw [eq.2,Nat.testBit_bit_zero]
      | succ j =>
        simp only [Bool.false_eq_true,ite_false]
        rw [show Int.ofNat (j+1)+(-1)=Int.ofNat j by change ((j+1:ℕ):ℤ)+(-1)=(j:ℤ);omega]
        cases j with
        | zero =>
          change wr i=(R (i+1)).testBit 1
          rw [eq.2,Nat.testBit_succ,Nat.bit_div_two,Nat.testBit_bit_zero]
        | succ j =>
          change (R i).testBit (j+1)=(R (i+1)).testBit (j+1+1)
          rw [eq.2,Nat.testBit_succ _ (j+1),Nat.bit_div_two,Nat.testBit_succ _ j,
            Nat.testBit_succ _ j,Nat.bit_div_two]
  | true =>
    rw [d] at ok
    have eq : L (i+1)=Nat.bit (wr i) (L i) ∧ R (i+1)=R i/2 := of_decide_eq_true ok
    cases z with
    | ofNat j =>
      simp only [ite_true]
      change (R i).testBit (j+1)=(R (i+1)).testBit j
      rw [eq.2,Nat.testBit_div_two]
    | negSucc j =>
      cases j with
      | zero =>
        change wr i=(L (i+1)).testBit 0
        rw [eq.1,Nat.testBit_bit_zero]
      | succ j =>
        simp only [ite_true]
        rw [show Int.negSucc (j+1)+1=Int.negSucc j by omega]
        change (L i).testBit j=(L (i+1)).testBit (j+1)
        rw [eq.1,Nat.testBit_succ,Nat.bit_div_two]

def Records (M : Machine k) (s : Fin k) : Prop :=
  ∀ t : ℕ, t<1541 → ∃ x v, run M (blank s) t=some x ∧
    act M x.1 (x.2 0)=some (wr t,rt t,v)

def Plays (M : Machine k) (f : ℕ → Fin k) : Prop :=
  ∀ i, i<1541 → act M (f i) (rd i)=some (wr i,rt i,f (i+1))

theorem follows {f : ℕ → Fin k} (p : Plays M f) (first : f 0=s) (u : i≤1541) :
    run M (blank s) i=some (f i,memory i) := by
  induction i with
  | zero => rw [initial,first]; rfl
  | succ i ih =>
    change (run M (blank s) i).bind (step M)=_
    rw [ih (by omega),Option.bind_some]
    exact withStep u _ _ (p i u)

theorem exampleTrace : Records program 0 := by
  have plays : Plays program q := fun _ u => (checked u).1
  intro t h
  exact ⟨_,_,follows plays (by decide +kernel : q 0=0) (by omega),by
    change act program (q t) (memory t 0)=_
    rw [input h]
    exact plays t h⟩

theorem recover (h : Records M s) : ∃ f, f 0=s ∧ Plays M f := by
  let f := fun i => ((run M (blank s) i).map Prod.fst).getD s
  have tr (t : ℕ) (u : t≤1541) :
      run M (blank s) t=some (f t,memory t) := by
    induction t with
    | zero => rw [initial]; rfl
    | succ i ih =>
      obtain ⟨x,v,path,g⟩ := h i u
      rw [ih (by omega)] at path
      obtain rfl := Option.some.inj path
      change act M (f i) (memory i 0)=_ at g
      rw [input u] at g
      have a : run M (blank s) (i+1)=some (v,memory (i+1)) := by
        change (run M (blank s) i).bind (step M)=_
        rw [ih (by omega),Option.bind_some]
        exact withStep u _ _ g
      have e : f (i+1)=v := by unfold f; rw [a];rfl
      rwa [e]
  refine ⟨f,rfl,fun i u => ?_⟩
  obtain ⟨x,v,path,g⟩ := h i u
  rw [tr _ (by omega)] at path
  obtain rfl := Option.some.inj path
  change act M (f i) (memory i 0)=_ at g
  rw [input u] at g
  have a := tr (i+1) u
  change (run M (blank s) i).bind (step M)=_ at a
  rw [tr i (by omega),Option.bind_some,withStep u _ _ g] at a
  rw [← show v=f (i+1) from congrArg Prod.fst (Option.some.inj a)]
  exact g

end TM17.Fold.Data
#print axioms TM17.Fold.Data.exampleTrace
#print axioms TM17.Fold.Data.recover

