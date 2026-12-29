import NextResult
/-! Any repeated full configuration is one of two explicit outputs.
The length of the run of ones determines the least counterexample
on the selected track. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace TM17.Next
variable {s : Track} {u a t n k : ℕ}

def phase (n : ℕ) (b : Bool) : Config 17 :=
  if b then view (R 1 [false,true,false,false] (false::one n [false,false]))
  else view (endFrame n [])

theorem changes (n : ℕ) (b : Bool) :
    step machine (phase n b)=some (phase n (!b)) := by
  cases b
  · exact iterate_sound (show Go machine 1 (endFrame n [])
      (R 1 [false,true,false,false] (false::one n [false,false])) from rfl)
  exact iterate_sound (show Go machine 1
    (R 1 [false,true,false,false] (false::one n [false,false]))
    (endFrame n []) from rfl)

theorem distinct (n : ℕ) (b : Bool) : phase n b ≠ phase n (!b) := by
  intro h
  have a := congrArg Prod.fst h
  cases b
  · exact (show (12:Fin 17)≠1 by decide) a
  exact (show (1:Fin 17)≠12 by decide) a

theorem future (out : report s n t) (h : t≤a) :
    ∃ b, run machine s.init a=some (phase n b) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  induction i with
  | zero => exact ⟨false,out⟩
  | succ i ih =>
    obtain ⟨b,g⟩ := ih (by omega)
    refine ⟨!b,?_⟩
    rw [←Nat.add_assoc,run_add,g]
    exact changes n b

theorem recur (rep : repeats s.init a u) (j : ℕ) :
    run machine s.init (a+j*(u-a))=run machine s.init a := by
  induction j with
  | zero => rw [Nat.zero_mul,Nat.add_zero]
  | succ j ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,run_add,ih,←run_add]
    rw [show a+(u-a)=u by have := rep.1;omega]
    exact rep.2.symm

theorem terminal (rep : repeats s.init a u) :
    ∃ k b, First s k ∧ Bad (rowAt s k) ∧ rowAt s k≤a ∧
       run machine s.init a=some (phase (rowAt s k) b) := by
  obtain ⟨i,f,bad,_,t,out⟩ := timed rep
  have large : t ≤ a+t*(u-a) :=
    (Nat.le_mul_of_pos_right _ (show 0<u-a by have := rep.1;omega)).trans (Nat.le_add_left _ _)
  obtain ⟨b,g⟩ := future out large
  rw [recur rep t] at g
  have mark : ∃ x, rowAt s i≤x ∧ (phase (rowAt s i) b).2 (↑x)=true := by
    have pos : 1≤rowAt s i := by have := s.large.1; unfold rowAt;omega
    cases b
    · exact ⟨rowAt s i+1,by omega,eastMark _ pos⟩
    refine ⟨rowAt s i,le_rfl,?_⟩
    generalize rowAt s i=n at pos ⊢
    obtain ⟨j,rfl⟩ : ∃ j,n=j+1 := ⟨n-1,by omega⟩
    change (one (j+1) [false,false])[j]?.getD false=true
    exact (read_rep _ _ _ _).mpr (.inl ⟨by omega,rfl⟩)
  obtain ⟨x,big,one⟩ := mark
  refine ⟨i,b,f,bad,?_,g⟩
  by_contra! small
  rw [(startEast s).support g x (by omega)] at one
  contradiction

theorem exactPeriod (rep : repeats s.init a u) (d : ℕ) :
    run machine s.init a=run machine s.init (a+d) ↔ 2∣d := by
  obtain ⟨i,b,_,_,_,g⟩ := terminal rep
  have advance (j : ℕ) : run machine s.init (a+2*j)=some (phase (rowAt s i) b) := by
    induction j with
    | zero => exact g
    | succ j ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,run_add,ih,Option.bind_some]
      have h : run machine (phase (rowAt s i) b) 1=some (phase (rowAt s i) (!b)) :=
        changes _ _
      rw [show 2=1+1 by rfl,run_add,h,Option.bind_some]
      have e := changes (rowAt s i) (!b)
      rw [Bool.not_not] at e
      exact e
  constructor
  · intro eq
    by_contra odd
    rw [show d=2*(d/2)+1 by omega,←Nat.add_assoc,run_add,advance,g,Option.bind_some] at eq
    have h : run machine (phase (rowAt s i) b) 1=some (phase (rowAt s i) (!b)) :=
      changes _ _
    rw [h] at eq
    exact distinct _ _ (Option.some.inj eq)
  rintro ⟨j,rfl⟩
  exact g.trans (advance j).symm

theorem decode (n : ℕ) (b : Bool) (i : ℤ) :
    (phase n b).2 i=true ↔
      let start : ℤ := if b then 1 else 2
      i=start-3 ∨ (start≤i ∧ i<start+(n:ℤ)) := by
  have tail (k : ℕ) : (one n [false,false])[k]?.getD false=true ↔ k<n := by
    rw [read_rep,allZero_cons (allZero_cons allZero_nil)]
    simp
  cases i with
  | negSucc j =>
    match j with
    | 0 | 1 => cases b <;> simp [phase,view,endFrame,R] <;> rfl
    | j+2 =>
      cases b
      · change (zero 2 [])[j+1]?.getD false=true ↔ _
        rw [allZero_zero 2 allZero_nil (j+1)]
        simp
        omega
      change (zero 2 [])[j]?.getD false=true ↔ _
      rw [allZero_zero 2 allZero_nil j]
      simp
      omega
  | ofNat j =>
    match j with
    | 0 => cases b <;> exact iff_of_false (by change false=true → False;decide) (by simp)
    | 1 =>
      cases b
      · exact iff_of_false (by change false=true → False;decide) (by simp)
      change (one n [false,false])[0]?.getD false=true ↔ _
      rw [tail]
      simp;omega
    | j+2 =>
      cases b
      · change (one n [false,false])[j]?.getD false=true ↔ _
        rw [tail]
        simp
        omega
      change (one n [false,false])[j+1]?.getD false=true ↔ _
      rw [tail]
      simp
      omega

end TM17.Next
#print axioms TM17.Next.terminal
#print axioms TM17.Next.exactPeriod
#print axioms TM17.Next.decode
