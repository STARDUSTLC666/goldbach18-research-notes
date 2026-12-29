import OrbitResult
/-! Any repeated full configuration is one of two explicit outputs.
The length of the run of ones determines the least counterexample
on the selected track. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace TM17.Orbit17
variable {s : Bool} {u a t n k : ℕ}

def phase (n : ℕ) (b : Bool) : Config 17 :=
  if b then view (R 12 [] (false::false::false::one (n+4) [false,false]))
  else view (endFrame n [])

theorem changes (n : ℕ) (b : Bool) :
    step machine (phase n b)=some (phase n (!b)) := by
  cases b
  · exact iterate_sound (show Go machine 1 (endFrame n [])
      (R 12 [] (false::false::false::one (n+4) [false,false])) from rfl)
  exact iterate_sound (show Go machine 1
    (R 12 [] (false::false::false::one (n+4) [false,false]))
    (endFrame n []) from rfl)

theorem distinct (n : ℕ) (b : Bool) : phase n b ≠ phase n (!b) := by
  intro h
  have a := congrArg Prod.fst h
  cases b
  · exact (show (1:Fin 17)≠12 by decide) a
  exact (show (12:Fin 17)≠1 by decide) a

theorem future (out : report s n t) (h : t≤a) :
    ∃ b, run machine (initial s) a=some (phase n b) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  induction i with
  | zero => exact ⟨false,out⟩
  | succ i ih =>
    obtain ⟨b,g⟩ := ih (by omega)
    refine ⟨!b,?_⟩
    rw [←Nat.add_assoc,run_add,g]
    exact changes n b

theorem recur (rep : repeats (initial s) a u) (j : ℕ) :
    run machine (initial s) (a+j*(u-a))=run machine (initial s) a := by
  induction j with
  | zero => rw [Nat.zero_mul,Nat.add_zero]
  | succ j ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,run_add,ih,←run_add]
    rw [show a+(u-a)=u by have := rep.1;omega]
    exact rep.2.symm

theorem terminal (rep : repeats (initial s) a u) :
    ∃ k b, First s k ∧ Bad (rowAt s k) ∧ rowAt s k+5≤a ∧
       run machine (initial s) a=some (phase (rowAt s k) b) := by
  obtain ⟨i,f,bad,_,t,out⟩ := timed rep
  have large : t ≤ a+t*(u-a) :=
    (Nat.le_mul_of_pos_right _ (show 0<u-a by have := rep.1;omega)).trans (Nat.le_add_left _ _)
  obtain ⟨b,g⟩ := future out large
  rw [recur rep t] at g
  have mark : ∃ x, rowAt s i+5≤x ∧ (phase (rowAt s i) b).2 (↑x)=true := by
    cases b
    · exact ⟨_,le_rfl,eastMark _⟩
    exact ⟨rowAt s i+6,by omega,eastMark (rowAt s i)⟩
  obtain ⟨x,big,one⟩ := mark
  refine ⟨i,b,f,bad,?_,g⟩
  by_contra! small
  rw [(startEast s).support g x (by omega)] at one
  contradiction

theorem exactPeriod (rep : repeats (initial s) a u) (d : ℕ) :
    run machine (initial s) a=run machine (initial s) (a+d) ↔ 2∣d := by
  obtain ⟨i,b,_,_,_,g⟩ := terminal rep
  have advance (j : ℕ) : run machine (initial s) (a+2*j)=some (phase (rowAt s i) b) := by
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
      let start : ℤ := if b then 3 else 2
      start≤i ∧ i<start+(n:ℤ)+4 := by
  cases i with
  | negSucc j => cases b <;> cases j <;>
      exact iff_of_false (by change false=true → False;decide) (by first | (simp;done) | (simp;omega))
  | ofNat j =>
    match j with
    | 0 | 1 => cases b <;> exact iff_of_false (by change false=true → False;decide) (by simp)
    | 2 =>
      cases b
      · change (one (n+4) [false,false])[0]?.getD false=true ↔ _
        rw [read_rep]
        simp
        omega
      exact iff_of_false (by change false=true → False;decide) (by simp)
    | j+3 =>
      have tail (k : ℕ) : (one (n+4) [false,false])[k]?.getD false=true ↔ k<n+4 := by
        rw [read_rep,allZero_cons (allZero_cons allZero_nil)]
        simp
      cases b
      · change (one (n+4) [false,false])[j+1]?.getD false=true ↔ _
        rw [tail]
        simp
        omega
      change (one (n+4) [false,false])[j]?.getD false=true ↔ _
      rw [tail]
      simp
      omega

end TM17.Orbit17
#print axioms TM17.Orbit17.terminal
#print axioms TM17.Orbit17.exactPeriod
#print axioms TM17.Orbit17.decode
