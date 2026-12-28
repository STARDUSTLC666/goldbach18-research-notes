import Limit68
/-! Actual blank-tape schedule of the mod-six relaxation. Each even
stage succeeds at second argument 2, 3 or 5. The stage with total 28
visits C(25,3) and necessarily performs the wrong arithmetic update. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace TM17.Wheel

def duration (p : ℕ) : ℕ :=
  if p=2 then 21 else if passes (p-1) then 4*(p+2)+20 else 8*(p+2)+34

def clock : ℕ → ℕ
  | 0 => 17
  | n+1 => clock n + duration (2*n+2)

variable (v : Bool) {p n : ℕ}

theorem duration_pos (p : ℕ) : 0<duration p := by
  unfold duration
  split
  · decide
  split <;> omega

theorem stage (hp : 2≤p) (even : p%2=0) :
    run (table v) (C p 2) (duration p)=some (C (p+2) 2) := by
  by_cases small : p=2
  · subst p
    exact allPrimes v Nat.prime_two Nat.prime_two
  have ge : 4≤p := by omega
  have a := leftDrop v hp 2 (by unfold passes;omega)
  unfold duration
  rw [ite_eq_right small]
  by_cases next : passes (p-1)
  · have b := promote v (by omega : 2≤p-1) (by decide : 2≤3) next (by decide)
    rw [show p-1+3=p+2 by omega] at b
    rw [ite_eq_left next,show 4*(p+2)+20=2*(p+2)+7+(2*(p+2)+13) by omega]
    exact append a b
  · have facts : 10≤p ∧ p%6=4 := by unfold passes at next;omega
    have b := leftDrop v (by omega : 2≤p-1) 3 next
    have c := leftDrop v (by omega : 2≤p-2) 4 (by unfold passes;omega)
    have d := promote v (by omega : 2≤p-3) (by decide : 2≤5) (by unfold passes;omega) (by decide)
    rw [show p-1+3=p+2 by omega,show p-1-1=p-2 by omega] at b
    rw [show p-2+4=p+2 by omega,show p-2-1=p-3 by omega] at c
    rw [show p-3+5=p+2 by omega] at d
    rw [ite_eq_right next,
      show 8*(p+2)+34=2*(p+2)+7+(2*(p+2)+7)+(2*(p+2)+7)+(2*(p+2)+13) by omega]
    exact append (append (append a b) c) d

theorem scheduled (n : ℕ) :
    run (table v) (blank 0) (clock n)=some (C (2*n+2) 2) := by
  induction n with
  | zero => exact boot v
  | succ n ih =>
    rw [clock,show 2*(n+1)+2=2*n+2+2 by omega]
    exact append ih (stage v (by omega) (by omega))

theorem clock_lt (n : ℕ) : n < clock n := by
  induction n with
  | zero => exact (by decide : 0<17)
  | succ n ih =>
    rw [clock]
    have := duration_pos (2*n+2)
    omega

theorem forever (n : ℕ) : ∃ y, run (table v) (blank 0) n=some y := by
  have path := scheduled v n
  rw [←Nat.add_sub_of_le (clock_lt n).le,run_add] at path
  obtain ⟨y,e,_⟩ := Option.bind_eq_some_iff.mp path
  exact ⟨y,e⟩

theorem nonrepeating (i j : ℕ) (lt : i<j) :
    run (table v) (blank 0) i ≠ run (table v) (blank 0) j := by
  intro eq
  have path := scheduled v i
  have upper := clock_lt i
  have repeatAt := congrArg (fun c : Option (Config 17) =>
    c.bind (fun x => run (table v) x (clock i-i))) eq
  change (run (table v) (blank 0) i).bind _ = (run (table v) (blank 0) j).bind _ at repeatAt
  rw [←run_add,←run_add,Nat.add_sub_of_le upper.le,path,
    show j+(clock i-i)=clock i+(j-i) by omega, run_add,path] at repeatAt
  exact aperiodic v (by omega : 1≤2*i+2) (by decide : 2≤2)
    ⟨j-i,by omega,repeatAt.symm⟩

theorem onBlank (hp : 3≤p) (odd : p%2=1) :
    ∃ t, run (table v) (blank 0) t=some (C p 3) := by
  obtain ⟨n,e⟩ : ∃ n,p+1=2*n+2 := ⟨(p-1)/2,by omega⟩
  have path := scheduled v n
  rw [←e] at path
  have d := leftDrop v (by omega : 2≤p+1) 2 (by unfold passes;omega)
  exact ⟨_,append path d⟩

theorem wrongOnBlank : run (table v) (blank 0) 1283=some (C 25 3) ∧
    run (table v) (blank 0) 1352=some (C 28 2) ∧
    ¬reaches (table v) (C 25 3) (C 24 4) := by
  have a := scheduled v 12
  rw [show clock 12=1220 by decide +kernel] at a
  have b := append a (leftDrop v (by decide : 2≤26) 2 (by decide))
  rw [show 1220+(2*(26+2)+7)=1283 by decide] at b
  have c := append b (promote v (by decide : 2≤25) (by decide : 2≤3) (by decide) (by decide))
  rw [show 1283+(2*(25+3)+13)=1352 by decide] at c
  exact ⟨b,c,
    fun h => (decline v (by decide : 2≤25) (by decide : 2≤3)).mp h (by decide)⟩

/-- An infinite progression of genuine false positives reached on the
blank orbit. Each left input is a multiple of five greater than five. -/
theorem recurringErrors (m : ℕ) :
    let p := 30*m+25
    ¬p.Prime ∧ (∃ t,run (table v) (blank 0) t=some (C p 3)) ∧
    reaches (table v) (C p 3) (C (p+3) 2) ∧
    ¬reaches (table v) (C p 3) (C (p-1) 4) := by
  let p := 30*m+25
  have hp : 25≤p := by unfold p;omega
  have f : passes p := by unfold passes p;omega
  have a : ¬p.Prime := by
    intro h
    apply (Nat.prime_def_lt'.mp h).2 5 (by decide) (by omega)
    exact ⟨6*m+5,by unfold p;omega⟩
  exact ⟨a,onBlank v (p:=p) (by omega) (by unfold p;omega),
    ⟨_,by omega,promote v (by omega : 2≤p) (by decide : 2≤3) f (by decide)⟩,
    fun h => (decline v (by omega : 2≤p) (by decide : 2≤3)).mp h ⟨f,by decide⟩⟩

end TM17.Wheel
#print axioms TM17.Wheel.stage
#print axioms TM17.Wheel.scheduled
#print axioms TM17.Wheel.forever
#print axioms TM17.Wheel.nonrepeating
#print axioms TM17.Wheel.wrongOnBlank
#print axioms TM17.Wheel.recurringErrors
