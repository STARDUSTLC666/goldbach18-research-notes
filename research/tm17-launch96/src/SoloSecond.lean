import SoloBound
/-! A second one-instruction launch reaches the next row but
then enters the oscillator despite the representation 8=5+3. -/
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 12000000
namespace TM17.Solo.Edit
variable {s : State} {t n : ℕ}

theorem zeroMove {j u : State} {d : Bool} (e : act fast j false=some (false,d,u)) :
    run fast (blank j) 1=some (blank u) := by
  change step fast (blank j)=_
  unfold step
  apply Option.map_eq_some_iff.mpr
  refine ⟨(false,d,u),e,?_⟩
  refine Prod.ext rfl ?_
  funext i
  simp [blank]

theorem skip (timeline : shortStarts s (68-t)) (le : t≤68) :
    run fast (blank s) t=some (row 6) := by
  have pass {j : ℕ} (a : run fast (blank s) j=some (blank 16)) (e : t=j+32) :
      run fast (blank s) t=some (row 6) := by
    rw [e,run_add,a,Option.bind_some,thirtyTwo]
  have a : run fast (blank 14) 1=some (blank 16) := zeroMove (d:=false) rfl
  have b : run fast (blank 9) 2=some (blank 16) := by
    have h : run fast (blank 9) 1=some (blank 14) := zeroMove (d:=true) rfl
    rw [show 2=1+1 by rfl,run_add,h,Option.bind_some,a]
  have c : run fast (blank 3) 3=some (blank 16) := by
    have h : run fast (blank 3) 1=some (blank 9) := zeroMove (d:=true) rfl
    rw [show 3=1+2 by rfl,run_add,h,Option.bind_some,b]
  have f : run fast (blank 15) 4=some (blank 16) := by
    have h : run fast (blank 15) 1=some (blank 3) := zeroMove (d:=false) rfl
    rw [show 4=1+3 by rfl,run_add,h,Option.bind_some,c]
  rcases timeline with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact pass (j:=0) rfl (by omega)
  · exact pass (j:=1) a (by omega)
  · exact pass (j:=2) b (by omega)
  · exact pass (j:=3) c (by omega)
  exact pass (j:=4) f (by omega)

def secondRun := run second (blank 16)

theorem sixtyEight : secondRun 68=some (row 6) := by
  unfold secondRun
  rw [←view_vacant]
  exact iterate_sound (show Go second 68 (vacant 16) (base 6 [] []) from rfl)

theorem nextRow : secondRun 188=some (row 8) := by
  unfold secondRun
  rw [←view_vacant]
  exact iterate_sound (show Go second 188 (vacant 16) (base 8 [] []) from rfl)

def bottom := point 1 7 [] []
theorem falseSignal : secondRun 398=some (view bottom) ∧ secondRun 400=some (view bottom) ∧
    Gold 8 := by
  unfold secondRun
  rw [←view_vacant]
  exact ⟨iterate_sound (show Go second 398 (vacant 16) bottom from rfl),
    iterate_sound (show Go second 400 (vacant 16) bottom from rfl),5,3,rfl,by decide,by decide⟩

def testRow (x : Tape 17) : Bool := wide x && x.left[2]?.getD false
def checkEight : ℕ → Tape 17 → Bool
  | 0,_ => true
  | k+1,x => (!testRow x || (k==211 && !(x.left[3]?.getD false))) &&
    match finiteStep second x with
    | none => false
    | some y => checkEight k y

theorem oneHit : checkEight 400 (vacant 16)=true := by decide +kernel

theorem rowTest (x : Tape 17) (eq : view x=row n) (hn : 8≤n) :
    testRow x=true ∧ (x.left[3]?.getD false=false → n=8) := by
  have h := wideRow n hn
  rw [←eq] at h
  have w : wide x=true := h
  constructor
  · have a : (view x).2 (-3)=true := by
      rw [eq]
      obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
      rfl
    exact Bool.and_eq_true_iff.mpr ⟨w,a⟩
  intro f
  by_contra ne
  change (view x).2 (-4)=false at f
  rw [eq] at f
  obtain ⟨k,rfl⟩ : ∃ k,n=k+9 := ⟨n-9,by omega⟩
  exact Bool.noConfusion (show true=false from f)

theorem onlyEight {k : ℕ} {x : Tape 17} (a : checkEight k x=true) (l : t<k)
    (hn : 8≤n) (eq : run second (view x) t=some (row n)) : k=t+212 ∧ n=8 := by
  induction k generalizing x t with
  | zero => omega
  | succ k ih =>
    rw [checkEight,Bool.and_eq_true] at a
    cases t with
    | zero =>
      obtain ⟨b,c⟩ := rowTest x (Option.some.inj eq) hn
      have f := a.1
      simp [b] at f
      exact ⟨by omega,c f.2⟩
    | succ t =>
      rw [successor] at eq
      obtain ⟨y,e,b⟩ := Option.bind_eq_some_iff.mp eq
      have g := a.2
      rw [e] at g
      obtain ⟨j,h⟩ := ih g (by omega : t<k) b
      exact ⟨by omega,h⟩

theorem precise (hn : 8≤n) : secondRun t=some (row n) ↔ t=188 ∧ n=8 := by
  constructor
  · intro h
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases l : t<400
      · unfold secondRun at h
        rw [←view_vacant] at h
        obtain ⟨eq,good⟩ := onlyEight oneHit l hn h
        exact ⟨by omega,good⟩
      let v := t-400
      have rep : secondRun (398+v)=secondRun t := by
        have eq : secondRun 398=secondRun 400 := falseSignal.1.trans falseSignal.2.1.symm
        unfold secondRun at eq ⊢
        rw [show t=400+v by unfold v;omega,run_add,run_add second (blank 16) 400,eq]
      have g := ih (398+v) (by unfold v;omega) (rep.trans h)
      omega
  rintro ⟨rfl,rfl⟩
  exact nextRow

end TM17.Solo.Edit
#print axioms TM17.Solo.Edit.skip
#print axioms TM17.Solo.Edit.falseSignal
#print axioms TM17.Solo.Edit.precise
