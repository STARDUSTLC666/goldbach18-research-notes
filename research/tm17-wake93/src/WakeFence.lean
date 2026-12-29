import WakeTail
/-! A second mark beyond the 98th row can select the true stop after
the spurious right-composite rejection. It is far enough to leave
every accepted trial leading up to that row unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace TM17.Wake

theorem follow {p q k : ℕ} (h : Twig.check k p q=true) (l r : Bits) :
    p+q≤98 ∧ Run Twig.machine (Twig.point p q l (zero (98-(p+q)) r))
      (Twig.point 89 9 l r) := by
  induction k generalizing p q with
  | zero =>
    rw [Twig.check,decide_eq_true_eq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨le_rfl,Run.refl _⟩
  | succ i ih =>
    rw [Twig.check] at h
    split at h
    · rename_i hp
      rw [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨hq,ge,ev⟩,hg⟩ := h
      obtain ⟨d,b⟩ := ih hg
      obtain ⟨t,_,a⟩ := Twig.success hp hq ge ev l
      rw [show 98-(p+q)=98-(p+q-1+3)+2 by omega]
      exact ⟨by omega,(Run.ofGo (a _)).trans b⟩
    · rename_i bad
      rw [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨d,b⟩ := ih h.2
      rw [show p-1+(q+1)=p+q by omega] at b d
      exact ⟨d,(Run.ofGo (Twig.leftComposite h.1 bad q l _)).trans b⟩

def twin (k : ℕ) : Config 17 :=
  (3,fun i : ℤ => decide (i=5*(k:ℤ)+11 ∨ i=5*(k:ℤ)+107))

def word := true::zero 95 [true]

theorem locations (k : ℕ) :
    view (post [] (zero (5*(k+2)) word))=twin k := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [twin,decide_eq_true_eq]
  cases i with
  | negSucc j =>
    change ([false])[j]?.getD false=true ↔ _
    rw [allZero_cons allZero_nil]
    simp
    omega
  | ofNat j => cases j with
    | zero =>
      change false=true ↔ _
      simp
      omega
    | succ j =>
      change (zero (5*(k+2)) word)[j]?.getD false=true ↔ _
      have a (i : ℕ) : ([true])[i]?.getD false=true ↔ i=0 := by
        cases i with
        | zero => decide
        | succ t =>
          change ([] : Bits)[t]?.getD false=true ↔ _
          rw [allZero_nil]
          simp
      have b (i : ℕ) : word[i]?.getD false=true ↔ i=0 ∨ i=96 := by
        cases i with
        | zero => simp [word]
        | succ t =>
          change (zero 95 [true])[t]?.getD false=true ↔ _
          rw [read_rep,a]
          simp
          omega
      rw [read_rep,b]
      simp
      omega

theorem approach (k : ℕ) :
    run machine (twin k) (45*k+161)=some
      (view (up (Twig.point 5 3 (memory k []) (zero 90 [false,false,true])))) := by
  let r := zero 90 [false,false,true]
  obtain ⟨x,lo,hi,_,_,g⟩ :=
    Twig.restore 3 (q:=3) (by decide) (by decide) (memory k [])
  rw [show x=1 by omega] at g
  have h : Go Twig.machine 71 (Twig.accepted 3 3 (memory k []) (Twig.more r))
      (Twig.point 5 3 (memory k []) r) :=
    ((Twig.reload 3 (q:=3) (by decide) (memory k []) r).plus (g r)).time (by decide +kernel)
  have a := iterateCycle (k+2) [] word
  rw [←locations,show 45*k+161=45*(k+2)+71 by omega]
  exact iterate_sound (a.plus (sim h))

def last (l : Bits) :=
  R (k:=17) 16 (false::true::zero 4 (true::false::Twig.frame 7 (Twig.frame 89 l))) [true]

theorem twinStop (k : ℕ) :
    ∃ u v, 45*k+161≤u ∧ u<v ∧
      run machine (twin k) u=some (view (up (Twig.point 89 9 (memory k []) [false,false,true]))) ∧
      run machine (twin k) v=some (view (last (memory k []))) ∧
      step machine (view (last (memory k [])))=none ∧ run machine (twin k) (v+1)=none := by
  let l := memory k []
  obtain ⟨_,i,a⟩ := follow ok l [false,false,true]
  have near : Twig.Nearest 7 9 := by
    refine ⟨by decide +kernel,by decide,?_⟩
    intro j lo hi
    have : j=8 ∨ j=9 := by omega
    rcases this with rfl|rfl <;> decide +kernel
  obtain ⟨j,_,b⟩ := Twig.alarm (by decide +kernel : Nat.Prime 89) near rfl l [true]
  have g : run machine (twin k) (45*k+161+i)=some
      (view (up (Twig.point 89 9 l [false,false,true]))) := by
    rw [run_add,approach]
    exact iterate_sound (sim a)
  have e : Go machine 1 (up (Twig.finish (Twig.frame 7 (Twig.frame 89 l)) [true])) (last l) := rfl
  have z : run machine (twin k) (45*k+161+i+(j+1))=some (view (last l)) := by
    rw [run_add,g]
    exact iterate_sound ((sim b).plus e)
  refine ⟨45*k+161+i,45*k+161+i+(j+1),by omega,by omega,g,z,rfl,?_⟩
  rw [run_add,z]
  rfl

end TM17.Wake
#print axioms TM17.Wake.follow
#print axioms TM17.Wake.locations
#print axioms TM17.Wake.approach
#print axioms TM17.Wake.twinStop
