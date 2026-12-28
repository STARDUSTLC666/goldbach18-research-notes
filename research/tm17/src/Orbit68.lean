import Period68
/-! The exact blank-tape orbit of this completion. A state inequality
at steps 32 and 58 rules out the whole preperiod, using determinism. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Up

lemma retreat {t : ℕ} {s : Fin 17}
    (h : (iterate machine (vacant 3) t).map Tape.s=some s) :
    (run machine (blank 3) t).map Prod.fst=some s := by
  obtain ⟨x,g,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [←view_vacant,iterate_sound g]
  rfl

theorem different : run machine (blank 3) 32 ≠ run machine (blank 3) 58 := by
  have a := retreat (t:=32) (s:=16) (by decide +kernel)
  have b := retreat (t:=58) (s:=9) (by decide +kernel)
  intro h
  rw [h,b] at a
  exact (by decide : (9 : Fin 17) ≠ 16) (Option.some.inj a)

theorem returns {M : Machine 17} {x : Config 17} {t : ℕ}
    (f : First M x t) (d : ℕ) : run M x d=some x ↔ t ∣ d := by
  have ht := f.1
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases small : d<t
    · by_cases pos : 0<d
      · exact iff_of_false (f.2.2 d pos small) (fun h => by have := Nat.le_of_dvd pos h;omega)
      rw [show d=0 by omega]
      exact iff_of_true rfl (dvd_zero _)
    obtain ⟨u,hu⟩ : ∃ u,d=t+u := ⟨d-t,by omega⟩
    rw [hu,run_add,f.2.1,Nat.dvd_add_right (dvd_refl t)]
    exact ih u (by omega)

theorem many (n j : ℕ) :
    run machine (blank 3) (33+n+26*j)=run machine (blank 3) (33+n) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 33+n+26*(j+1)=33+(n+26*j)+26 by omega,blankPeriod,←Nat.add_assoc]
    exact ih

theorem checkpoint (n : ℕ) :
    run machine (blank 3) (33+26*n)=some (pair 13 4 2) := (many 0 n).trans at33

theorem forever (n : ℕ) : ∃ y, run machine (blank 3) n=some y := by
  have g := checkpoint n
  rw [show 33+26*n=n+(33+25*n) by omega,run_add] at g
  obtain ⟨y,a,_⟩ := Option.bind_eq_some_iff.mp g
  exact ⟨y,a⟩

theorem equalTimes (i j : ℕ) (h : i<j) :
    run machine (blank 3) i=run machine (blank 3) j ↔ 33≤i ∧ 26 ∣ j-i := by
  constructor
  · intro eq
    have future (n : ℕ) : run machine (blank 3) (i+n)=run machine (blank 3) (j+n) := by
      rw [run_add,run_add,eq]
    have g := future (33+25*i)
    rw [show i+(33+25*i)=33+26*i by omega,show j+(33+25*i)=33+26*i+(j-i) by omega,
      checkpoint,run_add,checkpoint] at g
    have return4 : run machine (pair 13 4 2) (j-i)=some (pair 13 4 2) := g.symm
    have dv : 26 ∣ j-i := (returns (firstReturn 0 2) (j-i)).mp return4
    refine ⟨?_,dv⟩
    by_contra! lt
    obtain ⟨m,hm⟩ := dv
    cases m with
    | zero => omega
    | succ m =>
      have early := future (32-i)
      rw [show i+(32-i)=32 by omega,show j+(32-i)=33+25+26*m by omega,many] at early
      exact different early
  · rintro ⟨hi,m,hm⟩
    have u := many (i-33) m
    rw [show 33+(i-33)=i by omega,show i+26*m=j by omega] at u
    exact u.symm

end TM17.Up
#print axioms TM17.Up.forever
#print axioms TM17.Up.equalTimes
