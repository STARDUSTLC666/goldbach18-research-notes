import CutTime
import PhaseGoal
/-! A reusable sufficient criterion, with no requirement to reset
to a particular split or to visit both orderings of each pair. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Cut

theorem sufficient {m : Machine 17} {C : Layout 17} {s : Fin 17} {lo : ℕ}
    (L : Local m C) (A : Start m C s lo) : Phase.PublicGoal :=
  Phase.criterion (m:=m) (s:=s) (iffBad L A) (fun _ h => bound L A h)

theorem clock {m : Machine 17} {C : Layout 17} {s : Fin 17} {lo t : ℕ}
    (L : Local m C) (A : Start m C s lo) (h : Phase.halted m s t) :
    ∃ n, Phase.officialBad n ∧ (∀ j<n, ¬Phase.officialBad j) ∧ n≤2*t+4 := by
  obtain ⟨n,⟨b,small⟩,time⟩ := least L A h
  exact ⟨n,(Phase.translate n).mp b,fun j u v => small j u ((Phase.translate j).mpr v),time⟩

theorem lowFirst {n : ℕ} (h : n < 6) : ¬bad n := by
  rintro ⟨lo,ev,no⟩
  exact no ⟨2,2,Nat.prime_two,Nat.prime_two,by omega⟩

theorem fromSix {m : Machine 17} {C : Layout 17} {s : Fin 17} {t : ℕ}
    {x : Config 17} (L : Local m C) (ht : 0<t)
    (boot : run m (blank s) t=some x) (input : C 6 3 x) : Phase.PublicGoal :=
  sufficient L (s:=s) (lo:=6) ⟨by decide,by decide,fun _ h => lowFirst h,
    t,x,by omega,boot,3,input,coversFrom (by decide) (by decide) (by decide)⟩

end TM17.Cut
#print axioms TM17.Cut.sufficient
#print axioms TM17.Cut.clock
#print axioms TM17.Cut.fromSix
