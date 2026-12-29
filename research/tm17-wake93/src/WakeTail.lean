import WakeTrigger
/-! The failed right test at 98 hands control back to the same 45-step
process as on the blank tape. No further undefined instruction occurs. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Wake

def after (l : Bits) := add (Twig.frame 7 (Twig.frame 89 l))

theorem fresh (l : Bits) :
    Go machine 1 (post (after l) []) (up (Twig.finalState l)) := rfl

theorem continued (l : Bits) (u : ℕ) :
    run machine (view (up (Twig.finalState l))) u =
      run machine (view (post (after l) [])) (1+u) := by
  rw [run_add,iterate_sound (fresh _)]
  rfl

theorem resumed (k : ℕ) :
    ∃ v, 45*k+161<v ∧ ∀ j,
      run machine (seed (5*k+11)) (v+(44+45*j)) =
        some (view (post (memory (j+1) (after (memory k []))) [])) := by
  obtain ⟨u,v,hu,hv,_,b⟩ := rows k
  refine ⟨v,by omega,?_⟩
  intro j
  rw [run_add,b,Option.bind_some,continued,show 1+(44+45*j)=45*(j+1) by omega]
  exact blankClock _ _

theorem searchNever (k t : ℕ) : run machine (seed (5*k+11)) t≠none := by
  obtain ⟨v,_,b⟩ := resumed k
  intro h
  have g := b t
  rw [show v+(44+45*t)=t+(v+44+44*t) by omega,run_add,h] at g
  contradiction

end TM17.Wake
#print axioms TM17.Wake.resumed
#print axioms TM17.Wake.searchNever
