import NextOne
/-! A concrete infinite arithmetic progression of valid starts. -/
set_option autoImplicit false
namespace TM17.Next

theorem progression (k : ℕ) :
    run machine (single (27+30*k)) (singleTime (27+30*k))=
      some (view (lane (26+30*k) [])) := by
  have a : ¬(27+30*k).Prime :=
    fun hp => (Nat.prime_def_lt'.mp hp).2 3 (by omega) (by omega) (by omega)
  have c : ¬(27+30*k-2).Prime :=
    fun hp => (Nat.prime_def_lt'.mp hp).2 5 (by omega) (by omega) (by omega)
  have g := singleBoot (by omega) (by omega) a c
  rw [show 27+30*k-1=26+30*k by omega] at g
  exact g

end TM17.Next
#print axioms TM17.Next.progression
