import WideSeed
/-! A limitation of the new controller. The correct right-side return
still does not give an exhaustive search over a fixed even total. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Wide

variable {p q : ℕ}

theorem bothPrime (hp : p.Prime) (hq : q.Prime) (ge : 3≤q) :
    Distinct machine (pair p q) := by
  obtain ⟨t,_,f⟩ := accept hp hq
  apply far (finite _)
  intro m
  refine ⟨t+5*m,view (done p q m),?_,.negSucc (m+1),by omega,endMark _ ge m⟩
  unfold pair at f
  rw [run_add,f]
  exact iterate_sound (leave _ _ m)

theorem leftPrime (hp : p.Prime) (big : 11≤p) (hq : 3≤q) :
    Distinct machine (pair p q) := by
  by_cases yes : q.Prime
  · exact bothPrime hp yes hq
  by_cases yes2 : (p-2).Prime
  · obtain ⟨_,_,f⟩ := back hp (by omega) (by omega) yes
    exact earlier f (distinct (twin hp big yes2) (by omega))
  exact distinct ⟨by omega,hp,yes2⟩ hq

theorem allPairs (big : 11≤p) (hq : 3≤q) :
    Distinct machine (pair p q) := by
  obtain ⟨n,le,h⟩ := Nat.exists_infinite_primes p
  suffices ∀ d, ∀ r, 11≤r → r+d=n → Distinct machine (pair r q) by
    exact this (n-p) p big (by omega)
  intro d
  induction d with
  | zero =>
    intro r ge eq
    rw [Nat.add_zero] at eq
    subst r
    exact leftPrime h ge hq
  | succ d ih =>
    intro r ge eq
    by_cases yes : r.Prime
    · exact leftPrime yes ge hq
    obtain ⟨_,_,f⟩ := rise (by omega : 2≤r) yes q
    exact earlier f (ih (r+1) (by omega) (by omega))

theorem allLive (big : 11≤p) (hq : 3≤q) : Alive (pair p q) := by
  intro t h
  apply allPairs big hq t (t+1) (by omega)
  rw [run_add,h]
  rfl

/-- A concrete example of the sum increasing after a valid right rejection.
The requested downward continuation after the second test would have
decreased the left argument 87 further. -/
theorem at98 :
    reaches machine (pair 89 9) (pair 87 11) ∧
    reaches machine (pair 87 11) (pair 88 11) ∧
    reaches machine (pair 88 11) (pair 89 11) :=
  cascade (by exact ⟨by decide,by decide,by decide⟩ : Stable 89)
    (by decide : 2≤9) (by decide)

end TM17.Wide
#print axioms TM17.Wide.allPairs
#print axioms TM17.Wide.allLive
#print axioms TM17.Wide.at98
