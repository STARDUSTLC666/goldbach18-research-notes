import FullNine
import CapLimit
/-! Same input for the two controllers on the family of CapLimit.
The old machine resets before detecting that p−2 is composite.
The replacement finds a divisor larger than an arbitrary fixed bound. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
namespace TM17.Nine
open Cap (entry payload gate time Marker gain)

theorem separation (limit bound : ℕ) :
    ∃ p, limit<p ∧ Cap.FirstNine p ∧
      ∀ d u v : ℕ, 1≤d → d<p → 9=u+v+2 → ∀ l r : Bits,
      let seed := view (entry p d (false::l) (payload u v (false::r)))
      (run Cap.machine seed (Cap.retreatTime p 9 d 2 + gain (p-2) 11 3) =
        some (view (entry (p+9) 11 (false::l) (true::false::r)))) ∧
      ∃ b, Marker (p-2) (p-3) (b+1) ∧ bound+10<b+2 ∧
        run machine seed (cost p 9 d 2 + time (p-2) (p-3)) =
          some (view (gate (p-2) (b+1) l (payload 0 9 (false::false::r)))) := by
  obtain ⟨p,gt,g⟩ := Cap.bigGap bound limit
  have ge := g.large
  refine ⟨p,gt,Cap.firstNine g,?_⟩
  intro d u v lo hi eq l r
  refine ⟨iterate_sound (Cap.concreteReturn g lo hi eq (false::l) r),?_⟩
  obtain ⟨b,m,h⟩ := detect g.prime (by omega) lo hi eq g.previous l (false::r)
  refine ⟨b,m,?_,iterate_sound h⟩
  by_contra! le
  exact g.rough (b+2) (by omega) le m.divisor

theorem row148 (l r : Bits) :
    run machine (view (entry 139 138 (false::l) (payload 7 0 r)))
      (cost 139 9 138 2 + gain (139-2) 11 (139-3)) =
      some (view (entry 148 11 l (true::false::r))) :=
  iterate_sound (reset (by decide : Nat.Prime 139) (by decide)
    (by decide : 1≤138) (by decide) (show 9=7+0+2 from rfl)
    (by decide) l r)

theorem row220 (l r : Bits) :
    run machine (view (entry 211 210 (false::l) (payload 7 0 r)))
      (cost 211 9 210 2 + time (211-2) (211-3)) =
      some (view (gate 209 18 l (payload 0 9 (false::r)))) := by
  obtain ⟨b,m,h⟩ := detect (by decide : Nat.Prime 211) (by decide)
    (by decide : 1≤210) (by decide) (show 9=7+0+2 from rfl) (by decide) l r
  have lo : 19≤b+2 := by
    by_contra! small
    exact m.maximal 19 small (by decide) (by decide)
  have hi := m.below
  have each : ∀ d : Fin 209, 19≤d.val → d.val∣209 → d.val=19 := by decide +kernel
  have eq : b+2=19 := each ⟨b+2,by omega⟩ lo m.divisor
  rw [show b+1=18 by omega] at h
  exact iterate_sound h

end TM17.Nine
#print axioms TM17.Nine.separation
#print axioms TM17.Nine.row148
#print axioms TM17.Nine.row220
