import ShiftBlank41
import TwinBoundary

/-! A short turn cannot hide an initial hit of the required pair.
No bound is imposed on the total time of a purported boot. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Goldbach18.Mirror41.Shift
variable {k : ℕ} {M : Machine k} (s : Shift M)

def leftVW (x : Fin k) : Prop :=
  ∃ b q, act M x false = some (b,false,q) ∧ q ∈ [s.v,s.w]

namespace Trace

theorem vw_miss (hw : s.leftVW s.w) {q : Fin k} (mem : q ∈ [s.v,s.w]) (r : Bits) :
    Lost s (box q [] false r) := by
  intro n
  induction n generalizing q r with
  | zero =>
    intro e
    change some _ = some _ at e
    have a := congrArg (fun x : Config k => x.2 0) (Option.some.inj e)
    change false = true at a
    contradiction
  | succ n ih =>
    have h : s.leftVW q := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      · exact ⟨_,_,s.v0,by simp⟩
      · exact hw
    rcases h with ⟨b,x,hx,hq⟩
    intro e
    have y : step M (box q [] false r) = some (box x [] false (b::r)) :=
      iterate_sound (Go.stepL hx [] r)
    exact ih hq (b::r) (step_tail e y)

theorem u_miss (hu : s.leftVW s.u) (hw : s.leftVW s.w) : EmptyMiss s s.u := by
  rcases hu with ⟨b,x,hx,hq⟩
  apply left s hx _ _ 0 (by change false ≠ true; decide)
  exact vw_miss s hw hq (push b [])

theorem short_turn {t : ℕ} (turn : s.turns t) (ht : t ≤ 6) (l : Bits)
    (h : Lost s (box s.w l true [true,true,false])) :
    Lost s (box s.qO (false::true::l) false []) := by
  let x := box s.qO (false::true::l) false []
  let y := box s.w l true [true,true,false]
  have e : run M x t = some y := by
    change run M (box s.qO (false::true::l) false (push false [])) t = _
    rw [push_right]
    exact iterate_sound (turn l [])
  intro n hit
  by_cases hn : t ≤ n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    change run M x (t+m) = _ at hit
    rw [run_add,e] at hit
    exact h m hit
  have empty : ∀ i : ℤ, 0 < i → x.2 i = false := by
    intro i hi
    cases i with
    | negSucc i => omega
    | ofNat i => cases i with
      | zero => exact False.elim ((lt_irrefl (0 : ℤ)) hi)
      | succ i => exact allZero_nil i
  have f := Twin33.growth hit 0 (by decide) empty 6 (by omega)
  change true = false at f
  contradiction

theorem rawLeft {a b : Bool} {q z : Fin k} (g : act M q a = some (b,false,z))
    (r : Bits) (i : ℤ) (h : (box q [] a r).2 i ≠ (Goal s).2 i)
    (miss : Lost s (box z [] false (b::r))) :
    Lost s (box q [] a r) :=
  back s (iterate_sound (Go.stepL g [] r)) i h miss

theorem fromG (r : Bits)
    (target : Lost s (box s.qK [true,true] (r[0]?.getD false) r.tail))
    (h6 : r[5]?.getD false = false) (h5 : r[4]?.getD false = false) :
    Lost s (box s.qG [] true r) := by
  apply rawLeft s s.cG1 _ 6
  · change r[5]?.getD false ≠ true
    rw [h6]; decide
  apply rawLeft s s.cH0 _ 0 (by change false ≠ true; decide)
  apply right s s.cI0 _ _ 0 (by change false ≠ true; decide)
  apply right s s.cA1 _ _ 6
  · change r[4]?.getD false ≠ true
    rw [h5]; decide
  apply right s s.cA0 _ _ 6
  · change r[5]?.getD false ≠ true
    rw [h6]; decide
  exact target

theorem negK {t : ℕ} (turn : s.turns t) (ht : t ≤ 6)
    (hj : s.bj = false) (hc : act M s.qC false = none)
    (l : Bits) (hl : l = [] ∨ l = [true] ∨ l = [true,true]) :
    Lost s (box s.qK l false []) := by
  have k0 : act M s.qK false = some (true,true,s.qX) := by simpa [hj] using s.cK0
  have m0 : act M s.qM false = some (false,false,s.qG) := by simpa [hj] using s.cM0
  apply right s k0 _ _ 0 (by change false ≠ true; decide)
  apply right s s.cX0 _ _ 0 (by change false ≠ true; decide)
  apply short_turn s turn ht l
  apply left s s.w1 _ _ 6 (by change false ≠ true; decide)
  rcases hl with rfl | rfl | rfl
  · apply left s s.y0 _ _ 0 (by change false ≠ true; decide)
    apply right s s.cX0 _ _ 0 (by change false ≠ true; decide)
    apply right s s.cO1 _ _ 1 (by change false ≠ true; decide)
    exact missM s [true,true,false]
  · apply left s s.y1 _ _ 1 (by change false ≠ true; decide)
    apply left s s.y0 _ _ 0 (by change false ≠ true; decide)
    apply right s s.cX0 _ _ 0 (by change false ≠ true; decide)
    apply right s s.cO1 _ _ 2 (by change false ≠ true; decide)
    apply right s s.cM1 _ _ 1 (by change false ≠ true; decide)
    exact stuck s hc _ _
  · apply left s s.y1 _ _ 1 (by change false ≠ true; decide)
    apply left s s.y1 _ _ 2 (by change false ≠ true; decide)
    apply left s s.y0 _ _ 0 (by change false ≠ true; decide)
    apply right s s.cX0 _ _ 0 (by change false ≠ true; decide)
    apply right s s.cO1 _ _ 6 (by change false ≠ true; decide)
    apply right s s.cM1 _ _ 2 (by change false ≠ true; decide)
    apply right s s.cC1 _ _ 1 (by change false ≠ true; decide)
    apply left s s.cB0 _ _ 0 (by change false ≠ true; decide)
    apply left s m0 _ _ 0 (by change false ≠ true; decide)
    apply fromG s [false,false,true,true,false] _ rfl rfl
    apply right s k0 _ _ 0 (by change false ≠ true; decide)
    apply right s s.cX0 _ _ 0 (by change false ≠ true; decide)
    apply right s s.cO1 _ _ 2 (by change false ≠ true; decide)
    apply right s s.cM1 _ _ 1 (by change false ≠ true; decide)
    exact stuck s hc _ _

end Trace
end Goldbach18.Mirror41.Shift
#print axioms Goldbach18.Mirror41.Shift.Trace.negK
