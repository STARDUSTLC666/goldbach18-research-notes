import TimeBall
import ShortTotal
/-! An order-six uniform bound, taking the smaller visit count for narrow intervals. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace New18.Room.Time32
open Motion Orbit31

def cap (m : ℕ) := min ((m+2)^4) (16*(m+2)^3)
def bound (m : ℕ) := (cap m+2)*block m

theorem bound_explicit (m : ℕ) :
    bound m = (min ((m+2)^4) (16*(m+2)^3)+2)*((m+2)^2*(2*m+7)+9*m+1) := by
  unfold bound cap block limitM work
  ring

theorem forced_six (x : FullConf) (m : ℕ) (a : ℤ)
    (safe : ∀ i ≤ bound m, a ≤ drift x i ∧ drift x i < a+(m:ℤ)) :
    ∃ i ≤ bound m, swings (run fullStep x i) := by
  by_contra! no
  obtain ⟨c,w⟩ := clip_prefix x _ m a safe
  have l := visits_need w safe no (t:=cap m+2) le_rfl
  have b := l.trans (count_le c (Nat.le_succ _))
  have u := b.trans (count_bound c (bound m) m w.width w.canonical)
  have v := b.trans (Short.count_bound c (bound m) m w.width w.canonical)
  unfold cap at u v
  omega

theorem local_six (x : FullConf) (m : ℕ) (a : ℤ)
    (safe : ∀ i ≤ bound m, a ≤ drift x i ∧ drift x i < a+(m:ℤ)) :
    localPair (run fullStep x (bound m)) := by
  obtain ⟨i,hi,f⟩ := forced_six x m a safe
  have g := propagate f (bound m-i)
  rw [← run_add,Nat.add_sub_of_le hi] at g
  exact (local_iff _).mp ((locked_iff _).mpr g)

theorem blank_six :
    FullNoRepeat ↔ ∀ m : ℕ, 1≤m → ∀ a : ℤ,
      ∃ i ≤ bound m, drift fullBlank i < a ∨ a+(m:ℤ)≤drift fullBlank i :=
  no_repeat_escape bound forced_six

theorem sparse_six (r : ℕ → ℕ) (big : ∀ N, ∃ j, N≤r j) :
    FullNoRepeat ↔ ∀ j, ∃ i ≤ bound (2*r j+1), ¬inside (r j) (drift fullBlank i) :=
  direct.trans (escape_sampled bound forced_six r big)

end New18.Room.Time32
#print axioms New18.Room.Time32.bound_explicit
#print axioms New18.Room.Time32.forced_six
#print axioms New18.Room.Time32.local_six
#print axioms New18.Room.Time32.blank_six
#print axioms New18.Room.Time32.sparse_six
