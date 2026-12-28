import DropRotation60
import IgniteDelta60
/-! Short, independently checkable refutations of candidate tables.
Neither the later run nor the time of the required successor is bounded. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
namespace Goldbach18.Patch60
open Seed54 Cross49
variable {k p q n a b m : ℕ} {M : Machine k} {o z : Fin k} {y : Config k}

def Silent (p q : ℕ) := ∀ j ∈ List.range (p+1), j.Prime → ¬(p+q-j).Prime
instance (p q : ℕ) : Decidable (Silent p q) := by unfold Silent;infer_instance

theorem silent : Silent p q ↔ Quiet p q := by
  simp [Silent,Quiet]

def Clash (p q n a b m : ℕ) :=
  p+q < a+b ∨ (p+q)%2 ≠ (a+b)%2 ∨
    (p+q = a+b ∧ ¬Silent a b) ∨ (p=a ∧ q=b ∧ n≠m)
instance (p q n a b m : ℕ) : Decidable (Clash p q n a b m) := by unfold Clash;infer_instance

theorem collide (v : Valid M o z) (hp : 1 ≤ p) (hq : 2 ≤ q) (quiet : Quiet p q)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (c : Clash p q n a b m)
    (r : run M (pair o p q) n=some y) (s : run M (pair o a b) m=some y) : False := by
  obtain ⟨t,stop⟩ := terminal v quiet hp hq
  obtain ⟨j,h,e⟩ := after (v.stops _) stop r
  have other : run M (pair o a b) (m+j)=some (output z (p+q)) := by
    rw [run_add,s]
    exact e
  obtain ⟨w,eq⟩ := finish v a b ha hb other (v.stops _)
  have := Unit51.length_eq eq
  rcases c with u|u|⟨u,k⟩|⟨rfl,rfl,u⟩
  · omega
  · omega
  · rw [u] at other
    exact k (silent.mpr (must_quiet v ha hb other))
  have := (same v stop other).1
  omega

theorem wrongStop (v : Valid M o z) (hp : 1 ≤ p) (hq : 2 ≤ q) (quiet : Quiet p q)
    (r : run M (pair o p q) n=some y) (halt : step M y=none) :
    y=output z (p+q) := by
  obtain ⟨t,stop⟩ := terminal v quiet hp hq
  obtain ⟨j,h,e⟩ := after (v.stops _) stop r
  obtain ⟨i,hi,_⟩ := after halt r stop
  rw [show j=0 by omega] at e
  exact Option.some.inj e

def trim : Bits → Bits
  | [] => []
  | h::t =>
    let l := trim t
    if h || !l.isEmpty then h::l else []

lemma consult (t : Bits) (i : ℕ) : (trim t)[i]?.getD false = t[i]?.getD false := by
  induction t generalizing i with
  | nil => rfl
  | cons h t ih =>
    rw [trim]
    cases h
    · cases e : trim t with
      | nil =>
        cases i with
        | zero => rfl
        | succ j =>
          have u := ih j
          rw [e] at u
          exact u
      | cons v l =>
        cases i with
        | zero => rfl
        | succ j =>
          have u := ih j
          rw [e] at u
          exact u
    cases i with
    | zero => rfl
    | succ j => exact ih j

def canonical (t : Tape k) : Tape k := ⟨t.s,trim t.left,t.here,trim t.right⟩

lemma view_trim (t : Tape k) : view (canonical t) = view t := by
  refine Prod.ext rfl ?_
  funext j
  cases j with
  | negSucc j => exact consult t.left j
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => exact consult t.right j

def snap (M : Machine k) (o : Fin k) (p q n : ℕ) : Option (Tape k) :=
  (iterate M (pairTape o p q [] []) n).map canonical

theorem correct {t : Tape k} (r : snap M o p q n=some t) :
    run M (pair o p q) n=some (view t) := by
  obtain ⟨x,e,rfl⟩ := Option.map_eq_some_iff.mp r
  rw [view_trim,← view_pairTape allZero_nil allZero_nil]
  exact iterate_sound e

end Goldbach18.Patch60
#print axioms Goldbach18.Patch60.collide
#print axioms Goldbach18.Patch60.wrongStop
#print axioms Goldbach18.Patch60.correct
