import PowersLow58
import PowersShort58
import PowersMedium58
import PowersLong58
/-! Lifting the exact finite certificates to actual reachability in
the single-transformation interface. No physical realization of the
larger abstract maps is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Goldbach18.Powers58
open Port56 Port56.Profile57
variable {a b k m : ℕ}

def cap (k : ℕ) : ℕ :=
  if k ≤ 11 then 34 else
  if k ≤ 13 then 64 else
  if k ≤ 14 then 90 else
  if k ≤ 15 then 108 else
  if k ≤ 16 then 144 else
  if k ≤ 18 then 214 else
  if k ≤ 21 then 424 else 426

lemma interval_max {t : ℕ} (p : window a t) (q : ¬window b (t+1))
    (u : 0 < a) (l : a ≤ k) (r : k ≤ b) : window k m ↔ m ≤ t := by
  constructor
  · intro h
    by_contra! no
    exact q (down (more h (by omega) r) no)
  exact fun h => down (more p u l) h

theorem exact (lo : 10 ≤ k) (hi : k ≤ 22) :
    symbolic k m ↔ m ≤ cap k := by
  rw [compat]
  unfold cap
  split
  · exact interval_max pass10 fail11 (by decide) lo (by omega)
  split
  · exact interval_max pass12 fail13 (by decide) (by omega) (by omega)
  split
  · exact interval_max pass14 fail14 (by decide) (by omega) (by omega)
  split
  · exact interval_max pass15 fail15 (by decide) (by omega) (by omega)
  split
  · exact interval_max pass16 fail16 (by decide) (by omega) (by omega)
  split
  · exact interval_max pass17 fail18 (by decide) (by omega) (by omega)
  split
  · exact interval_max pass19 fail21 (by decide) (by omega) (by omega)
  exact interval_max pass22 fail22 (by decide) (by omega) hi

theorem budget215 : IsLeast {k | symbolic k 215} 19 := by
  refine ⟨(exact (by decide) (by decide)).mpr (by decide),?_⟩
  intro k h
  change symbolic k 215 at h
  by_contra! lt
  have := tenNeeded (show symbolic k 25 from compat.mpr (down (compat.mp h) (by decide)))
  exact fail18 (more (compat.mp h) (by omega) (by omega))

theorem budget35 : IsLeast {k | symbolic k 35} 12 := by
  refine ⟨(exact (by decide) (by decide)).mpr (by decide),?_⟩
  intro k h
  change symbolic k 35 at h
  have := tenNeeded (show symbolic k 25 from compat.mpr (down (compat.mp h) (by decide)))
  by_contra! lt
  exact fail11 (more (compat.mp h) (by omega) (by omega))

variable {f : Plug}
theorem observation (d : Profile f k)
    (ok : ∀ q, 4 ≤ q → q ≤ m → RightAtTwo f q) : symbolic k m := by
  classical
  let accepts (g : Fin k → Fin k) := ∃ i : ℕ,
    4 ≤ i ∧ i ≤ m ∧ i.Prime ∧ wave d.tag (i-3) = g
  refine ⟨d.tag,fun g => decide (accepts g),?_⟩
  intro q lo hi
  rw [decide_eq_true_eq]
  refine ⟨?_,fun p => ⟨q,lo,hi,p,rfl⟩⟩
  rintro ⟨i,l,u,p,e⟩
  have t := d.depends (i-3) (q-3) (by omega) (by omega) e
  rw [Nat.sub_add_cancel (by omega : 3 ≤ i),Nat.sub_add_cancel (by omega : 3 ≤ q)] at t
  by_contra bad
  exact d.progress.exclusive (q:=q) (by omega) ⟨t.mp ((ok _ l u).1 p),(ok _ lo hi).2 bad⟩

theorem witness (d : Profile f k) (lo : 10 ≤ k) (hi : k ≤ 22) :
    ∃ q, 4 ≤ q ∧ q ≤ cap k + 1 ∧ ¬RightAtTwo f q := by
  by_contra! ok
  have e := (exact lo hi).mp (observation d ok)
  omega

theorem eighteen (d : Profile f k) (hi : k ≤ 18) :
    ∃ q, 4 ≤ q ∧ q ≤ 215 ∧ ¬RightAtTwo f q := by
  by_contra! ok
  exact (show ¬19 ≤ k by omega) (budget215.2 (observation d ok))

end Goldbach18.Powers58
#print axioms Goldbach18.Powers58.exact
#print axioms Goldbach18.Powers58.budget215
#print axioms Goldbach18.Powers58.budget35
#print axioms Goldbach18.Powers58.eighteen
