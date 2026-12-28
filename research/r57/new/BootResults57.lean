import BootWheel57
import Pump56
import Joint56
import Filter56
/-! Exact agreement and disagreement with the specified updates.
The two R56 filters now run in one table in arbitrary contexts. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Goldbach18.Port56.Wheel57
variable {p q : ℕ}

theorem simultaneous (h : 2≤p) :
    sieve p ↔ accept false p ∧ accept true p := by
  simp only [sieve,accept,mode,Bool.false_eq_true,↓reduceIte]
  omega

theorem faithful (hp : p.Prime) : sieve p :=
  (simultaneous hp.two_le).mpr ⟨allows false hp,allows true hp⟩

theorem correct (hp : 2≤p) (l : p<25) : sieve p ↔ p.Prime :=
  (simultaneous hp).trans (exact_small hp l)

theorem pair_yes (a : p.Prime) (b : q.Prime) : grows rows p q :=
  (works.updates p q a.two_le b.two_le).1 ⟨faithful a,faithful b⟩

theorem pair_no (hp : 2≤p) (hq : 2≤q)
    (u : (4≤p ∧ (2 ∣ p ∨ 3 ∣ p)) ∨ (4≤q ∧ (2 ∣ q ∨ 3 ∣ q))) : drops rows p q := by
  apply (works.updates p q hp hq).2
  unfold sieve
  simp only [Nat.dvd_iff_mod_eq_zero] at u
  omega

theorem asJoint : Joint rows sieve := works.joint (.inl rfl)

def window (n : ℕ) : Prop :=
  ∀ p q, 2≤p → 2≤q → p≤n → q≤n →
    (p.Prime ∧ q.Prime → grows rows p q) ∧
    (¬(p.Prime ∧ q.Prime) → drops rows p q)

theorem through24 : window 24 := by
  intro p q hp hq i j
  have h := works.updates p q hp hq
  rwa [correct hp (by omega),correct hq (by omega)] at h

theorem atTwo (h : 2≤q) : RightAtTwo rows q ↔ (sieve q ↔ q.Prime) := by
  rw [works.exact h, and_iff_right (show sieve 2 from .inl rfl)]

theorem firstMiss : ¬drops rows 2 25 := by
  intro d
  exact works.progress.exclusive (q:=25) (by decide)
    ⟨(works.updates 2 25 le_rfl (by decide)).1 (by decide +kernel),d⟩

theorem maxWindow : IsGreatest {n | window n} 24 := by
  refine ⟨through24,?_⟩
  intro n good
  by_contra! h
  exact firstMiss ((good 2 25 le_rfl (by decide) (by omega) (by omega)).2 (by decide +kernel))

theorem noSpec : ¬Spec tm 5 14 17 :=
  fun s => firstMiss ((s.rules 2 25 le_rfl (by decide)).2 (by decide +kernel))

theorem repeatedMiss (i : ℕ) : ¬(25+30*i).Prime ∧ ¬drops rows 2 (25+30*i) := by
  constructor
  · intro prime
    have d : 5 ∣ 25+30*i := ⟨5+6*i,by ring⟩
    have := (Nat.dvd_prime prime).mp d
    omega
  intro d
  exact works.progress.exclusive (q:=25+30*i) (by omega)
    ⟨(works.updates 2 _ le_rfl (by omega)).1 ⟨.inl rfl,by unfold sieve; omega⟩,d⟩

theorem notReader {k : ℕ} (h : k≤7) : IsEmpty (Reader rows k) := by
  constructor
  intro d
  obtain ⟨q,hq,hi,b⟩ := d.at_most_eleven h
  exact b ((atTwo hq).mpr (correct hq (by omega)))

end Goldbach18.Port56.Wheel57
#print axioms Goldbach18.Port56.Wheel57.simultaneous
#print axioms Goldbach18.Port56.Wheel57.asJoint
#print axioms Goldbach18.Port56.Wheel57.pair_yes
#print axioms Goldbach18.Port56.Wheel57.pair_no
#print axioms Goldbach18.Port56.Wheel57.maxWindow
#print axioms Goldbach18.Port56.Wheel57.noSpec
#print axioms Goldbach18.Port56.Wheel57.repeatedMiss
#print axioms Goldbach18.Port56.Wheel57.notReader
