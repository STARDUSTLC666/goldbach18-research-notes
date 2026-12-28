import BootWipe62
/-! Both directions are exact under unbounded reachability.
The merge clock is 4 steps slower than the R57 clock. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
namespace Goldbach18.Port56.Wipe62
open Wheel57 (sieve faithful correct)
variable {p q : ℕ}

theorem boots : run tm (blank 5) 34=some (pair 14 2 2) := by
  have x := timed 0 [true,false,false] [false,false] (by decide)
  have g := iterate_sound (((bootFirst rows).plus x).plus (bootLast rows))
  rwa [empty,view_pairTape (allZero_cons allZero_nil) allZero_nil] at g

theorem unitAll (q : ℕ) : run tm (pair 14 1 q) 6=some (output 17 (q+1)) := unit rows q
theorem halts (n : ℕ) : step tm (output 17 n) = none := halt rows n

theorem pair_yes (a : p.Prime) (b : q.Prime) : grows rows p q :=
  (works.updates p q a.two_le b.two_le).1 ⟨faithful a,faithful b⟩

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

theorem sync (hp : 2 ≤ p) (hq : 2 ≤ q) (x : sieve p) (y : sieve q) :
    run tm (pair 14 p q) (6*(p+q)+16) = some (pair 14 (p+q) 2) := by
  obtain ⟨a,rfl⟩ : ∃ a, p=a+2 := ⟨p-2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, q=b+2 := ⟨q-2,by omega⟩
  have u := beginTest rows a [false] (one (b+3) [false,false,false])
  have v := timed a [false] (one (b+3) [false,false,false]) x
  have w := beginTest rows b (one (a+3) [false,false]) [false,false]
  have z := timed b (one (a+3) [false,false]) [false,false] y
  have t := (((u.plus v).plus w).plus z).plus (combined rows (a+2) (b+2) [] [])
  have r : Go tm (6*(a+2+(b+2))+16)
      (pairTape 14 (a+2) (b+2) [false] [false,false])
      (pairTape 14 (a+2+(b+2)) 2 [false] []) := t.time (by omega)
  have s := iterate_sound r
  rwa [view_pairTape (allZero_cons allZero_nil) (allZero_cons (allZero_cons allZero_nil)),
       view_pairTape (allZero_cons allZero_nil) allZero_nil] at s

theorem seek (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (x : ∃ a, 2 ≤ a ∧ a ≤ p ∧ sieve a ∧ sieve (p+q-a)) :
    grows rows p q := by
  by_cases u : sieve p ∧ sieve q
  · exact (works.updates p q hp hq).1 u
  obtain ⟨a,lo,hi,f,g⟩ := x
  have l : a<p := by
    by_contra! z
    rw [show a=p by omega,show p+q-p=q by omega] at g
    exact u ⟨(show p=a by omega).symm ▸ f,g⟩
  have eq : p-1+(q+1)=p+q := by omega
  have r := seek (p-1) (q+1) (by omega) (by omega) ⟨a,lo,by omega,f,by rwa [eq]⟩
  unfold grows at r
  rw [eq] at r
  exact ((works.updates p q hp hq).2 u).trans r
termination_by p

theorem uniform : Uniform rows (fun a b => sieve a ∧ sieve b) (fun n => 6*n+16) where
  pos := by intros;omega
  hit := fun _ _ hp hq w => sync hp hq w.1 w.2
  miss := fun _ _ hp hq => (works.updates _ _ hp hq).2

theorem exactDrop (hp : 2 ≤ p) (hq : 2 ≤ q) :
    drops rows p q ↔ ¬(sieve p ∧ sieve q) := uniform.exactDrop hp hq

theorem exactGrowth (hp : 2 ≤ p) (hq : 2 ≤ q) :
    grows rows p q ↔ ∃ a, 2 ≤ a ∧ a ≤ p ∧ sieve a ∧ sieve (p+q-a) := by
  refine ⟨?_,seek p q hp hq⟩
  intro g
  by_contra! h
  apply works.progress.noStop g (by omega)
  clear g
  have z : 1 ≤ p := by omega
  clear hp
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    rcases z.eq_or_lt with x|x
    · subst p
      rw [Nat.add_comm 1 q]
      exact ⟨6,by decide,unit rows q⟩
    have t : drops rows p q := (exactDrop x hq).mpr (by
      rintro ⟨a,b⟩
      exact h p x le_rfl a (by rwa [show p+q-p=q by omega]))
    have w := ih (p-1) (by omega) (q:=q+1) (by omega)
      (fun i a b c => by rw [show p-1+(q+1)=p+q by omega];exact h i a (by omega) c)
      (by omega)
    rw [show p-1+(q+1)=p+q by omega] at w
    exact t.trans w


theorem wrong25 : run tm (pair 14 2 25) 178=some (pair 14 27 2) :=
  sync le_rfl (by decide) (by decide) (by decide)

theorem sameEndpoints (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (grows rows p q ↔ grows Wheel57.rows p q) ∧
    (drops rows p q ↔ drops Wheel57.rows p q) :=
  ⟨(exactGrowth hp hq).trans (Wheel57.exactGrowth hp hq).symm,
   (exactDrop hp hq).trans (Wheel57.exactDrop hp hq).symm⟩

end Goldbach18.Port56.Wipe62
#print axioms Goldbach18.Port56.Wipe62.boots
#print axioms Goldbach18.Port56.Wipe62.unitAll
#print axioms Goldbach18.Port56.Wipe62.halts
#print axioms Goldbach18.Port56.Wipe62.pair_yes
#print axioms Goldbach18.Port56.Wipe62.maxWindow
#print axioms Goldbach18.Port56.Wipe62.noSpec
#print axioms Goldbach18.Port56.Wipe62.sync
#print axioms Goldbach18.Port56.Wipe62.wrong25
#print axioms Goldbach18.Port56.Wipe62.sameEndpoints
