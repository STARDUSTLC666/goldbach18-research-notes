import FastCoreSkeleton

/-!
A clean-tape division core with a variable two-symbol operation at M.
The division proof is adapted from STARDUSTLC666, F13BoundaryAndIso.lean,
part 3B (Apache-2.0), and the arithmetic lemmas from R41 Restore41.
Based on Google DeepMind Cryptids Core12, CatalanMersenne16 and Goldbach19.
Changed in R44 to drop the extra control state from the hypotheses and
allow both the direct return and the detour on a pair of consecutive ones.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Goldbach18.Clean44
structure Core {k : ℕ} (M : Machine k) where
  qA : Fin k
  qB : Fin k
  qF : Fin k
  qG : Fin k
  qH : Fin k
  qI : Fin k
  qK : Fin k
  qL : Fin k
  qM : Fin k
  qN : Fin k
  qO : Fin k
  qX : Fin k
  cA0 : act M qA false = some (true,  true,  qA)
  cA1 : act M qA true  = some (true,  true,  qK)
  cB0 : act M qB false = some (false, false, qM)
  cB1 : act M qB true  = some (false, true,  qB)
  cF0 : act M qF false = some (false, true,  qF)
  cF1 : act M qF true  = some (true,  false, qM)
  cG0 : act M qG false = some (false, false, qG)
  cG1 : act M qG true  = some (true,  false, qH)
  cH0 : act M qH false = some (false, false, qH)
  cH1 : act M qH true  = some (false, false, qI)
  cI0 : act M qI false = some (false, true,  qA)
  cI1 : act M qI true  = some (true,  true,  qL)
  cK0 : act M qK false = some (true,  true,  qN)
  cK1 : act M qK true  = some (true,    true,  qX)
  cL0 : act M qL false = some (false, true,  qL)
  cL1 : act M qL true  = some (true,  true,  qF)
  cM0 : act M qM false = some (true,  false, qG)
  cN0 : act M qN false = some (false, true,  qN)
  cN1 : act M qN true  = some (false, true,  qB)
  cO1 : act M qO true  = some (true,  true,  qM)
  cX0 : act M qX false = some (false, true,  qO)
  join : ∀ l r : Bits, Run M (R qM l (true::true::r)) (R qB (false::true::l) r)

namespace Core
variable {k : ℕ} {M : Machine k} (c : Core M)

def ctr (a b : ℕ) (r : Bits) : Bits := zero b (true :: one a (false :: r))
def passR (a b s : ℕ) (r : Bits) : Bits := zero s (true :: ctr a b r)
def entryCfg (b : ℕ) (l r : Bits) : Tape k := R c.qO (false :: l) (one (b + 3) (false :: r))
def roundCfg (a b t : ℕ) (l r : Bits) : Tape k :=
  L c.qB (false :: zero (a + b + 1) (true :: one (t + 1) (false :: l))) r
def passCfg (a b s t : ℕ) (l r : Bits) : Tape k := L c.qI (one t (false :: l)) (passR a b s r)
def exitCfg (a s : ℕ) (l r : Bits) : Tape k :=
  R c.qK (one (s + 1) (false :: l)) (true :: one a (false :: r))
def atX (a s : ℕ) (l r : Bits) : Tape k :=
  R c.qX (true :: one (s + 1) (false :: l)) (one a (false :: r))

theorem entry_run (b : ℕ) (l r : Bits) :
    Run1 M (c.entryCfg b l r) (c.roundCfg 0 b 0 l r) := by
  have a := Go.stepR c.cO1 (false :: l) (true :: true :: one b (false :: r))
  have m := c.join (true :: false :: l) (one b (false :: r))
  have h := Go.sweepR c.cB1 b (false :: true :: true :: false :: l) (false :: r)
  rw [rep_push] at h
  unfold entryCfg roundCfg
  rw [Nat.zero_add]
  exact (show Run1 M _ _ from ⟨1,by decide,a⟩).trans_run (m.trans (Run.ofGo h))

theorem round_setup (a b t : ℕ) (l r : Bits) :
    Run M (c.roundCfg a b t l r) (c.passCfg 0 (a + b) 1 t l r) := by
  let L0 := true :: one (t + 1) (false :: l)
  have h1 := Go.stepL c.cB0 (false :: zero (a + b) L0) r
  have h2 := Go.stepL c.cM0 (zero (a + b) L0) (false :: r)
  have h3 := Go.sweepL c.cG0 (a + b) L0 (true :: false :: r)
  have h4 := Go.stepL c.cG1 (one (t + 1) (false :: l)) (zero (a + b) (true :: false :: r))
  have h5 := Go.stepL c.cH1 (one t (false :: l)) (true :: zero (a + b) (true :: false :: r))
  exact Run.ofGo ((((h1.plus h2).plus h3).plus h4).plus h5)

theorem pass_step (a b s t : ℕ) (l r : Bits) :
    Run M (c.passCfg a (b + 1) s (t + 1) l r) (c.passCfg (a + 1) b (s + 1) t l r) := by
  let Lt := one t (false :: l)
  let Rtail := one a (false :: r)
  have h1 := Go.stepR c.cI1 Lt (passR a (b + 1) s r)
  have h2 := Go.sweepR c.cL0 s (true :: Lt) (true :: ctr a (b + 1) r)
  have h3 := Go.stepR c.cL1 (zero s (true :: Lt)) (ctr a (b + 1) r)
  have h4 := Go.sweepR c.cF0 (b + 1) (true :: zero s (true :: Lt)) (true :: Rtail)
  have h5 := Go.stepL c.cF1 (false :: zero b (true :: zero s (true :: Lt))) Rtail
  have h6 := Go.stepL c.cM0 (zero b (true :: zero s (true :: Lt))) (true :: Rtail)
  have h7 := Go.sweepL c.cG0 b (true :: zero s (true :: Lt)) (true :: true :: Rtail)
  have h8 := Go.stepL c.cG1 (zero s (true :: Lt)) (ctr (a + 1) b r)
  have h9 := Go.sweepL c.cH0 s (true :: Lt) (true :: ctr (a + 1) b r)
  have h10 := Go.stepL c.cH1 Lt (passR (a + 1) b s r)
  exact Run.ofGo (((((((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7).plus h8).plus h9).plus h10)

theorem pass_wrap (a s t : ℕ) (l r : Bits) :
    Run M (c.passCfg a 0 s (t + 1) l r) (c.passCfg 0 a (s + 1) t l r) := by
  let Lt := one t (false :: l)
  let Lmid := zero s (true :: Lt)
  let Rtail := one a (false :: r)
  have h1  := Go.stepR c.cI1 Lt (passR a 0 s r)
  have h2  := Go.sweepR c.cL0 s (true :: Lt) (true :: true :: Rtail)
  have h3  := Go.stepR c.cL1 Lmid (true :: Rtail)
  have h4  := Go.stepL c.cF1 (true :: Lmid) Rtail
  have m := c.join Lmid Rtail
  have h9  := Go.sweepR c.cB1 a (false :: true :: Lmid) (false :: r)
  rw [rep_push] at h9
  have h10 := Go.stepL c.cB0 (false :: zero a (true :: Lmid)) r
  have h11 := Go.stepL c.cM0 (zero a (true :: Lmid)) (false :: r)
  have h12 := Go.sweepL c.cG0 a (true :: Lmid) (true :: false :: r)
  have h13 := Go.stepL c.cG1 Lmid (ctr 0 a r)
  have h14 := Go.sweepL c.cH0 s (true :: Lt) (true :: ctr 0 a r)
  have h15 := Go.stepL c.cH1 Lt (passR 0 a s r)
  have x := ((h1.plus h2).plus h3).plus h4
  have y := (((((h9.plus h10).plus h11).plus h12).plus h13).plus h14).plus h15
  exact ((Run.ofGo x).trans m).trans (Run.ofGo y)

private theorem succ_mod_lt {m e : ℕ} (h : m % e + 1 < e) : (m + 1) % e = m % e + 1 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < e by omega), Nat.mod_eq_of_lt h]

private theorem succ_mod_eq {m e : ℕ} (h : m % e + 1 = e) : (m + 1) % e = 0 := by
  rcases Nat.lt_or_ge 1 e with h1 | h1
  · rw [Nat.add_mod, Nat.mod_eq_of_lt h1, h, Nat.mod_self]
  · have he : e = 1 := by omega
    subst he
    exact Nat.mod_one _

theorem passes (e s : ℕ) (l r : Bits) (m : ℕ) : ∀ t,
    Run M (c.passCfg 0 e s (t + m) l r)
      (c.passCfg (m % (e + 1)) (e - m % (e + 1)) (s + m) t l r) := by
  induction m with
  | zero => intro t; exact Run.eq (by simp)
  | succ m ih =>
    intro t
    have ht : t + (m + 1) = t + 1 + m := by omega
    rw [ht]
    refine (ih (t + 1)).trans ?_
    have hlt : m % (e + 1) < e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    rcases Nat.lt_or_ge (m % (e + 1)) e with h | h
    · have hb : e - m % (e + 1) = (e - m % (e + 1) - 1) + 1 := by omega
      have hm : (m + 1) % (e + 1) = m % (e + 1) + 1 := succ_mod_lt (by omega)
      have e1 : e - (m % (e + 1) + 1) = e - m % (e + 1) - 1 := by omega
      rw [hm, e1, hb]
      exact c.pass_step (m % (e + 1)) (e - m % (e + 1) - 1) (s + m) t l r
    · have he : m % (e + 1) = e := by omega
      have hm : (m + 1) % (e + 1) = 0 := succ_mod_eq (by omega)
      rw [hm, he, Nat.sub_self, Nat.sub_zero]
      exact c.pass_wrap e (s + m) t l r

theorem end_exit (a s : ℕ) (l r : Bits) :
    Run M (c.passCfg a 0 s 0 l r) (c.exitCfg a s l r) := by
  have h1 := Go.stepR c.cI0 l (passR a 0 s r)
  have h2 := Go.sweepR c.cA0 s (false :: l) (true :: true :: one a (false :: r))
  have h3 := Go.stepR c.cA1 (one s (false :: l)) (true :: one a (false :: r))
  exact Run.ofGo ((h1.plus h2).plus h3)

theorem end_next (a b s : ℕ) (l r : Bits) :
    Run M (c.passCfg a (b + 1) s 0 l r) (c.roundCfg a b s l r) := by
  let Rtail := one a (false :: r)
  have h1 := Go.stepR c.cI0 l (passR a (b + 1) s r)
  have h2 := Go.sweepR c.cA0 s (false :: l) (true :: ctr a (b + 1) r)
  have h3 := Go.stepR c.cA1 (one s (false :: l)) (ctr a (b + 1) r)
  have h4 := Go.stepR c.cK0 (one (s + 1) (false :: l)) (zero b (true :: Rtail))
  have h5 := Go.sweepR c.cN0 b (true :: one (s + 1) (false :: l)) (true :: Rtail)
  have h6 := Go.stepR c.cN1 (zero b (true :: one (s + 1) (false :: l))) Rtail
  have h7 := Go.sweepR c.cB1 a (false :: zero b (true :: one (s + 1) (false :: l))) (false :: r)
  have h := (((((h1.plus h2).plus h3).plus h4).plus h5).plus h6).plus h7
  rw [rep_push, rep_add, show a + 1 + b = a + b + 1 by omega] at h
  exact ⟨1 + s + 1 + 1 + b + 1 + a, h⟩

theorem round_exit (a b t : ℕ) (l r : Bits) (h : t % (a + b + 1) = a + b) :
    Run M (c.roundCfg a b t l r) (c.exitCfg (a + b) (t + 1) l r) := by
  refine (c.round_setup a b t l r).trans ?_
  have hp := c.passes (a + b) 1 l r t 0
  rw [Nat.zero_add, h, Nat.sub_self, Nat.add_comm 1 t] at hp
  exact hp.trans (c.end_exit (a + b) (t + 1) l r)

theorem round_next (a b t : ℕ) (l r : Bits) (h : t % (a + b + 1) < a + b) :
    Run M (c.roundCfg a b t l r)
      (c.roundCfg (t % (a + b + 1)) (a + b - t % (a + b + 1) - 1) (t + 1) l r) := by
  refine (c.round_setup a b t l r).trans ?_
  have hp := c.passes (a + b) 1 l r t 0
  have hb : a + b - t % (a + b + 1) = (a + b - t % (a + b + 1) - 1) + 1 := by omega
  rw [Nat.zero_add, hb, Nat.add_comm 1 t] at hp
  exact hp.trans (c.end_next _ _ _ l r)

private theorem dvd_iff_mod (e t : ℕ) : (e + 1) ∣ (e + t + 2) ↔ t % (e + 1) = e := by
  have h1 : e + t + 2 = (t + 1) + (e + 1) := by omega
  rw [h1, Nat.dvd_add_self_right]
  have hlt : t % (e + 1) < e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  constructor
  · intro h
    have h0 : (t + 1) % (e + 1) = 0 := Nat.mod_eq_zero_of_dvd h
    rcases Nat.lt_or_ge (t % (e + 1)) e with hl | hl
    · have hm : (t + 1) % (e + 1) = t % (e + 1) + 1 := succ_mod_lt (by omega)
      omega
    · omega
  · intro h
    exact Nat.dvd_of_mod_eq_zero (succ_mod_eq (by omega))

private theorem mod_lt_of_not_dvd (e t : ℕ) (h : ¬ (e + 1) ∣ (e + t + 2)) : t % (e + 1) < e := by
  have hlt : t % (e + 1) < e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  have hne : t % (e + 1) ≠ e := fun h' => h ((dvd_iff_mod e t).2 h')
  omega

theorem rounds (e : ℕ) : ∀ (a b t : ℕ) (l r : Bits), a + b = e →
    ∃ j, j ≤ e ∧ (j + 1) ∣ (e + t + 2) ∧ (∀ i, j < i → i ≤ e → ¬ (i + 1) ∣ (e + t + 2)) ∧
      Run M (c.roundCfg a b t l r) (c.exitCfg j (e + t + 1 - j) l r) := by
  induction e with
  | zero =>
    intro a b t l r hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    refine ⟨0, Nat.le_refl 0, Nat.one_dvd _, fun i h1 _ => absurd h1 (by omega), ?_⟩
    have h := c.round_exit 0 0 t l r (Nat.mod_one t)
    have hs : 0 + t + 1 - 0 = t + 1 := by omega
    rw [hs]; exact h
  | succ e ih =>
    intro a b t l r hab
    by_cases hd : (e + 1 + 1) ∣ (e + 1 + t + 2)
    · have hmod : t % (a + b + 1) = a + b := by rw [hab]; exact (dvd_iff_mod (e + 1) t).1 hd
      have h := c.round_exit a b t l r hmod
      rw [hab] at h
      refine ⟨e + 1, Nat.le_refl _, hd, fun i h1 h2 => absurd h1 (by omega), ?_⟩
      have hs : e + 1 + t + 1 - (e + 1) = t + 1 := by omega
      rw [hs]; exact h
    · have hlt : t % (a + b + 1) < a + b := by rw [hab]; exact mod_lt_of_not_dvd (e + 1) t hd
      have h := c.round_next a b t l r hlt
      rw [hab] at h hlt
      obtain ⟨j, hj, hjd, hmax, hrun⟩ :=
        ih (t % (e + 1 + 1)) (e + 1 - t % (e + 1 + 1) - 1) (t + 1) l r (by omega)
      have hm : e + (t + 1) + 2 = e + 1 + t + 2 := by omega
      have hs : e + (t + 1) + 1 - j = e + 1 + t + 1 - j := by omega
      rw [hm] at hjd hmax; rw [hs] at hrun
      refine ⟨j, by omega, hjd, ?_, h.trans hrun⟩
      intro i h1 h2
      rcases Nat.lt_or_ge i (e + 1) with h3 | h3
      · exact hmax i h1 (by omega)
      · have hi : i = e + 1 := by omega
        subst hi; exact hd

theorem toX (a s : ℕ) (l r : Bits) : Run M (c.exitCfg a s l r) (c.atX a s l r) :=
  Run.ofGo (Go.stepR c.cK1 _ _)

theorem fast (b : ℕ) (l r : Bits) :
    ∃ j, j ≤ b ∧ (j + 1) ∣ (b + 2) ∧ (∀ i, j < i → i ≤ b → ¬ (i + 1) ∣ (b + 2)) ∧
      Run1 M (c.entryCfg b l r) (c.atX j (b + 1 - j) l r) := by
  obtain ⟨j, hj, hd, hm, hr⟩ := c.rounds b 0 b 0 l r (Nat.zero_add b)
  exact ⟨j, hj, hd, hm, (c.entry_run b l r).trans_run (hr.trans (c.toX _ _ l r))⟩

theorem prime (b : ℕ) (hp : (b + 2).Prime) (l r : Bits) :
    Run1 M (c.entryCfg b l r)
      (R c.qO (false :: true :: one (b + 2) (false :: l)) r) := by
  obtain ⟨j, hj, hd, _, hr⟩ := c.fast b l r
  have h1 : j + 1 = 1 ∨ j + 1 = b + 2 := (Nat.dvd_prime hp).1 hd
  have hj0 : j = 0 := by omega
  subst hj0
  rw [Nat.sub_zero] at hr
  exact hr.trans_run (Run.ofGo (Go.stepR c.cX0 _ _))

theorem compositeDivisor (b : ℕ) (hc : ¬ (b + 2).Prime) (l r : Bits) :
    ∃ j s, j + s = b ∧ j + 2 ≤ s ∧ (j + 2) ∣ (b + 2) ∧
      Run1 M (c.entryCfg b l r) (c.atX (j + 1) s l r) := by
  obtain ⟨i, hi, hd, hmax, hr⟩ := c.fast b l r
  have pos : 0 < i := by
    by_contra h
    apply hc
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun d hd_lt hd_dvd => ?_⟩
    have dn : d ≠ 0 := by
      rintro rfl
      have := Nat.eq_zero_of_zero_dvd hd_dvd; omega
    by_contra ne
    apply hmax (d - 1) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)]
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have le : (j + 2) * 2 ≤ b + 2 := by
    obtain ⟨m, hm⟩ := hd
    have hm2 : 2 ≤ m := by
      by_contra h
      interval_cases m <;> simp at hm
      omega
    exact le_trans (Nat.mul_le_mul_left (j + 2) hm2) hm.ge
  exact ⟨j, b + 1 - (j + 1), by omega, by omega, hd, hr⟩

end Core
end Goldbach18.Clean44
#print axioms Goldbach18.Clean44.Core.prime
#print axioms Goldbach18.Clean44.Core.compositeDivisor
