import FreePort
import TapeWindow
/-! All targets of a prime first component lie strictly after the first
trial-division port. This conclusion allows arbitrary intermediate states. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace SesameDown.Window
open Penultimate
variable {k : ℕ} {M : Machine k} {p q r s n t : ℕ} (c : Penultimate M)

def Trial (p n : ℕ) : Prop :=
  Go M n (c.entryCfg p [] []) (R c.qD (one p [false]) [false])

theorem exists_trial (hp : p.Prime) : ∃ n, 0 < n ∧ Trial c p n := c.prime p hp [] []

private lemma trial_width (p : ℕ) :
    width (c.entryCfg p [] []) = width (R c.qD (one p [false]) [false]) := by
  change 0+(one p [false]).length=(one p [false]).length+0
  omega

private lemma app_one (n : ℕ) (l r : Bits) :
    one n l ++ r = one n (l++r) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons true) ih

private lemma initial (p q : ℕ) :
    view (extend (c.entryCfg p [] []) (one (q+1) [])) = pair c.qO p q := by
  rw [←view_pairTape (e:=c.qO) (p:=p) (q:=q) allZero_nil allZero_nil]
  change view (⟨c.qO,[],true,one p [false] ++ one (q+1) []⟩ : Tape k) = _
  rw [app_one]
  rfl

private lemma finish (hp : p.Prime) (q : ℕ) :
    view (extend (R c.qD (one p [false]) [false]) (one (q+1) [])) =
      first c.qD c.qE p q := by
  apply Prod.ext
  · simp [view,extend,R,first,hp]
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [first,decide_eq_true_eq,hp.minFac_eq,Nat.div_self hp.pos]
  cases i with
  | negSucc j =>
    change (rep true p (rep false 1 []))[j]?.getD false = true ↔ _
    simp [read_rep]
    omega
  | ofNat j =>
    rw [show Int.ofNat j = (j:ℤ) from rfl]
    cases j with
    | zero =>
      change false=true ↔ _
      exact iff_of_false (by decide) (by omega)
    | succ j =>
      change (rep true (q+1) [])[j]?.getD false = true ↔ _
      simp [read_rep];omega

theorem trial_replay (hp : p.Prime) (f : Trial c p n) (q : ℕ) :
    run M (pair c.qO p q) n = some (first c.qD c.qE p q) := by
  rw [←initial c p q, ←finish c hp q]
  exact iterate_sound ((static f).2 (trial_width c p) _)

variable (rules : pairRules M c.qO)
include rules

theorem trial_split (hp : p.Prime) (hq : 2 ≤ q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (f : Trial c p n) (pos : 0 < t) :
    run M (pair c.qO p q) t = some (pair c.qO r s) ↔
    ∃ v, 0 < v ∧ t=n+v ∧ run M (first c.qD c.qE p q) v = some (pair c.qO r s) := by
  constructor
  · intro path
    have strong : n < t := by
      by_contra! early
      obtain ⟨m,g,h⟩ := static_prefix f (trial_width c p) early
      have replay (u : ℕ) :
          run M (pair c.qO p (q+u)) t = some (view (extend m (one (q+u+1) []))) := by
        rw [←initial c p (q+u)]
        exact iterate_sound ((static g).2 h _)
      have eq := Option.some.inj ((replay 0).symm.trans path)
      have stable : Stable M c.qO p q r s := by
        refine ⟨0, fun d _ => ⟨t,pos,?_⟩⟩
        rw [replay,tail_unique (tail_view m q) (pair_tail c.qO r s) eq d]
      have good := stable_clear (kernel_laws c rules) hp.pos hq hr hs stable
      exact good.2.2 p good.2.1 le_rfl hp
    refine ⟨t-n,by omega,by omega,?_⟩
    rw [show t=n+(t-n) by omega,run_add,trial_replay c hp f] at path
    exact path
  rintro ⟨v,_,rfl,g⟩
  rw [run_add,trial_replay c hp f]
  exact g

theorem trial_shift (hp : p.Prime) (hq : 2 ≤ q) (f : Trial c p n) (pos : 0 < t)
    (path : run M (pair c.qO p q) t = some (pair c.qO (p-1) (q+1))) :
    n+p+2*q+4 ≤ t := by
  have := hp.two_le
  obtain ⟨v,_,e,g⟩ :=
    (trial_split c rules hp hq (r:=p-1) (s:=q+1) (by omega) (by omega) f pos).mp path
  have := port_shift c rules hp hq g
  omega

theorem trial_merge (hp : p.Prime) (hq : 2 ≤ q) (f : Trial c p n) (pos : 0 < t)
    (path : run M (pair c.qO p q) t = some (pair c.qO (p+q) 2)) :
    n+p+2*q+7 ≤ t := by
  obtain ⟨v,_,e,g⟩ :=
    (trial_split c rules hp hq (r:=p+q) (s:=2) (by omega) le_rfl f pos).mp path
  have := port_merge c rules hp hq g
  omega

end SesameDown.Window
#print axioms SesameDown.Window.trial_replay
#print axioms SesameDown.Window.trial_split
#print axioms SesameDown.Window.trial_shift
#print axioms SesameDown.Window.trial_merge
