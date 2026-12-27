import Local41
import Seed42
import Lit42
import Blank42
/-! A spare start state alone cannot initialize this subclass.
The first two states of a valid boot would both have to be new. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Goldbach18.Mirror41.Shift
variable {k : ℕ} {M : Machine k} {a z : Fin k} (s : Shift M)

theorem no_seed (spec : Spec M a s.qO z) (hc : act M s.qC false = none)
    (links : s.familyLinks) {q : Fin k} (mem : q ∈ s.qC :: s.roles18)
    {i : ℤ} (hi : i = -1 ∨ i = 1) :
    ¬ reaches M (seed q i) (pair s.qO 2 2) := by
  intro boot
  obtain ⟨h1,h2,rfl,rfl⟩ := s.seed_only hc links mem hi boot
  exact Mirror42.no_eight spec (s.seed_to_eight h1 h2 links boot)

theorem distinct19 (hc : act M s.qC false = none) : (s.qC :: s.roles18).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,s.known.constraints.1⟩
  intro mem
  have alt : s.qC = s.qB ∨ (s.bj = true ∧ s.qC = s.qN) :=
    s.known.constraints.2 mem
  rcases alt with h|⟨hj,h⟩
  · rw [h,s.cB0] at hc
    contradiction
  · have e := s.cN1
    rw [hj] at e
    change act M s.qN false = _ at e
    rw [h,e] at hc
    contradiction

theorem marked (q a : Fin k) (r : Bool) :
    Twin33.move (blank a) true (Twin33.dir r) q = seed q (-(Twin33.dir r)) := by
  apply Prod.ext
  · rfl
  funext i
  change (if i + Twin33.dir r = 0 then true else false) = decide (i = -Twin33.dir r)
  simp [eq_neg_iff_add_eq_zero]

theorem emptyMove (q a : Fin k) (r : Bool) :
    Twin33.move (blank a) false (Twin33.dir r) q = blank q := by
  apply Prod.ext
  · rfl
  funext i
  simp [Twin33.move,blank]

theorem firstTwo (spec : Spec M a s.qO z) (hc : act M s.qC false = none)
    (links : s.familyLinks) :
    ∃ b r q, act M a false = some (b,r,q) ∧
      (q :: a :: s.qC :: s.roles18).Nodup := by
  have outside : a ∉ s.qC :: s.roles18 :=
    fun mem => s.no_blank_links hc links mem spec.boot
  obtain ⟨n,hn,h⟩ := spec.boot
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨b,r,q,e,fin⟩ := Twin33.peel h
    change act M a false = some (b,r,q) at e
    refine ⟨b,r,q,e,List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr
      ⟨outside,s.distinct19 hc⟩⟩⟩
    intro g
    rcases List.mem_cons.mp g with rfl|mem
    · apply Trace.empty_not_reaches s _ spec.boot
      cases r <;> exact Trace.ray s e []
    have pos : 0 < n := by
      by_contra! no
      have eq : n = 0 := by omega
      subst n
      change some _ = some _ at fin
      have f := congrArg (fun c : Config k => c.2 0) (Option.some.inj fin)
      cases r <;> cases b <;> cases (show false=true from f)
    cases b
    · rw [emptyMove] at fin
      exact s.no_blank_links hc links mem ⟨n,pos,fin⟩
    · rw [marked] at fin
      have side : -(Twin33.dir r) = -1 ∨ -(Twin33.dir r) = 1 := by cases r <;> decide
      exact s.no_seed spec hc links mem side ⟨n,pos,fin⟩

theorem atLeast21 (spec : Spec M a s.qO z) (hc : act M s.qC false = none)
    (U : s.leftVW s.u) (W : s.leftVW s.w) : 21 ≤ k := by
  obtain ⟨_,_,q,_,nd⟩ := s.firstTwo spec hc (s.properOnly spec hc U W)
  have bound := @Finset.card_le_univ (Fin k) _ (q :: a :: s.qC :: s.roles18).toFinset
  rw [List.toFinset_card_of_nodup nd, Fintype.card_fin] at bound
  exact bound

end Goldbach18.Mirror41.Shift
#print axioms Goldbach18.Mirror41.Shift.no_seed
#print axioms Goldbach18.Mirror41.Shift.firstTwo
#print axioms Goldbach18.Mirror41.Shift.atLeast21
