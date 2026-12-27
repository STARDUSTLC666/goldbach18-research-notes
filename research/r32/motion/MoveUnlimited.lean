import MoveAdaptive
import PairStamp
/-! Pairs at any positive gap occur from off-cycle starts.
If a first failure exists, the last LLRR prior to the trap
supplies both parities, even at arbitrarily large gaps. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 12000
namespace New18.Motion
open Tick Checkpoint Control
variable {k i : ℕ}

def finalD (q : ℕ) :=
  L .D [false] (false::(w 3 ++ false::rtape q))

theorem near_end (bad : FirstBad (2*k+4)) :
    ∃ t, run step blank t=finalD (2*k+2) ∧ schedule (k+1)=t+14 := by
  let q := 2*k+2
  have eq : 2+q=2*k+4 := by unfold q;omega
  have f : FirstBad (2+q) := by rwa [eq]
  have l : 2≤q := by unfold q;omega
  have m : ¬q.Prime := fun h => f.2.2.1 ⟨2,q,Nat.prime_two,h,rfl⟩
  obtain ⟨s,b⟩ := sufficient (valid_of_bad (by decide : 1≤2) l f)
  rw [←at_pair] at b
  have v := (block_time [false] (rtape q) 2 (by decide)).1 Nat.prime_two
  obtain ⟨c,e,h⟩ := (block_time (ltape 2) (z 2) q l).2 m
  have u := Tick.rewind_right 2 (key q) c
  rw [e] at u
  have a := Tick.join (Tick.join (Tick.join (Tick.join (show At blank _ s from b) v) (Tick.second 2 q)) h) u
  refine ⟨_,a,?_⟩
  apply unique_time (p:=1) (q:=2*k+3)
  · exact (full_pair_iff _ _ _).mpr (at_bad bad)
  exact (full_pair_iff _ _ _).mpr (Tick.join a (Tick.descend 1 q))

lemma reach_E (q : ℕ) : run step (finalD q) 10 =
    L .E (true::true::[false]) (w 1 ++ false::rtape (q+1)) := by
  let p := 1
  change At (finalD q) (L .E (true::true::[false]) (w 1 ++ false::rtape (q+1))) (1+(1+(p+1+1+(1+(1+(p+1+1))))))
  apply Tick.join (Tick.into (s:=.D) (a:=false) (b:=false) (t:=.O) rfl []
    (false::(w (p+1+1) ++ false::rtape q)))
  apply Tick.join (Tick.into (s:=.O) (a:=false) (b:=false) (t:=.C) rfl [false]
    (w (p+1+1) ++ false::rtape q))
  apply Tick.join (Tick.east .C rfl (p+1+1) (z 2) (false::rtape q))
  apply Tick.join (Tick.back (s:=.C) (a:=false) (b:=true) (t:=.P) rfl (ltape (p+1)) (rtape q))
  apply Tick.join (Tick.back (s:=.P) (a:=true) (b:=false) (t:=.R) rfl (ltape p) (true::rtape q))
  apply Tick.join (Tick.west .R rfl (p+1) (z 2) (false::rtape (q+1)))
  exact (Tick.into (s:=.R) (a:=false) (b:=true) (t:=.E) rfl [false]
    (w (p+1) ++ false::rtape (q+1)))

theorem final_run (bad : FirstBad (2*k+4)) (a : Bool) :
    ∃ s, s+1≤schedule (k+1) ∧ schedule (k+1)≤s+4 ∧ move s=a ∧ move (s+1)=a := by
  obtain ⟨t,h,e⟩ := near_end bad
  have v : run step blank (t+10) = L .E (true::true::[false]) (w 1 ++ false::rtape (2*k+2+1)) := by rw [run_add,h,reach_E]
  have c (m : ℕ) : move (t+10+m) = goDir (run step (L .E (true::true::[false])
      (w 1 ++ false::rtape (2*k+2+1))) m) := by
    rw [direction_ok,direction,run_add,v]
    rfl
  cases a
  · exact ⟨t+10,by omega,by omega,(c 0).trans rfl,(c 1).trans rfl⟩
  exact ⟨t+12,by omega,by omega,(c 2).trans rfl,(c 3).trans rfl⟩

theorem unlimited (hi : 0<i) (a b : Bool) :
    ∃ s, ¬alarm s ∧ move s=a ∧ move (s+i)=b := by
  by_cases short : i≤4
  · obtain ⟨s,o,x,y,_⟩ := huge_triples hi (by decide : 0<1) (by omega) a b true
    exact ⟨s,o,x,y⟩
  by_cases g : GB
  · obtain ⟨s,o,x,y,_⟩ := all_spacings.mp (full_equivalence.mpr g) i 1 hi (by decide) a b true
    exact ⟨s,o,x,y⟩
  obtain ⟨n,f⟩ := exists_first_bad g
  have := f.1
  have := f.2.1
  obtain ⟨k,rfl⟩ : ∃ k, n=2*k+4 := ⟨(n-4)/2,by omega⟩
  obtain ⟨s,l,u,x,y⟩ := final_run f a
  have off (r : ℕ) (e : r≤schedule (k+1)) : ¬alarm r := by
    intro z
    obtain ⟨j,o,v⟩ := (revisit r).mp z
    apply safe_before_O ordinary_checked o e _ ((full_repeat_iff _ _).mp v)
    rw [at_bad f]
    rfl
  have w := ((alarm_iff (s+i)).mpr ⟨k,f,by omega⟩).1
  by_cases q : move (s+i)=b
  · exact ⟨s,off _ (by omega),x,q⟩
  refine ⟨s+1,off _ l,y,?_⟩
  rw [show s+1+i=s+i+1 by omega]
  suffices ∀ x y z : Bool, x≠y → x≠z → y=z from this _ _ _ w q
  decide

theorem two_adaptive (i : Bool → ℕ) (pos : ∀ a, 0<i a)
    (f : Bool → Bool → Prop)
    (ok : ∀ t, f (move t) (move (t+i (move t))) → alarm t) :
    ∀ a b, ¬f a b := by
  intro a b h
  obtain ⟨t,off,x,y⟩ := unlimited (pos a) a b
  exact off (ok _ (by rwa [x,y]))
end New18.Motion
#print axioms New18.Motion.final_run
#print axioms New18.Motion.unlimited
#print axioms New18.Motion.two_adaptive
