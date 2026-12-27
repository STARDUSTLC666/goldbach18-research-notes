import SignalGap42
/-! Timing and scope of the limitation. If the blank is fresh, any
fixed observation rectangle is realized along the genuine orbit and
also along a nearby artificial orbit heading into a first two-cycle. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace New18.Room.Probe42
open Head Fork41 Orbit31 Rotor34

theorem guard_iff : Nonempty (Guard Unit) ↔ FullNoRepeat := by
  constructor
  · rintro ⟨G⟩
    exact G.fresh
  intro h
  refine ⟨⟨fun _ => Reach,⟨(),0,rfl⟩,?_,?_⟩⟩
  · rintro a x ⟨t,rfl⟩
    exact ⟨1,(),by decide,t+1,rfl⟩
  rintro a x ⟨t,rfl⟩ e
  exact h t (t+2) (by omega) e.1.symm

theorem same_window (fresh : FullNoRepeat) (B R T : ℕ) :
    ∃ t k y, T≤t ∧ B+R<k ∧ ¬Reach y ∧
      signal (run fullStep y k) ∧ firstLocked y (k+20) ∧
      (∀ u, ¬signal (run fullStep fullBlank u)) ∧
      (∀ i≤B, (run fullStep fullBlank (t+i)).1=(run fullStep y i).1 ∧
        drift fullBlank (t+i)=drift fullBlank t+drift y i ∧
        ∀ z : ℤ, -(R:ℤ)≤z → (run fullStep fullBlank (t+i)).2 z=(run fullStep y i).2 z) ∧
      (∀ z : ℤ, y.2 z≠(run fullStep fullBlank t).2 z ↔ z= -(k:ℤ)) := by
  let k := T+B+R+1
  have g := raw_fresh.mp fresh k
  obtain ⟨t,x,y,e,d,r,s,f,_,_,v⟩ := genuine g (by unfold k;omega)
  have l := speed t
  have a : B+R<k := by unfold k;omega
  have b : T≤t := by unfold k at *;omega
  refine ⟨t,k,y,b,a,r,s,f,?_,?_,?_⟩
  · exact fun u q => repeat_iff_signal.mpr ⟨u,q⟩ fresh
  · intro i p
    obtain ⟨w,h,n,m⟩ := v i (by omega)
    rw [run_add,drift_join,e]
    refine ⟨w,by rw [h,n],?_⟩
    intro z j
    exact (not_ne_iff.mp (mt (m z).mp (by omega))).symm
  intro z
  rw [e]
  simpa only [run,Nat.cast_zero,zero_sub] using (v 0 (Nat.zero_le _)).2.2.2 z
end New18.Room.Probe42
#print axioms New18.Room.Probe42.guard_iff
#print axioms New18.Room.Probe42.same_window
