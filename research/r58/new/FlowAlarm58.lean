import FlowSensor58
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow58
open Head Rotor34 Flow41 Orbit31 Control Contact36
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}


def Launch (k t : ℕ) := Flow54.Opening t (2*k+2) ∧ pos t=k

lemma launch (g : Good k) : Launch k (Flow54.start k) :=
  ⟨Flow54.opening (Flow54.beginning g).config (by omega),(Flow54.beginning g).head⟩

theorem source (y : Launch k t) : Good k ∧ t=Flow54.start k := by
  obtain ⟨_,w,a,_⟩ := Flow54.decode y.1 y.2
  obtain ⟨_,_,j,b,g,_⟩ := Flow41.invariant w.config
  have u : Good k := by rwa [show k=j by omega]
  exact ⟨u,Flow54.recover y.1 (launch u).1 (y.2.trans (launch u).2.symm)⟩

theorem overload (y : Launch k t) :
    (∃ n, k < pulse ((k:ℤ)-1) t n) ↔ Broken k := by
  obtain ⟨g,rfl⟩ := source y
  constructor
  · rintro ⟨n,h⟩
    refine ⟨g,fun w => ?_⟩
    obtain ⟨r,a,b,_,d⟩ := successful (g.next w)
    have := d.1 n;omega
  intro b
  obtain ⟨n,h⟩ := (failed b).2
  exact ⟨n,by rw [h _ le_rfl];omega⟩

theorem alarm (y : Launch k t) :
    (∃ n, k < pulse ((k:ℤ)-1) t n) ↔
    (∃ T, Flow54.short T ∧ pos T=k) := by
  rw [overload y]
  constructor
  · intro b
    have e := Flow54.simultaneous b (by decide : 0 < 1) (not_early b)
    exact ⟨_,(Flow54.short_iff _).mpr e.1,(Flow56.failed b (by decide : 0 < 1)
      (by have := not_early b;omega)).real.head⟩
  rintro ⟨T,z,c⟩
  exact Flow54.forced ((Flow54.short_iff _).mp z) (by decide) c

theorem one_square : FullNoRepeat ↔ ∀ k t, Launch k t → ∀ n,
    pulse ((k:ℤ)-1) t n ≤ k := by
  constructor
  · intro h k t v n
    exact le_of_not_gt fun y => ((overload v).mp ⟨n,y⟩).2 (raw_fresh.mp h (k+1) k (by omega))
  intro h
  apply raw_fresh.mpr
  intro k
  by_contra e
  obtain ⟨r,_,b⟩ := broken_before e
  obtain ⟨n,y⟩ := (overload (launch b.1)).mpr b
  exact y.not_ge (h r _ (launch b.1) n)

theorem clocked : FullNoRepeat ↔ ∀ k n : ℕ, pulse ((k:ℤ)-1) (Flow54.start k) n ≤ k := by
  constructor
  · intro h k
    exact one_square.mp h k _ (launch (raw_fresh.mp h k))
  intro h
  apply one_square.mpr
  intro k t y
  rw [(source y).2]
  exact h k

end New18.Room.Flow58
#print axioms New18.Room.Flow58.source
#print axioms New18.Room.Flow58.overload
#print axioms New18.Room.Flow58.alarm
#print axioms New18.Room.Flow58.one_square
#print axioms New18.Room.Flow58.clocked
