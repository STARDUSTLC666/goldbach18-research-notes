import SignalExact42
/-! Exact one-cell shadowing of a genuine successful prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace New18.Room.Probe42
open Head Rotor34 Fork41 Orbit31
variable {x y : FullConf} {k m t i : ℕ}

theorem incompatible (g : gap k x) (p : 0<k) (a : Reach x)
    (m : ℕ) (l : 0<m) : ¬Word x m := by
  obtain ⟨t,rfl⟩ := a
  intro f
  have b : Hit fullBlank t m := ⟨l,f⟩
  have e := (right_tail b k).mp g.2
  have r := (right_tail b (k-1)).mpr (by omega)
  rw [show ((k-1:ℕ):ℤ)+1=k by omega,g.1] at r
  contradiction

theorem artificial (h : corridor k x) (g : gap k x) (p : 0<k)
    (l : 0<m) : ¬Reach (carve x m) := by
  have a : gap k (carve x m) := by
    rw [gap,other_side h l _ (by omega),other_side h l _ (by omega)]
    exact g
  exact fun b => incompatible a p b m l (forced h.1)

theorem backwards (s : x.1=.D) (a : ∀ j<k, x.2 (-(j:ℤ))=true)
    (l : i≤k) :
    run fullStep x i=(if i=0 then .D else .Q,fun z => x.2 (z-i)) ∧
      drift x i= -(i:ℤ) := by
  by_cases u : i=0
  · subst i
    simp [run,drift]
    exact Prod.ext s rfl
  rw [ite_eq_right u]
  have b : bar (Landing x i) i := by
    intro j p v
    change x.2 ((j:ℤ)-i)=true
    rw [show (j:ℤ)-i= -((i-j:ℕ):ℤ) by omega]
    exact a _ (by omega)
  obtain ⟨v,w⟩ := (reverse_sweep rfl (by omega : 0 < i) b).mpr (.inl (landing_back s i))
  exact ⟨v,west_move w⟩

theorem shadow (h : corridor k x) (p : 0<k) (l : i≤k) :
    let a := run fullStep x i
    let b := run fullStep (carve x k) i
    a.1=b.1 ∧ drift x i= -(i:ℤ) ∧ drift (carve x k) i= -(i:ℤ) ∧
      ∀ z : ℤ, b.2 z≠a.2 z ↔ z=(i:ℤ)-k := by
  obtain ⟨a,d⟩ := backwards h.1 (fun j l => (h.2 j).mpr (by omega)) l
  have e := backwards (x:=carve x k) h.1 (fun j z => (carved x k j).mpr (.inl z)) l
  dsimp only
  rw [a,e.1]
  refine ⟨rfl,d,e.2,?_⟩
  intro z
  change (carve x k).2 (z-i) ≠ x.2 (z-i) ↔ _
  rw [one_bit h p]
  omega

theorem branches (h : corridor k x) (p : 0<k) :
    (run fullStep x (k+1)).1=.Q ∧ (run fullStep (carve x k) (k+1)).1=.D := by
  have a := backwards (k:=k+1) h.1 (fun j l => (h.2 j).mpr (by omega)) le_rfl
  have b := (corners h (m:=k) p).1
  exact ⟨by rw [a.1,ite_eq_right (by omega : k+1≠0)],b.2.1⟩

theorem genuine (g : Good k) (p : 0<k) :
    ∃ t x y, run fullStep fullBlank t=x ∧ pos t=2*(k:ℤ)+3 ∧
      ¬Reach y ∧ signal (run fullStep y k) ∧ firstLocked y (k+20) ∧
      (run fullStep x (k+1)).1=.Q ∧ (run fullStep y (k+1)).1=.D ∧
      ∀ i≤k, (run fullStep x i).1=(run fullStep y i).1 ∧
        drift x i= -(i:ℤ) ∧ drift y i= -(i:ℤ) ∧
        ∀ z : ℤ, (run fullStep y i).2 z≠(run fullStep x i).2 z ↔ z=(i:ℤ)-k := by
  obtain ⟨t,d,h,r⟩ := enters g p
  obtain ⟨b,v⟩ := corners h p
  obtain ⟨l,e⟩ := branches h p
  exact ⟨t,_,_,rfl,d,artificial h r p p,b,v,l,e,fun _ u => shadow h p u⟩

end New18.Room.Probe42
#print axioms New18.Room.Probe42.artificial
#print axioms New18.Room.Probe42.shadow
#print axioms New18.Room.Probe42.genuine
