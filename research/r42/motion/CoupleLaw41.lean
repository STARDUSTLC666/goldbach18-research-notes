import CoupleVisit41
/-! An orbit criterion involving no layer number, marker tape, time limit
or auxiliary counter. Its violations, if any, have an exact ordered form. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace New18.Room.Flow41
open Head Rotor34 Finset
variable {k i j p q t : ℕ}

def flat (x : FullConf) (left right : ℕ) :=
  x.1=.P ∧ ∀ z : ℤ, x.2 z=decide (-(left:ℤ)≤z ∧ z≤right)

def tilted (t : ℕ) :=
  ∃ l r, 2≤l ∧ l<r ∧ flat (run fullStep fullBlank t) l r

lemma as_bar {x : FullConf} : flat x p (q+2) ↔ x=bar p q := by
  constructor
  · rintro ⟨y,w⟩
    refine Prod.ext y ?_
    funext z
    rw [w,bar];simp
  rintro rfl
  refine ⟨rfl,fun z => ?_⟩
  simp [bar]

lemma same_layer (u : Broken i) (v : Broken j) : i=j := by
  rcases lt_trichotomy i j with l|e|l
  · exact (u.2 (v.1 _ l)).elim
  · exact e
  exact (v.2 (u.1 _ l)).elim

lemma locate (l : 2≤p) (u : p<q+2) (g : run fullStep fullBlank t=bar p q) :
    ∃ k, Broken k ∧ p+q=2*k+4 ∧ p≤k+2 ∧ t=point k p := by
  have x : run fullStep fullBlank (t+(p+6))=fullPair (p-1) (q+1) := by
    rw [run_add,g,←solid_read,←readout_run,after_solid l,readout_pair]
  obtain ⟨_,_,r,v,_⟩ := invariant ((full_pair_iff _ _ _).mp x)
  have e : p+q=2*r+4 := by omega
  have h := bar_crossed g l e u
  exact ⟨r,h,e,by omega,identifies h l e (by omega) g⟩

theorem locations (t : ℕ) :
    tilted t ↔ ∃ k, Broken k ∧ ∃ p, 2≤p ∧ p≤k+2 ∧ t=point k p := by
  constructor
  · rintro ⟨l,r,a,b,c⟩
    obtain ⟨q,rfl⟩ : ∃ q, r=q+2 := ⟨r-2,by omega⟩
    obtain ⟨k,h,_,e,f⟩ := locate a b (as_bar.mp c)
    exact ⟨k,h,l,a,e,f⟩
  rintro ⟨k,h,p,a,b,rfl⟩
  have e : p+other k p=2*k+4 := by unfold other;omega
  exact ⟨p,other k p+2,a,by omega,as_bar.mpr
    (read_whole e (snapshots h a (by omega)).tape)⟩

theorem balance :
    FullNoRepeat ↔ ∀ t l r, 2≤l → flat (run fullStep fullBlank t) l r → r≤l := by
  constructor
  · intro z t l r a b
    by_contra! w
    obtain ⟨k,h,_⟩ := (locations t).mp ⟨l,r,a,w,b⟩
    exact h.2 ((raw_fresh.mp z (k+1)) k (by omega))
  intro z
  apply raw_fresh.mpr
  intro n
  by_contra v
  obtain ⟨k,_,h⟩ := broken_before v
  obtain ⟨l,r,a,b,c⟩ := (locations (point k 2)).mpr ⟨k,h,2,le_rfl,by omega,rfl⟩
  exact b.not_ge (z _ _ _ a c)

theorem profile (h : Broken k) (t : ℕ) :
    tilted t ↔ ∃ p, 2≤p ∧ p≤k+2 ∧ t=point k p := by
  rw [locations]
  constructor
  · rintro ⟨i,a,b⟩
    rwa [←same_layer a h]
  exact fun g => ⟨k,h,g⟩

theorem schedule_of_tilts (h : Broken k) :
    ∃ S : Finset ℕ, S.card=k+1 ∧ (∀ i, i∈S ↔ tilted i) ∧
      ∀ i∈S, ∀ j∈S, i<j → pos j<pos i := by
  have m (i : ℕ) : i∈(Icc 2 (k+2)).image (point k) ↔ tilted i := by
    rw [profile h]
    simp only [mem_image,mem_Icc,and_assoc]
    exact ⟨by rintro ⟨p,l,u,e⟩;exact ⟨p,l,u,e.symm⟩,
      by rintro ⟨p,l,u,e⟩;exact ⟨p,l,u,e.symm⟩⟩
  refine ⟨_,?_,m,?_⟩
  · have e : Set.InjOn (point k) (↑(Icc 2 (k+2)) : Set ℕ) := by
      intro x a y b z
      obtain ⟨u,v⟩ := mem_Icc.mp a
      obtain ⟨r,s⟩ := mem_Icc.mp b
      have f := (snapshots h u (by omega)).tape.2.1
      rw [z,(snapshots h r (by omega)).tape.2.1] at f
      omega
    rw [card_image_iff.mpr e,Nat.card_Icc];omega
  intro i u j v w
  obtain ⟨x,t,c,rfl⟩ := (profile h _).mp ((m i).mp u)
  obtain ⟨y,r,e,rfl⟩ := (profile h _).mp ((m j).mp v)
  have a := (snapshots h t (by omega)).tape.2.1
  have b := (snapshots h r (by omega)).tape.2.1
  rcases lt_trichotomy x y with l|z|l
  · have := ordered h (by omega : y≤2*k+2) t l
    omega
  · rw [z] at w;omega
  omega

end New18.Room.Flow41
#print axioms New18.Room.Flow41.locations
#print axioms New18.Room.Flow41.balance
#print axioms New18.Room.Flow41.schedule_of_tilts
