import FlowMirror57
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow57
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55 Flow56 Finset
variable {i j k t u a b n m r s p q L x T : ℕ}


def track (t n : ℕ) := fun i : Fin n => dir (t+i.val)

def EndRun (r t n : ℕ) : Prop := ∃ i, i+1+(2*r+8)=n ∧ dir (t+i)=false ∧
    ∀ j, i < j → j < n → dir (t+j)=true

theorem retrieve (a : EndRun r t n) (b : EndRun s u n) (e : track t n=track u n) : r=s := by
  obtain ⟨i,d,h,v⟩ := a
  obtain ⟨j,f,w,l⟩ := b
  have eq (x : ℕ) (h : x<n) : dir (t+x)=dir (u+x) := congrFun e ⟨x,h⟩
  rcases lt_trichotomy i j with y|y|y
  · rw [←eq j (by omega),v j y (by omega)] at w;contradiction
  · omega
  rw [eq i (by omega),l i y (by omega)] at h;contradiction

def suffixAt (r i s n : ℕ) := later r i + (Flow56.length s i - n)

structure PairWitness (r t u n : ℕ) : Prop where
  tag : EndRun r t n
  same : track t n=track u n
  reads : word t n=word u n
  old : visit (t+n)=(.F,false)
  other : visit (u+n)=(.F,true)
  opposite : dir (t+n)=false ∧ dir (u+n)=true

theorem paired (v : Cell r i) (w : Cell s i) (e : r<s)
    (l : 2*r+9 ≤ n) (d : n ≤ Flow56.length r i) :
    PairWitness r (suffixAt r i r n) (suffixAt s i r n) n := by
  let a := Flow56.length r i-n
  have y := compare_rows v w e
  have m : a+n=Flow56.length r i := Nat.sub_add_cancel d
  have g (j : ℕ) (h : j < n) :
      visit (suffixAt r i r n + j) = visit (suffixAt s i r n + j) := by
    unfold suffixAt
    rw [Nat.add_assoc,Nat.add_assoc (later s i)]
    exact (y.same (a+j) (by omega)).1
  have z : visit (suffixAt r i r n+n)=(.F,false) := by
    rw [suffixAt,Nat.add_assoc,Nat.sub_add_cancel d,y.old]
  have b : visit (suffixAt s i r n+n)=(.F,true) := by
    rw [suffixAt,Nat.add_assoc,Nat.sub_add_cancel d,y.new]
  refine ⟨?_,?_,equal_word (fun j h => congrArg Prod.snd (g j h)),z,b,?_⟩
  · obtain ⟨u,h,f,o⟩ := dip_slot v.at_tip.slot
    rw [←v.extend] at h o
    unfold EndRun suffixAt
    refine ⟨n-(2*r+9),by omega,?_,?_⟩
    · rwa [show later r i+(Flow56.length r i-n)+(n-(2*r+9))=u by omega]
    exact fun j x t => o _ (by omega) (by omega)
  · funext j
    unfold track dir
    rw [g j j.isLt]
  · unfold dir
    rw [z,b]
    exact ⟨rfl,rfl⟩

def directionWords (x n : ℕ) :=
  (Ico x (2*x)).image fun r => track (suffixAt r r r n) n

theorem directions (z : short T) (c : pos T=k) (e : 2*x ≤ k) (p : 0<x)
    (l : 4*x+9 ≤ n) (d : n ≤ x^3) :
    (directionWords x n).card=x ∧
    ∀ r∈Ico x (2*x), PairWitness r (suffixAt r r r n) (suffixAt k r r n) n ∧
      suffixAt r r r n + n < Flow54.start k ∧ Flow54.start k ≤ suffixAt k r r n ∧
      suffixAt k r r n + n < T := by
  have y := (short_iff _).mp z
  have b := Flow54.forced y (by decide) c
  have m := Flow54.unique_echo y (Flow54.simultaneous b (by decide : 0 < 1) (by omega)).1 (by decide)
  have h : 2 ≤ x := by
    by_contra! v
    rw [show x=1 by omega] at d
    norm_num at d;omega
  have rows' (r : ℕ) (a : r∈Ico x (2*x)) :
      PairWitness r (suffixAt r r r n) (suffixAt k r r n) n ∧
      suffixAt r r r n + n < Flow54.start k ∧ Flow54.start k ≤ suffixAt k r r n ∧
      suffixAt k r r n + n < T := by
    obtain ⟨u,q⟩ := mem_Ico.mp a
    have v := diagonal (b.1.mono (show r ≤ k by omega)) (by omega)
    have w := failed b (show 0 < r by omega) (by omega)
    have f := compare_rows v w (by omega)
    have z' := (diagonal_first (b.1.mono (show r+1 ≤ k by omega)) (by omega)).2.1
    have g := baseline u
    have a' : n ≤ Flow56.length r r := by unfold Flow56.length;omega
    have old := v.endpoints.2.2
    have t : Flow54.start (r+1) ≤ Flow54.start k := Flow44.time_le (by omega)
    have j := before_alarm b (show 2 ≤ r by omega) (by omega)
    have s : Flow54.start k ≤ later k r := by unfold Flow54.start later atRow;omega
    have rise := f.rise
    unfold stamp at j
    refine ⟨paired v w (by omega) (by omega) a',?_⟩
    unfold suffixAt;omega
  refine ⟨?_,rows'⟩
  have o : Set.InjOn (fun r => track (suffixAt r r r n) n) (Ico x (2*x) : Finset ℕ) :=
    fun r a s d w => retrieve (rows' r a).1.tag (rows' s d).1.tag w
  rw [directionWords,card_image_iff.mpr o,Nat.card_Ico]
  omega

end New18.Room.Flow57
#print axioms New18.Room.Flow57.retrieve
#print axioms New18.Room.Flow57.paired
#print axioms New18.Room.Flow57.directions
