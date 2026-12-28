import Cap77
/-! Admission criteria for the row controller with the same two outlets. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Recover.Flex

/-- A pair below the starting right value would be skipped. -/
def NoShort (n q : ℕ) : Prop :=
  ∀ i j : ℕ, i.Prime → j.Prime → i+j=n → q≤j

/-- The first complete split. The cap 9 is used to establish the
two look-back invariants for the failure proof. -/
def Window (n : ℕ) (x y : Bits) (z : Tape 17) : Prop :=
  ∃ p u k : ℕ, 3≤p ∧ 2≤u ∧ u+k≤9 ∧ p+(u+k)=n ∧ NoShort n (u+k) ∧
    z=entry p u k x (false::false::y)

def Ready (slot : Slot) (n : ℕ) (x y : Bits) (z : Tape 17) : Prop :=
  ∃ w, Run (table slot) z w ∧ Window n x y w

variable (slot : Slot) (l r : Bits) {p n u k a b q : ℕ} {z : Tape 17}

theorem openWindow (hp : 4≤p) (hu : 1≤u) (hi : u+k≤8) (sum : p+(u+k)=n)
    (ok : NoShort n (u+k+1)) (g : Opening p l (code u k (false::false::r)) z) :
    Ready slot n l r z := by
  refine ⟨entry (p-1) (u+1) k l (false::false::r), (launch slot l _ hp g).run,
    p-1,u+1,k,by omega,by omega,by omega,by omega,?_,rfl⟩
  rwa [show u+1+k=u+k+1 by omega]

/-- A zero-length first part is permissible when the next left
number is composite. This also admits an entirely blank right suffix. -/
theorem admitEmpty (hp : 5≤p) (hi : k≤7) (sum : p+k=n) (bad : ¬(p-1).Prime)
    (ok : NoShort n (k+2)) (g : Opening p l (code 0 k (false::false::r)) z) :
    Ready slot n l r z := by
  have t : Run (table slot) z (entry (p-1) 1 k l (false::false::r)) :=
    (launch slot l _ (by omega) g).run
  have s := left slot (by omega : 2≤p-1) bad 1 k l (false::false::r)
  refine ⟨_,t.trans (Run.ofGo s),p-1-1,2,k,by omega,by omega,by omega,by omega,?_,rfl⟩
  rwa [Nat.add_comm 2 k]

theorem winReady (large : 6≤n) (even : n%2=0) (ready : Ready slot n l r z)
    (h : Protected n) : Found slot l r n z := by
  obtain ⟨w,g,p,u,k,hp,hu,_,sum,safe,rfl⟩ := ready
  obtain ⟨a,b,ha,hb,rfl,eligible⟩ := h
  have ub := safe a b ha hb rfl
  have := ha.two_le
  have := hb.two_le
  have ha' := ha.eq_two_or_odd
  have hb' := hb.eq_two_or_odd
  obtain ⟨i,j,pi,pj,e,s⟩ := clearTo slot l r ha hb (by omega) even eligible
    (p:=p) (u:=u) (k:=k) (by omega) sum (by omega) (by omega) (by intros;omega)
  exact ⟨i,j,pi,pj,e,g.trans_run1 s⟩

theorem loseReady (ready : Ready slot n l r z)
    (miss : ¬Protected n) : Failed slot z := by
  obtain ⟨w,g,p,u,k,hp,hu,hi,sum,_,rfl⟩ := ready
  obtain ⟨x,t,s,b⟩ := down slot l (false::false::r) miss hp sum (by omega)
    (by omega) (by intros;omega) (by intros;omega)
  exact ⟨x,g.trans t,s,b⟩

/-- Output on the unfilled table. -/
def Finish (x : Tape 17) (s : Fin 17) : Prop :=
  ∃ t v, run rowTable (view x) t=some v ∧ step rowTable v=none ∧ v.1=s

theorem oneExit (x : Tape 17) (s s' : Fin 17) (f : Finish x s) (g : Finish x s') :
    s=s' := by
  have le {v w : Config 17} {t u : ℕ}
      (h : run rowTable (view x) t=some v) (d : step rowTable v=none)
      (k : run rowTable (view x) u=some w) : u≤t := by
    by_contra! ht
    have gone : run rowTable (view x) (t+1)=none := by
      change (run rowTable _ t).bind _=none
      rw [h,Option.bind_some,d]
    rw [show u=t+1+(u-(t+1)) by omega,run_add,gone] at k
    contradiction
  obtain ⟨i,v,h,p,rfl⟩ := f
  obtain ⟨j,w,k,q,rfl⟩ := g
  have eq := Nat.le_antisymm (le k q h) (le h p k)
  subst j
  rw [Option.some.inj (h.symm.trans k)]

theorem exactReady (large : 6≤n) (even : n%2=0) (ready : Ready none n l r z) :
    (Finish z 16 ↔ Protected n) ∧ (Finish z 4 ↔ ¬Protected n) := by
  have yes (h : Protected n) : Finish z 16 := by
    obtain ⟨a,b,_,_,_,t,_,g⟩ := winReady none l r large even ready h
    exact ⟨t,_,iterate_sound g,rfl,rfl⟩
  have no (h : ¬Protected n) : Finish z 4 := by
    obtain ⟨x,⟨t,g⟩,hs,hb⟩ := loseReady none l r ready h
    refine ⟨t,_,iterate_sound g,?_,hs⟩
    obtain ⟨s,x,v,y⟩ := x
    dsimp only at hs hb
    subst s;subst v;rfl
  have ne : (16 : Fin 17) ≠ 4 := by decide
  exact ⟨⟨fun h => Classical.byContradiction fun d => ne (oneExit _ _ _ h (no d)),yes⟩,
    ⟨fun h g => ne (oneExit _ _ _ (yes g) h),no⟩⟩

theorem ordinary (large : 6≤n) (even : n%2=0) (ok : n%6≠4) (ready : Ready none n l r z) :
    (Finish z 16 ↔ SplitExists n) ∧ (Finish z 4 ↔ ¬SplitExists n) := by
  have e : Protected n ↔ SplitExists n :=
    (decideRow l r (by omega) even).1.symm.trans
      (twoResidues l r (by omega) even ok).1
  have g := exactReady l r large even ready
  rwa [e] at g

end TM17.Recover.Flex
#print axioms TM17.Recover.Flex.openWindow
#print axioms TM17.Recover.Flex.admitEmpty
#print axioms TM17.Recover.Flex.winReady
#print axioms TM17.Recover.Flex.loseReady
#print axioms TM17.Recover.Flex.exactReady
#print axioms TM17.Recover.Flex.ordinary

