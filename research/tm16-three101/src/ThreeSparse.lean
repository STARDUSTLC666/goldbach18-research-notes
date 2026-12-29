import ThreeLimit
import Mathlib.Data.Nat.Find
/-! The initial infinite stream is completely specified by the row index.
It contains neither solutions nor any primality information. Its first
counterexample, if one exists, is the only source of a halting event. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Three
variable {k n t : ℕ}

def Bad (n : ℕ) :=
  4≤n ∧ Even n ∧ ∀ p q : ℕ, p.Prime → q.Prime → p+q≠n

def First (k : ℕ) := ¬Has (target k) ∧ ∀ j<k, Has (target j)

theorem indexOf (b : Bad n) : ∃ k, target k=n ∧ ¬Has (target k) := by
  obtain ⟨lo,⟨j,eq⟩,no⟩ := b
  have e : target (j-2)=n := by unfold target;omega
  exact ⟨j-2,e,fun ⟨p,q,hp,hq,s⟩ => no p q hp hq (s.trans e)⟩

theorem isBad (b : ¬Has (target k)) : Bad (target k) :=
  ⟨by unfold target;omega,⟨k+2,by unfold target;omega⟩,
    fun p q hp hq eq => b ⟨p,q,hp,hq,eq⟩⟩

theorem firstOf (bad : ∃ n, Bad n) : ∃ k, First k := by
  classical
  have fail : ∃ i, ¬Has (target i) := by
    obtain ⟨n,b⟩ := bad
    obtain ⟨i,_,v⟩ := indexOf b
    exact ⟨i,v⟩
  exact ⟨Nat.find fail,Nat.find_spec fail,fun j lt =>
    by_contra (fun h => Nat.find_min fail lt h)⟩

theorem minimal (h : First k) (b : Bad n) : target k≤n := by
  obtain ⟨i,rfl,no⟩ := indexOf b
  have : k≤i := by
    by_contra! lt
    exact no (h.2 i lt)
  unfold target
  omega

theorem cleanBefore (h : First k) : clean (batches k) := by
  intro n hn
  obtain ⟨i,lt,rfl⟩ := (blockMember k n).mp hn
  exact h.2 _ lt

theorem past (k : ℕ) :
    (∃ t, run table (input (batches k)) t=none) ↔
      ∃ n, Bad n ∧ n<target k := by
  rw [batchCriterion]
  constructor
  · rintro ⟨j,lt,no⟩
    exact ⟨target j,isBad no,by unfold target;omega⟩
  rintro ⟨n,b,lt⟩
  obtain ⟨j,rfl,no⟩ := indexOf b
  exact ⟨j,by unfold target at lt;omega,no⟩

theorem outputAt (h : First k) :
    ∃ t z l r, k*k+15*k+15≤t ∧ Ledger (batches k) [] l ∧
      run table sparse t=some z ∧
      Near (view (terminal (target k) l r)) z (target k+3) ∧
      step table z=none ∧ (∀ u, run table sparse u=none ↔ t<u) := by
  obtain ⟨i,l,le,ledger,path⟩ := precise (blockValid k) (cleanBefore h)
    (show 4≤target k by unfold target;omega) h.1 []
  let j := k+1+(target k+3+i)
  have lim : target k+3+i≤base j :=
    (show target k+3+i≤j by unfold j;omega).trans (baseLarge j)
  obtain ⟨xs,e⟩ := partialBatches (k+1) (target k+3+i)
  change batches j=batches (k+1)++xs at e
  have g : run table (input (batches j)) i=
      some (view (terminal (target k) l (feed xs []))) := by
    unfold input
    rw [e,batches,List.append_assoc,feedJoin]
    exact (path _).1
  have near : Near (input (batches j)) sparse (target k+3+i) :=
    ⟨rfl,fun _ hi => ((finiteAgreement j _ lim).2 _ hi).symm⟩
  obtain ⟨z,out,matchZ⟩ := forward table near g
  have q : z.1=4 := matchZ.1.symm
  have f : z.2 0=false := (matchZ.2 0 (by omega)).symm
  have last : step table z=none := by
    unfold step
    rw [q,f]
    rfl
  rw [blockSum,blockLength] at le
  unfold target at le
  exact ⟨i,z,l,_,by omega,ledger,out,matchZ,last,fun _ => afterStop out last⟩

theorem fullStream :
    (∃ t, run table sparse t=none) ↔ ∃ n, Bad n := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨n,b,_⟩ := (past t).mp ⟨t,(transfer (baseLarge t)).mp h⟩
    exact ⟨n,b⟩
  intro bad
  obtain ⟨i,h⟩ := firstOf bad
  obtain ⟨t,_,_,_,_,_,_,_,_,when⟩ := outputAt h
  exact ⟨t+1,(when _).mpr (by omega)⟩

theorem timed (dead : run table sparse t=none) :
    ∃ k, First k ∧ Bad (target k) ∧ (∀ n, Bad n → target k≤n) ∧ k*k+15*k+16≤t := by
  obtain ⟨i,h⟩ := firstOf (fullStream.mp ⟨t,dead⟩)
  obtain ⟨j,_,_,_,le,_,_,_,_,when⟩ := outputAt h
  have lt := (when t).mp dead
  exact ⟨i,h,isBad h.1,fun _ => minimal h,by omega⟩

end TM17.Three
#print axioms TM17.Three.outputAt
#print axioms TM17.Three.fullStream
#print axioms TM17.Three.timed

