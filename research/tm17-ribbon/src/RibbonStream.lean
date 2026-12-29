import RibbonLimit
import Mathlib.Data.Nat.Find
/-! The initial infinite stream is completely specified by the row index.
It contains neither solutions nor any primality information. Its first
counterexample, if one exists, is the only source of a halting event. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Ribbon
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
    ∃ t, k*k+5*k+10≤t ∧ ∀ u, run table sparse u=none ↔ t<u := by
  obtain ⟨i,le,path⟩ := blocked (blockValid k) (cleanBefore h)
    (show 4≤target k by unfold target;omega) h.1
  rw [blockSum] at le
  unfold target at le
  refine ⟨i,by omega,?_⟩
  intro u
  obtain ⟨xs,e⟩ := partialBatches (k+1) u
  have lim := (show u≤k+1+u by omega).trans (baseLarge _)
  rw [transfer lim,e,batches,List.append_assoc]
  exact path xs u

theorem fullStream :
    (∃ t, run table sparse t=none) ↔ ∃ n, Bad n := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨n,b,_⟩ := (past t).mp ⟨t,(transfer (baseLarge t)).mp h⟩
    exact ⟨n,b⟩
  intro bad
  obtain ⟨i,h⟩ := firstOf bad
  obtain ⟨t,_,when⟩ := outputAt h
  exact ⟨t+1,(when _).mpr (by omega)⟩

theorem timed (dead : run table sparse t=none) :
    ∃ k, First k ∧ Bad (target k) ∧ (∀ n, Bad n → target k≤n) ∧ k*k+5*k+11≤t := by
  obtain ⟨i,h⟩ := firstOf (fullStream.mp ⟨t,dead⟩)
  obtain ⟨j,le,when⟩ := outputAt h
  have lt := (when t).mp dead
  exact ⟨i,h,isBad h.1,fun _ => minimal h,by omega⟩

end TM17.Ribbon
#print axioms TM17.Ribbon.outputAt
#print axioms TM17.Ribbon.fullStream
#print axioms TM17.Ribbon.timed

