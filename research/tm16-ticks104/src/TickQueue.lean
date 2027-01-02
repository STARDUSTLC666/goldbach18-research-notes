import TickRead
/-! The same table accepts a different threshold for every row.
Accepted rows preserve precisely the first decomposition exceeding
their allotted counter cells. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace TM17.Three.Count.Cells

abbrev Request := ℕ × ℕ
abbrev Batch := List Request

def pack : Batch → Bits → Bits
  | [], r => r
  | (n,k)::xs, r => word n k (pack xs r)

def proper (xs : Batch) := ∀ x∈xs, 4≤x.1
def enough (xs : Batch) := ∀ x∈xs, x.2<count x.1
def tapeOf (xs : Batch) := view (start [] (pack xs []))
def queue (xs : Batch) := lift swap (tapeOf xs)

inductive Saved : Batch → Bits → Bits → Prop where
  | nil (l : Bits) : Saved [] l l
  | cons {n k a b : ℕ} {xs : Batch} {l h : Bits}
      (rank : (pairs n)[k]?=some (a,b)) (rest : Saved xs (save k a b l) h) :
      Saved ((n,k)::xs) l h

variable {xs ys zs : Batch} {n k t : ℕ}

theorem packJoin (xs ys : Batch) (r : Bits) :
    pack (xs++ys) r=pack xs (pack ys r) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨_,_⟩;simp only [List.cons_append,pack,ih]

theorem accepted (v : proper xs) (yes : enough xs) (l : Bits) :
    ∃ t h, 14*xs.length≤t ∧ Saved xs l h ∧ ∀ r,
      Go table t (start l (pack xs r)) (start h r) := by
  induction xs generalizing l with
  | nil => exact ⟨0,l,le_rfl,.nil l,fun _ => Go.refl _ _⟩
  | cons x xs ih =>
    rcases x with ⟨n,k⟩
    have hn : 4≤n := v (n,k) (by simp)
    have le : k<count n := yes (n,k) (by simp)
    obtain ⟨a,b,i,rank,_,_,_,big,g⟩ := chooseRow hn le
    obtain ⟨j,h,bound,hist,f⟩ := ih
      (fun y hy => v y (List.mem_cons_of_mem _ hy))
      (fun y hy => yes y (List.mem_cons_of_mem _ hy)) (save k a b l)
    exact ⟨i+j,h,by rw [List.length_cons];omega,.cons rank hist,fun r =>
      (g l _).plus (f r)⟩

theorem firstFail (no : ¬enough xs) :
    ∃ ys n k zs, xs=ys++(n,k)::zs ∧ enough ys ∧ count n≤k := by
  induction xs with
  | nil => exact False.elim (no (by simp [enough]))
  | cons x xs ih =>
    rcases x with ⟨n,k⟩
    by_cases ok : k<count n
    · have bad : ¬enough xs := by
        intro h
        apply no
        rintro y hy
        rcases List.mem_cons.mp hy with rfl|p
        · exact ok
        exact h _ p
      obtain ⟨ys,m,u,zs,rfl,c,g⟩ := ih bad
      refine ⟨(n,k)::ys,m,u,zs,rfl,?_,g⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|p
      · exact ok
      exact c _ p
    exact ⟨[],n,k,xs,rfl,by simp [enough],by omega⟩

theorem stopAfter (v : proper xs) (yes : enough xs) (hn : 4≤n) (le : count n≤k) :
    ∃ i h, 14*xs.length+n+11 ≤ i ∧ Saved xs [] h ∧ ∀ r,
      Go table i (start [] (pack xs (word n k r))) (terminal n h (result n k r)) := by
  obtain ⟨t,h,b,g,f⟩ := accepted v yes []
  refine ⟨t+durationOf n,h,?_,g,fun r => (f _).plus (exhaustRow hn le h r)⟩
  unfold durationOf overhead
  omega

theorem noneIfGood (v : proper xs) (yes : enough xs) (t : ℕ) :
    run table (tapeOf xs) t≠none := by
  obtain ⟨i,h,_,_,g⟩ := accepted v yes []
  have path := iterate_sound ((g []).plus (drift h t))
  intro bad
  unfold tapeOf at bad
  rw [show i+(t+4)=t+(i+4) by omega,run_add,bad] at path
  contradiction

theorem stopIndex (v : proper xs) (dead : run table (tapeOf xs) t=none) :
    ∃ ys n k zs, xs=ys++(n,k)::zs ∧ enough ys ∧ count n≤k ∧
      14*ys.length+n+12 ≤ t := by
  have no : ¬enough xs := fun h => noneIfGood v h t dead
  obtain ⟨ys,n,k,zs,rfl,c,b⟩ := firstFail no
  have vy : proper ys := fun y hy => v y (List.mem_append.mpr (Or.inl hy))
  have hn : 4≤n := v (n,k) (by simp)
  obtain ⟨i,_,bound,_,g⟩ := stopAfter vy c hn b
  unfold tapeOf at dead
  rw [packJoin,pack] at dead
  have lt := (afterStop (iterate_sound (g _)) (undefined _ _ _)).mp dead
  exact ⟨ys,n,k,zs,rfl,c,b,by omega⟩

theorem haltQueue (v : proper xs) :
    (∃ t, HaltAt normalized (queue xs) t) ↔ ∃ x∈xs, count x.1≤x.2 := by
  unfold normalized queue
  simp only [liftHalt swap swap undo,haltExists]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨ys,n,k,zs,rfl,_,b,_⟩ := stopIndex v h
    exact ⟨(n,k),by simp,b⟩
  rintro ⟨x,hx,bad⟩
  have no : ¬enough xs := fun h => Nat.not_lt.mpr bad (h x hx)
  obtain ⟨ys,n,k,zs,rfl,c,b⟩ := firstFail no
  have vy : proper ys := fun y hy => v y (List.mem_append.mpr (Or.inl hy))
  have hn : 4≤n := v (n,k) (by simp)
  obtain ⟨i,_,_,_,g⟩ := stopAfter vy c hn b
  refine ⟨i+1,?_⟩
  unfold tapeOf
  rw [packJoin,pack]
  exact (afterStop (iterate_sound (g _)) (undefined _ _ _)).mpr (by omega)

end TM17.Three.Count.Cells
#print axioms TM17.Three.Count.Cells.accepted
#print axioms TM17.Three.Count.Cells.stopAfter
#print axioms TM17.Three.Count.Cells.stopIndex
#print axioms TM17.Three.Count.Cells.haltQueue
