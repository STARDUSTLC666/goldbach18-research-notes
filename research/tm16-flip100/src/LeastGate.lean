import FinGate
/-! The first sweep gives a uniform lower bound on each row's duration.
The induction follows the R96 clock method, with a new entry and end. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace TM100.Flip
open ZeroStart S

theorem sweepG (e i : ℕ) (le : i≤e) (l r : Bits) :
    ∃ z, iter go (Lpos G (pad true e l) r) i=some z ∧ z.state=G := by
  induction i generalizing e r with
  | zero => exact ⟨_,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨e,rfl⟩ : ∃ v, e=v+1 := ⟨e-1,by omega⟩
    rw [pad_s]
    have one : iter go (Lpos G (true::pad true e l) r) 1 =
        some (Lpos G (pad true e l) (true::r)) := rfl
    obtain ⟨z,h,w⟩ := ih e (by omega) (true::r)
    exact ⟨z,by rw [Nat.add_comm i 1];exact followed one h,w⟩

theorem exitG (e : ℕ) (l r : Bits) :
    iter go (Lpos G (pad true e l) r) e =
      some (Lpos G l (pad true e r)) := by
  induction e generalizing r with
  | zero => rfl
  | succ e ih =>
    rw [pad_s true e l, ←pad_append true e r]
    rw [Nat.add_comm e 1,iter_add]
    exact ih _

theorem charge (n t : ℕ) (big : 7≤n) (y : Frame) (ne : row n ≠ y)
    (target : y.1=M ∨ y.1=X) (h : iter step (row n) t=some y) : n ≤ t+1 := by
  by_contra! short
  obtain ⟨a,rfl⟩ : ∃ a,n=a+7 := ⟨n-7,by omega⟩
  let l := [false,false,false,false]
  let r := [false,false,true,true,true,false]
  have head : iter go (point (a+7-4) 4 [] []) 1 =
      some (Lpos G (pad true (a+1) l) r) := by
    unfold point
    rw [show a+7-4-1=a+1+1 by omega,pad_s]
    rfl
  have diff (z : Zipper S) (eq : iter go (point (a+7-4) 4 [] []) t=some z) :
      z.state=M ∨ z.state=X := by
    unfold row at h
    rw [iterObserve,eq] at h
    rw [←Option.some.inj h] at target
    exact target
  cases t with
  | zero => exact ne (Option.some.inj h)
  | succ k =>
    by_cases small : k≤a+1
    · obtain ⟨z,e,g⟩ := sweepG _ _ small l r
      have d := diff z (by rw [Nat.add_comm k 1];exact followed head e)
      rw [g] at d
      simp at d
    have fin := followed head (exitG (a+1) l r)
    let w := pad true (a+1) r
    have first : iter go (Lpos G l w) 1 =
        some (Lpos H [false,false,false] (false::w)) := rfl
    have second : iter go (Lpos G l w) 2 =
        some (Lpos I [false,false] (true::false::w)) := rfl
    have third : iter go (Lpos G l w) 3 =
        some (⟨A,[false,false],true::false::w⟩) := rfl
    rcases (by omega : k+1=1+(a+1)+1 ∨ k+1=1+(a+1)+2 ∨ k+1=1+(a+1)+3) with eq|eq|eq
    · have d : H=M ∨ H=X := diff _ (eq.symm ▸ followed fin first)
      simp at d
    · have d : I=M ∨ I=X := diff _ (eq.symm ▸ followed fin second)
      simp at d

    · have d : A=M ∨ A=X := diff _ (eq.symm ▸ followed fin third)
      simp at d

theorem separate (n : ℕ) : row n ≠ terminal n := by
  intro eq
  exact (by decide : M ≠ X) (congrArg Prod.fst eq)

def Least (n : ℕ) := BadEven n ∧ ∀ m, BadEven m → n ≤ m

theorem stopTime {x : Frame} {d t : ℕ} (a : Stops step x d)
    (b : Stops step x t) : d=t :=
  Nat.le_antisymm (stop_split a.choose_spec.1 b).1 (stop_split b.choose_spec.1 a).1

theorem firstBad (n t : ℕ) (big : 8 ≤ n) (ev : Even n) (stop : Stops step (row n) t) :
    ∃ k, n ≤ k ∧ BadEven k ∧ (∀ m, n ≤ m → BadEven m → k ≤ m) ∧
      iter step (row n) t=some (terminal k) ∧ k^2 ≤ 4*t + (n-2)^2 := by
  induction t using Nat.strongRecOn generalizing n with
  | ind t ih =>
    rcases visit n big ev with ⟨miss,d,h⟩|⟨pair,d,h⟩
    · have equal : d=t :=
        stopTime ⟨_,h,halted n⟩ stop
      subst d
      have lim := charge n t (by omega) (terminal n) (separate _) (Or.inr rfl) h
      refine ⟨n,le_rfl,⟨by omega,ev,?_⟩,fun _ lo _ => lo,h,?_⟩
      · exact fun a b ha hb eq => miss ⟨a,b,ha,hb,eq⟩
      obtain ⟨a,rfl⟩ : ∃ a,n=a+2 := ⟨n-2,by omega⟩
      rw [Nat.add_sub_cancel]
      nlinarith
    have lim := charge n d (by omega) (row (n+2)) (distinct n big) (Or.inl rfl) h
    obtain ⟨le,rest⟩ := stop_split h stop
    obtain ⟨k,lk,b,least,run,time⟩ :=
      ih (t-d) (by omega) (n+2) (by omega) (ev.add (by exact ⟨1,rfl⟩)) rest
    refine ⟨k,by omega,b,?_,?_,?_⟩
    · intro m l bm
      have ne : m≠n := by
        rintro rfl
        obtain ⟨a,b,ha,hb,w⟩ := pair
        exact bm.2.2 a b ha hb w
      obtain ⟨i,hi⟩ := ev
      obtain ⟨j,hj⟩ := bm.2.1
      exact least m (by omega) bm
    · have hit := followed h run
      rwa [Nat.add_sub_of_le le] at hit
    rw [Nat.add_sub_cancel] at time
    obtain ⟨a,rfl⟩ : ∃ a,n=a+2 := ⟨n-2,by omega⟩
    rw [Nat.add_sub_cancel]
    have eq := Nat.sub_add_cancel le
    nlinarith

theorem firstOutput {t : ℕ} (stop : Stops step blank t) :
    ∃ n, Least n ∧ trace t=some (terminal n) ∧ n^2+948 ≤ 4*t := by
  obtain ⟨le,h⟩ := stop_split openRow stop
  obtain ⟨n,_,bad,minimal,path,lim⟩ := firstBad 8 _ (by decide) ⟨4,rfl⟩ h
  refine ⟨n,⟨bad,fun m bm => minimal m (small bm) bm⟩,?_,?_⟩
  · have run := followed openRow path
    rw [Nat.add_sub_of_le le] at run
    exact run
  norm_num at lim
  omega

theorem stripCells (k i : ℕ) :
    (pad true k [false,false,false,false]).getD i false=true ↔ i<k := by
  induction k generalizing i with
  | zero =>
    have a := SameBits.zeros 4 i
    change [false,false,false,false].getD i false=false at a
    change [false,false,false,false].getD i false=true ↔ _
    rw [a]
    simp
  | succ k ih =>
    rw [pad_s]
    cases i with
    | zero => exact iff_of_true rfl (by omega)
    | succ i => simpa using ih i


def output (n : ℕ) : Frame := (X,fun j : ℤ => decide (-(n:ℤ) ≤ j ∧ j ≤ -2))

theorem shape {n : ℕ} (big : 8 ≤ n) : terminal n=output n := by
  refine Prod.ext rfl ?_
  funext j
  apply Bool.eq_iff_iff.mpr
  change (terminal n).2 j=true ↔ decide (-(n:ℤ) ≤ j ∧ j ≤ -2)=true
  rw [decide_eq_true_eq]
  cases j with
  | negSucc i =>
    cases i with
    | zero => exact iff_of_false (show ¬(false=true) by decide) (by omega)
    | succ i =>
      change (pad true (n-3+1+1) [false,false,false,false]).getD i false=true ↔ _
      rw [stripCells]
      omega
  | ofNat i =>
    change [false,false].getD i false=true ↔ _
    have a := SameBits.zeros 2 i
    change [false,false].getD i false=false at a
    rw [a,show Int.ofNat i=(i:ℤ) from rfl]
    exact iff_of_false (by decide) (by omega)

theorem numberedOutput {t : ℕ} (halt : Stops next18 (0,fun _ => false) t) :
    ∃ n, Least n ∧ run18 t=some (17,fun j : ℤ => decide (-(n:ℤ) ≤ j ∧ j ≤ -2)) ∧
      n^2+948 ≤ 4*t := by
  obtain ⟨n,b,e,u⟩ := firstOutput ((rawHalts _).mp halt)
  refine ⟨n,b,?_,u⟩
  rw [rawRun,e,shape (small b.1)]
  rfl
end TM100.Flip
#print axioms TM100.Flip.numberedOutput
