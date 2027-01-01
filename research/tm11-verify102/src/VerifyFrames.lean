import VerifyList
/-! An arbitrary sequence f is encoded as the gaps f i + 1 between successive
ones. bit computes any cell by terminating recursion on bounded prefixes. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace TM17.Verify
variable (f : ℕ → ℕ)

def batches : ℕ → List ℕ
  | 0 => []
  | k+1 => batches k ++ [f k]

def base (k : ℕ) := (batches f k).sum + 2*k

theorem baseStep (k : ℕ) : base f (k+1)=base f k+f k+2 := by
  unfold base
  rw [batches,List.sum_append,List.sum_cons,List.sum_nil]
  omega

theorem baseLarge (k : ℕ) : k≤base f k := by unfold base;omega

theorem blockMember (k n : ℕ) : n ∈ batches f k ↔ ∃ j<k, f j=n := by
  induction k with
  | zero => simp [batches]
  | succ k ih =>
    rw [batches,List.mem_append,List.mem_singleton,ih]
    constructor
    · rintro (⟨j,lt,e⟩|rfl)
      · exact ⟨j,by omega,e⟩
      exact ⟨k,by omega,rfl⟩
    rintro ⟨j,lt,e⟩
    by_cases h : j=k
    · subst j;exact Or.inr e.symm
    exact Or.inl ⟨j,by omega,e⟩

theorem partialBatches (k u : ℕ) :
    ∃ zs, batches f (k+u)=batches f k++zs := by
  induction u with
  | zero => exact ⟨[],by simp⟩
  | succ u ih =>
    obtain ⟨zs,h⟩ := ih
    exact ⟨zs++[f (k+u)],by rw [←Nat.add_assoc,batches,h,List.append_assoc]⟩

theorem blockLength (k : ℕ) : (batches f k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [batches,ih]

theorem repAppend (a : Bool) (i : ℕ) (l r : Bits) :
    rep a i (l++r) = rep a i l ++ r := by
  induction i with
  | zero => rfl
  | succ i ih => rw [rep_succ,rep_succ,ih];rfl

theorem repLength (a : Bool) (i : ℕ) (l : Bits) :
    (rep a i l).length=i+l.length := by
  induction i with
  | zero => simp [rep_zero]
  | succ i ih => rw [rep_succ,List.length_cons,ih];omega

theorem feedEnd (xs : List ℕ) (r : Bits) :
    feed xs r=feed xs [] ++ r := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [feed,feed,ih]
    unfold frame zero
    simp only [←List.cons_append,repAppend]

theorem size (k : ℕ) : (feed (batches f k) []).length=base f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [batches,feedJoin,feedEnd,List.length_append,ih,baseStep]
    simp only [feed,frame,zero,List.length_cons,List.length_nil,repLength]
    omega

theorem stable (k u i : ℕ) (hi : i<base f k) :
    (feed (batches f (k+u)) [])[i]?=(feed (batches f k) [])[i]? := by
  obtain ⟨zs,e⟩ := partialBatches f k u
  rw [e,feedJoin,feedEnd,List.getElem?_append_left (by rw [size];exact hi)]

def bit (i : ℕ) : Bool := (feed (batches f (i+1)) [])[i]?.getD false

theorem bitFrom (k i : ℕ) (hi : i<base f k) :
    bit f i=(feed (batches f k) [])[i]?.getD false := by
  have hu := baseLarge f (i+1)
  unfold bit
  rw [←stable f (i+1) k i (by omega),Nat.add_comm (i+1) k,stable f k (i+1) i hi]

theorem countZero (i : ℕ) (r : Bits) : (zero i r).count true=r.count true := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem countFeed (xs : List ℕ) : (feed xs []).count true=xs.length := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [feed,frame,countZero,List.count_cons_self,ih,List.length_cons]

theorem countBatches (k : ℕ) : (feed (batches f k) []).count true=k := by
  rw [countFeed,blockLength]

theorem localMarks (n i : ℕ) : (frame n [])[i]?.getD false=true ↔ i=n+1 := by
  change (rep false (n+1) (rep true 1 []))[i]?.getD false=true ↔ _
  have q (j : ℕ) : ([]:Bits)[j]?.getD false=false := by simp
  simp only [read_rep,q,Bool.false_eq_true,and_true,and_false,or_false,false_or]
  omega

theorem marks (k i : ℕ) (hi : i<f k+2) :
    bit f (base f k+i)=true ↔ i=f k+1 := by
  rw [bitFrom f (k+1) _ (by rw [baseStep];omega),batches,feedJoin,feedEnd,
    List.getElem?_append_right (by rw [size];omega),size,Nat.add_sub_cancel_left]
  exact localMarks (f k) i

def stream : Config 11 :=
  (0,fun i => match i with
    | .negSucc j => decide (j=0)
    | .ofNat j => bit f j)

theorem agree (k : ℕ) (i : ℤ) (hi : i<(base f k:ℤ)) :
    (stream f).2 i=(input (batches f k)).2 i := by
  cases i with
  | negSucc j => cases j <;> rfl
  | ofNat j =>
    change (j:ℤ)<(base f k:ℤ) at hi
    have q := bitFrom f k j (by omega)
    cases j with
    | zero => exact q
    | succ j =>
      change bit f (j+1)=(feed (batches f k) []).tail[j]?.getD false
      rw [List.getElem?_tail]
      exact q

end TM17.Verify
#print axioms TM17.Verify.marks
#print axioms TM17.Verify.agree
#print axioms TM17.Verify.countBatches
