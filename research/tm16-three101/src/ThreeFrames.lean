import ThreeList
/-! The kth even target occupies k²+8k through (k+1)²+8(k+1)-1.
The finite input of length k and the infinite tape agree on k complete blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace TM17.Three

def target (k : ℕ) := 4+2*k
def base (k : ℕ) := k*k+8*k
def batches : ℕ → List ℕ
  | 0 => []
  | k+1 => batches k ++ [target k]

theorem baseStep (k : ℕ) : base (k+1)=base k+target k+5 := by
  unfold base target
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

theorem baseLarge (k : ℕ) : k≤base k := by unfold base; omega

theorem blockValid (k : ℕ) : valid (batches k) := by
  induction k with
  | zero => simp [valid,batches]
  | succ k ih =>
    intro n hn
    rw [batches,List.mem_append,List.mem_singleton] at hn
    rcases hn with mem|rfl
    · exact ih n mem
    unfold target
    omega

theorem blockMember (k n : ℕ) : n ∈ batches k ↔ ∃ j<k, target j=n := by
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

theorem blockSum (k : ℕ) : (batches k).sum=k*k+3*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [batches,List.sum_append,ih,List.sum_cons,List.sum_nil,Nat.add_zero]
    unfold target
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega

theorem partialBatches (k u : ℕ) : ∃ zs, batches (k+u)=batches k++zs := by
  induction u with
  | zero => exact ⟨[],by simp⟩
  | succ u ih =>
    obtain ⟨zs,h⟩ := ih
    exact ⟨zs++[target (k+u)],by rw [←Nat.add_assoc,batches,h,List.append_assoc]⟩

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

theorem size (k : ℕ) : (feed (batches k) []).length=base k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [batches,feedJoin,feedEnd,List.length_append,ih,baseStep]
    simp only [feed,frame,zero,List.length_cons,List.length_nil,repLength]
    unfold target
    omega

theorem stable (k u i : ℕ) (hi : i<base k) :
    (feed (batches (k+u)) [])[i]?=(feed (batches k) [])[i]? := by
  obtain ⟨zs,e⟩ := partialBatches k u
  rw [e,feedJoin,feedEnd,List.getElem?_append_left (by rw [size];exact hi)]

def bit (i : ℕ) : Bool := (feed (batches (i+1)) [])[i]?.getD false

theorem bitFrom (k i : ℕ) (hi : i<base k) :
    bit i=(feed (batches k) [])[i]?.getD false := by
  have hu := baseLarge (i+1)
  unfold bit
  rw [←stable (i+1) k i (by omega),Nat.add_comm (i+1) k,stable k (i+1) i hi]


theorem blockLength (k : ℕ) : (batches k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [batches,ih]

theorem countZero (i : ℕ) (r : Bits) : (zero i r).count true=r.count true := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem countFeed (xs : List ℕ) : (feed xs []).count true=3*xs.length := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [feed]
    unfold frame
    rw [List.count_cons_self,countZero,List.count_cons_self,countZero,List.count_cons_self,
      List.length_cons]
    omega

theorem countBatches (k : ℕ) : (feed (batches k) []).count true=3*k := by
  rw [countFeed,blockLength]

theorem localMarks (n i : ℕ) :
    (frame n [])[i]?.getD false=true ↔ i=0 ∨ i=n+1 ∨ i=n+4 := by
  change (rep true 1 (rep false n (rep true 1 (rep false 2 (rep true 1 [])))))[i]?.getD false=true ↔ _
  have q (j : ℕ) : ([]:Bits)[j]?.getD false=false := by simp
  simp only [read_rep,q,Bool.false_eq_true,and_true,and_false,or_false,false_or]
  omega

theorem marks (k i : ℕ) (hi : i<target k+5) :
    bit (base k+i)=true ↔
      i=0 ∨ i=target k+1 ∨ i=target k+4 := by
  rw [bitFrom (k+1) _ (by rw [baseStep];omega),batches,feedJoin,feedEnd,
    List.getElem?_append_right (by rw [size];omega),size,Nat.add_sub_cancel_left]
  exact localMarks (target k) i

theorem marked (k : ℕ) : bit (base k)=true := by
  simpa using (marks k 0 (by omega)).mpr (Or.inl rfl)

def sparse : Config 16 :=
  (8,fun i => match i with
    | .negSucc j => decide (j=0)
    | .ofNat j => bit j)

theorem agree (k : ℕ) (i : ℤ) (hi : i<(base k:ℤ)) :
    sparse.2 i=(input (batches k)).2 i := by
  cases i with
  | negSucc j => cases j <;> rfl
  | ofNat j =>
    change (j:ℤ)<(base k:ℤ) at hi
    have f := bitFrom k j (by omega)
    cases j with
    | zero => exact f
    | succ j =>
      change bit (j+1)=(feed (batches k) []).tail[j]?.getD false
      rw [List.getElem?_tail]
      exact f

end TM17.Three
#print axioms TM17.Three.marks
#print axioms TM17.Three.agree

#print axioms TM17.Three.countBatches
