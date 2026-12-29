import PacketFinite
/-! The finite prefixes converge to one explicit tape of all even targets.
Its description uses only unary fields and fixed control words. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace TM17.Packet

def target (k : ℕ) := 4+2*k
def batches : ℕ → List ℕ
  | 0 => []
  | k+1 => batches k ++ [target k]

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

theorem rawAppend (n : ℕ) (l r : Bits) : raw n (l++r)=raw n l ++ r := by
  unfold raw one
  rw [←List.cons_append,repAppend]

theorem candidateAppend (p q : ℕ) (l r : Bits) :
    candidate p q (l++r)=candidate p q l ++ r := by
  unfold candidate
  rw [rawAppend q]
  exact rawAppend p (mid (raw q l)) r

theorem scanAppend (k q : ℕ) (l r : Bits) : scan k q (l++r)=scan k q l ++ r := by
  induction k generalizing q with
  | zero => exact candidateAppend _ _ _ _
  | succ k ih =>
    simp only [scan,ih]
    exact candidateAppend _ _ (between (scan k (q+1) l)) _

theorem rowAppend (n : ℕ) (l r : Bits) : row n (l++r)=row n l ++ r := by
  unfold row
  rw [scanAppend]
  rfl

theorem feedEnd (xs : List ℕ) (r : Bits) :
    feed xs r=feed xs [] ++ r := by
  induction xs with
  | nil => rfl
  | cons n xs ih => simp only [feed,ih,rowAppend]

theorem candidateLength (p q : ℕ) (hp : 2≤p) (hq : 2≤q) (r : Bits) :
    (candidate p q r).length=p+q+9+r.length := by
  simp only [candidate,raw,one,mid,repLength,List.length_cons]
  omega

theorem scanLength (k q : ℕ) (hq : 2≤q) (r : Bits) :
    (scan k q r).length+14=(k+1)*(k+2+q+23)+r.length := by
  induction k generalizing q with
  | zero => rw [scan,candidateLength _ _ le_rfl hq,Nat.one_mul];omega
  | succ k ih =>
    rw [scan,candidateLength _ _ (by omega) hq,
      show k+1+2+q+23=k+2+(q+1)+23 by omega,Nat.succ_mul]
    have h := ih (q+1) (by omega)
    simp only [between,List.length_cons]
    omega

theorem rowLength (n : ℕ) (h : 4≤n) (r : Bits) :
    (row n r).length+5=(n-3)*(n+23)+r.length := by
  have u := scanLength (n-4) 2 le_rfl r
  rw [show n-4+1=n-3 by omega,show n-4+2+2=n by omega] at u
  simp only [row,openRow,List.length_cons]
  omega

def base (k : ℕ) := (feed (batches k) []).length
theorem baseLarge (k : ℕ) : k≤base k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    unfold base at *
    rw [batches,append,feedEnd,List.length_append]
    change k+1≤_+(row (target k) []).length
    simp only [row,openRow,List.length_cons]
    omega

theorem size (k : ℕ) : (feed (batches k) []).length=base k := rfl

theorem stable (k u i : ℕ) (hi : i<base k) :
    (feed (batches (k+u)) [])[i]?=(feed (batches k) [])[i]? := by
  obtain ⟨zs,e⟩ := partialBatches k u
  rw [e,append,feedEnd,List.getElem?_append_left (by rw [size];exact hi)]

def bit (i : ℕ) : Bool := (feed (batches (i+1)) [])[i]?.getD false

theorem bitFrom (k i : ℕ) (hi : i<base k) :
    bit i=(feed (batches k) [])[i]?.getD false := by
  have hu := baseLarge (i+1)
  unfold bit
  rw [←stable (i+1) k i (by omega),Nat.add_comm (i+1) k,stable k (i+1) i hi]


theorem marked (k : ℕ) : bit (base k+1)=true := by
  have large : base k+1<base (k+1) := by
    unfold base
    rw [batches,append,feedEnd _ (feed _ _),List.length_append]
    change _+1<_+(row (target k) []).length
    simp only [row,openRow,List.length_cons]
    omega
  rw [bitFrom (k+1) _ large,batches,append,feedEnd,List.getElem?_append_right
    (by rw [size];omega),size,Nat.add_sub_cancel_left]
  rfl

def sparse : Config 15 :=
  (2,fun i => match i with
    | .negSucc _ => false
    | .ofNat j => bit j)

theorem agree (k : ℕ) (i : ℤ) (hi : i<(base k:ℤ)) :
    sparse.2 i=(input (batches k)).2 i := by
  cases i with
  | negSucc j => cases j <;> rfl
  | ofNat j =>
    change (j:ℤ)<(base k:ℤ) at hi
    have f : bit j=(stream (batches k))[j]?.getD false := by
      rw [bitFrom k j (by omega),stream,feedEnd _ (openRow []),List.getElem?_append_left (by rw [size];omega)]
    cases j with
    | zero => exact f
    | succ j =>
      change bit (j+1)=(stream (batches k)).tail[j]?.getD false
      rw [List.getElem?_tail]
      exact f

end TM17.Packet
#print axioms TM17.Packet.rowLength
#print axioms TM17.Packet.agree

