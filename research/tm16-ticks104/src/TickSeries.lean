import TickQueue
/-! Any infinite stream of (number,threshold) queries.
The input bit at i is determined by finitely many rows. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace TM17.Three.Count.Cells

abbrev Series := ℕ → Request
def take (w : Series) : ℕ → Batch
  | 0 => []
  | j+1 => take w j ++ [w j]

variable {x : Request} {a b n k t : ℕ}
theorem takeMem (w : Series) (k : ℕ) :
    x∈take w k ↔ ∃ j<k, w j=x := by
  induction k with
  | zero => simp [take]
  | succ k ih =>
    rw [take,List.mem_append,ih,List.mem_singleton]
    constructor
    · rintro (⟨j,h,e⟩|e)
      · exact ⟨j,by omega,e⟩
      exact ⟨k,by omega,e.symm⟩
    rintro ⟨j,h,e⟩
    by_cases u : j=k
    · subst j;exact Or.inr e.symm
    exact Or.inl ⟨j,by omega,e⟩

theorem takeLen (w : Series) (k : ℕ) : (take w k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [take,ih]

theorem limited {w : Series} (v : ∀ i, 4≤(w i).1) (k : ℕ) :
    proper (take w k) := by
  intro x h
  obtain ⟨j,_,rfl⟩ := (takeMem w k).mp h
  exact v j

theorem takeMore (w : Series) (k j : ℕ) : ∃ zs,take w (k+j)=take w k++zs := by
  induction j with
  | zero => exact ⟨[],by simp⟩
  | succ j ih =>
    obtain ⟨zs,h⟩ := ih
    exact ⟨zs++[w (k+j)],by rw [←Nat.add_assoc,take,h,List.append_assoc]⟩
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

theorem supplyJoin (k : ℕ) (s r : Bits) :
    supply k (s++r) = supply k s ++ r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [supply,supply,ih];rfl

theorem packEnd (xs : Batch) (r : Bits) :
    pack xs r=pack xs [] ++ r := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨_,_⟩
    rw [pack,pack,ih]
    unfold word frame zero
    simp only [←List.cons_append,repAppend,supplyJoin]

theorem supplyLen (k : ℕ) (r : Bits) : (supply k r).length = 5*k+r.length := by
  induction k with
  | zero => simp [supply]
  | succ k ih => simp only [supply,fresh,List.length_cons,ih];omega

theorem wordLen (n k : ℕ) (r : Bits) :
    (word n k r).length = n+5+5*k+r.length := by
  unfold word frame zero
  simp only [repLength,List.length_cons,supplyLen]
  omega

theorem supplyMarks (k : ℕ) (r : Bits) :
    (supply k r).count true=2*k + r.count true := by
  induction k with
  | zero => simp [supply]
  | succ k ih => simp [supply,fresh,ih];omega

theorem zeroMarks (n : ℕ) (r : Bits) :
    (zero n r).count true=r.count true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem wordMarks (n k : ℕ) (r : Bits) :
    (word n k r).count true = 3+2*k+r.count true := by
  unfold word frame
  rw [List.count_cons_self,zeroMarks,List.count_cons_self,zeroMarks,
    List.count_cons_self,supplyMarks]
  omega

def streamWord (w : Series) (k : ℕ) := pack (take w k) []
theorem sizeStep (w : Series) (k : ℕ) :
    (streamWord w (k+1)).length =
      (streamWord w k).length + ((w k).1+5+5*(w k).2) := by
  unfold streamWord
  rw [take,packJoin,packEnd,List.length_append]
  rcases w k with ⟨_,_⟩
  rw [pack,wordLen,pack]
  rfl

theorem largeSize (w : Series) (k : ℕ) : k ≤ (streamWord w k).length := by
  induction k with
  | zero => omega
  | succ k ih => rw [sizeStep];omega

theorem stableWord (w : Series) (k j i : ℕ) (lt : i<(streamWord w k).length) :
    (streamWord w (k+j))[i]?=(streamWord w k)[i]? := by
  obtain ⟨zs,e⟩ := takeMore w k j
  unfold streamWord at lt ⊢
  rw [e,packJoin,packEnd,List.getElem?_append_left lt]

def bit (w : Series) (i : ℕ) := (streamWord w (i+1))[i]?.getD false
def sourceOf (w : Series) : Config 16 :=
  (8,fun z => match z with
    | .ofNat j => bit w j
    | .negSucc j => j==0)
def stream (w : Series) := lift swap (sourceOf w)

theorem bitAgrees (w : Series) (k i : ℕ) (lt : i<(streamWord w k).length) :
    bit w i=(streamWord w k)[i]?.getD false := by
  have b := largeSize w (i+1)
  unfold bit
  rw [←stableWord w (i+1) k i (by omega),Nat.add_comm (i+1) k,stableWord w k (i+1) i lt]

theorem readInput (w : Series) (k i : ℕ) (lt : i<(streamWord w k).length) :
    (sourceOf w).2 (.ofNat i)=(tapeOf (take w k)).2 (.ofNat i) := by
  change bit w i=_
  rw [bitAgrees w k i lt]
  cases i with
  | zero => rfl
  | succ i =>
    change (streamWord w k)[i+1]?.getD false=(streamWord w k).tail[i]?.getD false
    rw [List.getElem?_tail]

end TM17.Three.Count.Cells
#print axioms TM17.Three.Count.Cells.wordLen
#print axioms TM17.Three.Count.Cells.wordMarks
#print axioms TM17.Three.Count.Cells.readInput
