import RelayInfinite
/-! The input has a closed arithmetic description. Tail bits form
five shifts of the square numbers, without a primality oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM17.Relay

private theorem readLoad (n : ℕ) (r : Bits) (i : ℕ) :
    (load n r)[i]?.getD false=true ↔
      i=3 ∨ i=5 ∨ i=n+6 ∨ i=n+9 ∨ i=n+10 ∨
      (n+11≤i ∧ r[i-(n+11)]?.getD false=true) := by
  by_cases low : i<6
  · have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [load]
  obtain ⟨j,rfl⟩ : ∃ j,i=j+6 := ⟨i-6,by omega⟩
  change (rep false n (true::false::false::true::true::r))[j]?.getD false=true ↔ _
  rw [read_rep]
  by_cases small : j<n
  · simp [small,show ¬n≤j by omega];omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show n≤j by omega)
  rw [show n+d-n=d by omega]
  simp only [Bool.false_eq_true,and_false,false_or]
  by_cases short : d<5
  · have h : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
  obtain ⟨k,rfl⟩ : ∃ k,d=k+5 := ⟨d-5,by omega⟩
  rw [show n+(k+5)+6-(n+11)=k by omega]
  change _ ∧ r[k]?.getD false=true ↔ _
  cases r[k]?.getD false <;> simp

def off (n j : ℕ) := j*j + j*n + 12*j

private theorem nextOff (n j : ℕ) : off n (j+1) = n+13+off (n+2) j := by
  simp only [off,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
  omega

private def markAt (n j i : ℕ) :=
  i=off n j+3 ∨ i=off n j+5 ∨
  i+5=off n (j+1) ∨ i+2=off n (j+1) ∨ i+1=off n (j+1)

private theorem readMore (n k i : ℕ) :
    (more n k [])[i]?.getD false=true ↔ ∃ j<k, markAt n j i := by
  induction k generalizing n i with
  | zero => simp [more]
  | succ k ih =>
    rw [more,readLoad,ih]
    constructor
    · rintro (u|u|u|u|u|⟨bound,j,lt,m⟩)
      · exact ⟨0,by omega,Or.inl (by simpa [off] using u)⟩
      · exact ⟨0,by omega,Or.inr (Or.inl (by simpa [off] using u))⟩
      · exact ⟨0,by omega,by simp only [markAt,nextOff,show ∀ v, off v 0=0 by simp [off]];omega⟩
      · exact ⟨0,by omega,by simp only [markAt,nextOff,show ∀ v, off v 0=0 by simp [off]];omega⟩
      · exact ⟨0,by omega,by simp only [markAt,nextOff,show ∀ v, off v 0=0 by simp [off]];omega⟩
      · refine ⟨j+1,by omega,?_⟩
        unfold markAt at m ⊢
        rw [nextOff n (j+1),nextOff n j]
        omega
    · rintro ⟨j,lt,m⟩
      cases j with
      | zero =>
        simp only [markAt,nextOff,show ∀ v, off v 0=0 by simp [off]] at m
        omega
      | succ j =>
        right;right;right;right;right
        unfold markAt at m
        rw [nextOff n (j+1),nextOff n j] at m
        have bound : n+2+11≤i := by
          have k' := nextOff (n+2) j
          omega
        exact ⟨bound,j,by omega,by unfold markAt;omega⟩

theorem squareTail (i : ℕ) :
    stream.2 ((i+6:ℕ):ℤ)=true ↔ ∃ j : ℕ,
      i+6+55=(j+8)*(j+8) ∨ i+6+53=(j+8)*(j+8) ∨
      i+6+63=(j+9)*(j+9) ∨ i+6+60=(j+9)*(j+9) ∨ i+6+59=(j+9)*(j+9) := by
  change (more 4 (i+6) [])[i]?.getD false=true ↔ _
  rw [readMore]
  constructor
  · rintro ⟨j,_,h⟩
    refine ⟨j,?_⟩
    simp only [markAt,off,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at h ⊢
    omega
  · rintro ⟨j,h⟩
    refine ⟨j,?_,?_⟩ <;>
      simp only [markAt,off,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at h ⊢ <;>
      omega

end TM17.Relay
#print axioms TM17.Relay.squareTail
