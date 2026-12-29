import ReverseFour
/-! Descending traversal keeps the sum fixed. A completed row either
leaves the largest left prime on the tape, or halts at a true C0. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace TM17.Reverse

def Has (n : ℕ) := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n

def Candidate (p q : ℕ) :=
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=p+q ∧ a≤p

def First (p q a b : ℕ) :=
  a.Prime ∧ b.Prime ∧ a+b=p+q ∧ a≤p ∧
    ∀ x y : ℕ, x.Prime → y.Prime → x+y=p+q → x≤p → x≤a

def total (q : ℕ) : ℕ → ℕ
  | 0 => 2*q+22
  | i+1 => rejectCost (i+2) q + total (q+1) i

variable {n p q : ℕ}

theorem lower (hq : 2≤q) (p : ℕ) : p+q+1≤total q p := by
  induction p generalizing q with
  | zero => rw [total];omega
  | succ p ih =>
    have a := ih (q:=q+1) (by omega)
    rw [total]
    omega

theorem sameSum (hn : 4≤n) : Candidate (n-2) 2 ↔ Has n := by
  constructor
  · rintro ⟨a,b,h,g,e,_⟩
    exact ⟨a,b,h,g,by omega⟩
  rintro ⟨a,b,h,g,e⟩
  have := g.two_le
  exact ⟨a,b,h,g,by omega,by omega⟩

variable (g : Bool)

theorem noPair (i : ℕ) (hq : 2≤q) (miss : ¬Candidate (i+1) q) (l r : Bits) :
    Go (table g) (total q i) (point (i+1) q l r) (terminal (i+q) l r) := by
  induction i generalizing q with
  | zero =>
    simp only [total,Nat.zero_add]
    exact exhausted g q l r
  | succ i ih =>
    have cur : ¬((i+2).Prime ∧ q.Prime) :=
      fun h => miss ⟨_,_,h.1,h.2,rfl,le_rfl⟩
    have rest : ¬Candidate (i+1) (q+1) := by
      rintro ⟨a,b,h,k,e,le⟩
      exact miss ⟨a,b,h,k,by omega,by omega⟩
    rw [total,show i+1+q=i+(q+1) by omega]
    exact (reject g (by omega) hq cur l r).plus (ih (q:=q+1) (by omega) rest)

theorem found (i : ℕ) (hq : 2≤q) (yes : Candidate (i+1) q) (l r : Bits) :
    ∃ a b t, First (i+1) q a b ∧ i+1+q≤t ∧
      Go (table g) t (point (i+1) q l r) (drift a b l r) := by
  induction i generalizing q with
  | zero =>
    obtain ⟨a,b,h,_,_,le⟩ := yes
    have := h.two_le
    omega
  | succ i ih =>
    by_cases cur : (i+2).Prime ∧ q.Prime
    · have path := (accepted g cur.1 cur.2 l r).plus (pass g (i+2) q l r)
      refine ⟨_,_,_,⟨cur.1,cur.2,rfl,le_rfl,fun _ _ _ _ _ h => h⟩,?_,path⟩
      unfold testCost
      omega
    have rest : Candidate (i+1) (q+1) := by
      obtain ⟨a,b,h,k,e,le⟩ := yes
      have ne : a≠i+2 := by
        intro eq
        exact cur ⟨eq ▸ h,(show b=q by omega) ▸ k⟩
      exact ⟨a,b,h,k,by omega,by omega⟩
    obtain ⟨a,b,t,⟨ha,hb,eq,le,mx⟩,lo,finish⟩ := ih (q:=q+1) (by omega) rest
    refine ⟨a,b,_,⟨ha,hb,by omega,by omega,?_⟩,?_,(reject g (by omega) hq cur l r).plus finish⟩
    · intro x y hx hy e bound
      have ne : x≠i+2 := by
        intro e'
        exact cur ⟨e' ▸ hx,(show y=q by omega) ▸ hy⟩
      exact mx x y hx hy (by omega) (by omega)
    omega

end TM17.Reverse
#print axioms TM17.Reverse.noPair
#print axioms TM17.Reverse.found
