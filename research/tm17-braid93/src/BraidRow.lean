import BraidPair
/-! First sum on an arbitrary row. Reuses the argument in WeaveRow. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace TM17.Braid
variable {p q n : ℕ}

def Has (n : ℕ) := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n

structure First (p q a b : ℕ) : Prop where
  primes : a.Prime ∧ b.Prime
  sum : a+b=p+q
  upto : a≤p
  maximal : ∀ i j : ℕ, i.Prime → j.Prime → i+j=p+q → i≤p → i≤a

def Found (p q : ℕ) (l r : Bits) :=
  ∃ a b t, First p q a b ∧ ∀ w, Go (table w) t (pair p q l r) (front a b l r)
def Exhausted (p q : ℕ) (l r : Bits) :=
  (∀ i j : ℕ, i.Prime → j.Prime → i+j=p+q → p<i) ∧
    ∃ t, ∀ w, Go (table w) t (pair p q l r) (pair 1 (p+q-1) l r)

theorem failed (hp : 2≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) (l r : Bits) :
    ∃ t, ∀ w, Go (table w) t (pair p q l r) (pair (p-1) (q+1) l r) := by
  by_cases h : p.Prime
  · exact ⟨_,fun w => badRight w h hq (fun k => bad ⟨h,k⟩) l r⟩
  · exact ⟨_,fun w => badLeft w hp h q l r⟩

theorem search (hp : 1≤p) (hq : 2≤q) (l r : Bits) :
    Found p q l r ∨ Exhausted p q l r := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases small : p=0
    · subst p
      right
      rw [show 0+1=1 by rfl]
      refine ⟨fun i _ a _ _ => a.two_le,0,fun w => ?_⟩
      rw [show 1+q-1=q by omega];rfl
    by_cases success : (p+1).Prime ∧ q.Prime
    · exact Or.inl ⟨p+1,q,bothCost (p+1) q+1,⟨success,rfl,le_rfl,fun _ _ _ _ _ h => h⟩,
        fun w => accepted w success.1 success.2 l r⟩
    have bound (i j : ℕ) (a : i.Prime) (b : j.Prime) (sum : i+j=p+1+q) (le : i≤p+1) :
        i≤p := by
      by_contra over
      have a' : i=p+1 := by omega
      have b' : j=q := by omega
      exact success ⟨a' ▸ a,b' ▸ b⟩
    obtain ⟨u,pre⟩ := failed (by omega) hq success l r
    rcases ih (by omega) (q:=q+1) (by omega) with ⟨x,y,v,f,g⟩ | ⟨none,t,g⟩
    · left
      exact ⟨x,y,u+v,⟨f.primes,by have := f.sum;omega,by have := f.upto;omega,
        fun i j a b e h => f.maximal i j a b (by omega) (bound i j a b e h)⟩,
        fun w => (pre w).plus (g w)⟩
    · right
      constructor
      · intro i j a b e
        by_contra bad
        exact (Nat.not_lt_of_le (bound i j a b e (by omega))) (none i j a b (by omega))
      · refine ⟨u+t,fun w => ?_⟩
        rw [show p+1+q=p+(q+1) by omega]
        exact (pre w).plus (g w)

theorem full (hn : 4≤n) (l r : Bits) :
    (Has n ∧ Found (n-2) 2 l r) ∨ (¬Has n ∧ Exhausted (n-2) 2 l r) := by
  rcases search (p:=n-2) (by omega) (q:=2) le_rfl l r with h|h
  · refine Or.inl ⟨?_,h⟩
    obtain ⟨a,b,_,f,_⟩ := h
    exact ⟨a,b,f.primes.1,f.primes.2,by have := f.sum;omega⟩
  · refine Or.inr ⟨?_,h⟩
    rintro ⟨a,b,x,y,e⟩
    have := h.1 a b x y (by omega)
    have := y.two_le
    omega

def Halts (w : Wiring) (seed : Tape 17) := ∃ t, run (table w) (view seed) t=none

theorem failureStop (h : Exhausted p q [] []) :
    Halts stopWord (pair p q [] []) := by
  obtain ⟨t,g⟩ := h.2
  refine ⟨t+6+1,?_⟩
  rw [run_add,iterate_sound ((g stopWord).plus (limit stopWord _ [] []))]
  exact halt (p+q-1) [] []

theorem missHalts (hn : 4≤n) (bad : ¬ Has n) :
    Halts stopWord (pair (n-2) 2 [] []) := by
  rcases full hn [] [] with ⟨h,_⟩|⟨_,h⟩
  · exact (bad h).elim
  · exact failureStop h

end TM17.Braid
#print axioms TM17.Braid.search
#print axioms TM17.Braid.full
#print axioms TM17.Braid.missHalts
