import WeavePair
/-! The two actions can be chosen after fixing the arithmetic of an
entire finite row. One wiring halts exactly on rows with a solution. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace TM17.Weave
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

theorem successStop (h : Found p q [] [false,false]) :
    Halts stopWord (pair p q [] [false,false]) := by
  obtain ⟨a,b,t,_,path⟩ := h
  have toQ : Go (table stopWord) 2 (front a b [] [false,false]) (signal a b [] []) := rfl
  refine ⟨t+2+1,?_⟩
  rw [run_add,iterate_sound ((path stopWord).plus toQ)]
  exact halt a b [] []

theorem infinite {w : Wiring} {x y : Tape 17} {t u : ℕ}
    (f : Go (table w) t x y) (loop : Go (table w) u y y) (pos : 0<u) :
    ¬ Halts w x := by
  have later (k : ℕ) : ∃ a, k≤a ∧ Go (table w) a x y := by
    induction k with
    | zero => exact ⟨t,Nat.zero_le _,f⟩
    | succ k ih =>
      obtain ⟨n,a,g⟩ := ih
      exact ⟨n+u,by omega,g.plus loop⟩
  rintro ⟨i,stop⟩
  obtain ⟨a,b,path⟩ := later i
  have z := iterate_sound path
  rw [←Nat.add_sub_of_le b,run_add,stop] at z
  contradiction

theorem failureLoop (hn : 4≤n) (even : 2∣n) (l r : Bits)
    (h : Exhausted (n-2) 2 l r) (w : Wiring) :
    ¬ Halts w (pair (n-2) 2 l r) := by
  obtain ⟨t,path⟩ := h.2
  let q := n-2+2-1
  have j := joined w q l r
  have g := repeatBlock w (n:=q+3) (by unfold q;omega) (by unfold q;omega) l r
  exact infinite ((path w).plus j) g (by unfold period;omega)

theorem rowIff (hn : 4≤n) (even : 2∣n) :
    Halts stopWord (pair (n-2) 2 [] [false,false]) ↔ Has n := by
  rcases full hn [] [false,false] with ⟨h,f⟩|⟨h,f⟩
  · exact iff_of_true (successStop f) h
  · exact iff_of_false (failureLoop hn even _ _ f stopWord) h

end TM17.Weave
#print axioms TM17.Weave.search
#print axioms TM17.Weave.full
#print axioms TM17.Weave.rowIff
