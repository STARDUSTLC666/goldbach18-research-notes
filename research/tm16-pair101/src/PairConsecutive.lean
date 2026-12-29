import PairPadding
/-! Two consecutive even targets, both explicitly representable.
We use p+3 and p+5 to retain both certificates. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM101.Row
open ZeroStart S

theorem consecutive (B L : ℕ) :
    ∃ n : ℕ, L < n ∧ 6 ≤ n ∧ n%2=0 ∧ HasPair n ∧ HasPair (n+2) ∧
      ∀ g : ℕ, g ≤ B → ∀ r : Bits, ∃ t, Stops step (spaced n (n+2) g r) t := by
  obtain ⟨p,pr,gt,big,par,ok,h⟩ := badGaps (B+2) L
  refine ⟨p+3,by omega,by omega,par,ok,⟨p,5,pr,by decide,by omega⟩,?_⟩
  intro g le r
  apply spacerTrap _ _ _ r (by omega) par (by omega)
  rw [show g+(p+3+2-4)+2=g+2+(p+3-4)+2 by omega]
  exact h _ (by omega)

/-- If the very first pair of the second frame passes, its two trials
leave exactly three zero cells on the left again. -/
theorem onTwo (s : ℕ) (l : Bits) :
    iter (tick prog) (flag s 0 l (block 1 [])) 12 =
      some ⟨N,false::false::false::true::false::block s l,[]⟩ := rfl

theorem endLive (l : Bits) : Live (view ⟨N,l,[]⟩) := by
  refine ⟨rfl,?_⟩
  intro i hi
  cases i with
  | ofNat k => simp [view,cells]
  | negSucc k => omega

theorem twoRows (n m g : ℕ) (hn : 6 ≤ n) (he : n%2=0) (hm : 6 ≤ m) :
    (∃ t, Stops step (spaced n m g []) t) ↔ ¬HasPair n ∨ ¬(m-2+g).Prime := by
  let k := g+(m-4)
  have hk : 2 ≤ k := by unfold k;omega
  have sum : m-2+g=k+2 := by unfold k;omega
  have eq : spaced n m g [] = view (serial n (launch k (block 1 []))) := by
    unfold spaced frame
    rw [pad_merge]
    rfl
  rw [sum,eq]
  rcases readFirst n k (block 1 []) hn hk with ⟨no,f⟩|⟨p,q,a,b,e,_,_,h⟩
  · obtain ⟨t,u⟩ := liftPath f
    exact ⟨fun _ => Or.inl no,fun _ => ⟨t,_,u,rfl⟩⟩
  have ok : HasPair n := ⟨p,q,a,b,e⟩
  constructor
  · rintro ⟨t,halt⟩
    right
    intro prime
    obtain ⟨v,s,hit,_,tr⟩ := readNext p q k [] (block 1 []) hk
    have zero := hit.prime.mp prime
    have zv : v=0 := by omega
    subst v
    obtain ⟨t',u⟩ := liftPath ((h.trans tr).trans ⟨12,onTwo s _⟩)
    exact forever (endLive _) _ (stop_split u halt).2
  rintro (bad|np)
  · exact (bad ok).elim
  exact trap _ _ _ hn he hk np

end TM101.Row
#print axioms TM101.Row.consecutive
#print axioms TM101.Row.twoRows
