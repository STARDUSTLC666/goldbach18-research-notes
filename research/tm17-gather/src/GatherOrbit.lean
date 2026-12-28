import GatherRow
/-! Completing E0 with 1RE gives pairwise distinct full configurations
on every successful row with a blank right tail. The alternative outcome
is the same two-step cycle as in the stop version. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Gather

def write : Slot := some (true,true,4)
def Distinct (M : Machine 17) (x : Config 17) :=
  ∀ i j : ℕ, i<j → run M x i ≠ run M x j

private def tailE (l : Bits) (i : ℕ) : Tape 17 := ⟨4,one i (false::l),false,[]⟩

private theorem grow (l : Bits) (i : ℕ) :
    Go (table write) i (tailE l 0) (tailE l i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have next : Go (table write) 1 (tailE l i) (tailE l (i+1)) := rfl
    exact ih.plus next

private theorem escape {x : Config 17} {l : Bits} {t : ℕ}
    (h : run (table write) x t=some (view (tailE l 0))) :
    Distinct (table write) x := by
  intro i j lt eq
  have later : run (table write) x (t+i)=run (table write) x (t+j) := by
    rw [Nat.add_comm t i,Nat.add_comm t j,run_add,run_add,eq]
  rw [run_add,run_add,h,Option.bind_some,Option.bind_some,
    iterate_sound (grow l i),iterate_sound (grow l j)] at later
  have same := congrArg (fun c : Config 17 => c.2 (.negSucc i)) (Option.some.inj later)
  change (rep true i (false::l))[i]?.getD false=(rep true j (false::l))[i]?.getD false at same
  have right : (rep true j (false::l))[i]?.getD false=true :=
    (read_rep _ _ _ _).mpr (.inl ⟨lt,rfl⟩)
  rw [←same,read_rep,Nat.sub_self] at right
  simp at right

theorem orbitIff (l : Bits) {n : ℕ} (big : 6≤n) (even : n%2=0) :
    Distinct (table write) (view (row n l [])) ↔ Has n := by
  constructor
  · intro d
    by_contra h
    obtain ⟨u,go⟩ := miss write l [] big even h
    have more := go.plus (edge write l (zero 8 []) (n-1))
    exact d u (u+2) (by omega) ((iterate_sound go).trans (iterate_sound more).symm)
  intro h
  obtain ⟨a,b,w⟩ := chooseFirst h
  obtain ⟨t,_,g⟩ := (success write l [] big even w).reaches
  exact escape (l:=false::one (b+6+1) (false::pre a l)) g

theorem allRows :
    (∀ n : ℕ, 6≤n → n%2=0 → Distinct (table write) (Split.pair' (n-3) 3)) ↔
    (∀ n : ℕ, 4≤n → n%2=0 → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n) := by
  have cv {n : ℕ} (big : 6≤n) (even : n%2=0) :
      Distinct (table write) (Split.pair' (n-3) 3) ↔ Has n := by
    rw [←Split.viewPair (n-3) 3 (by omega) allZero_nil (allZero_zero 7 allZero_nil)]
    exact orbitIff [false] big even
  constructor
  · intro d n lo e
    by_cases tiny : n=4
    · exact ⟨2,2,Nat.prime_two,Nat.prime_two,by omega⟩
    exact (cv (by omega) e).mp (d n (by omega) e)
  exact fun h n lo e => (cv lo e).mpr (h n (by omega) e)

end TM17.Gather
#print axioms TM17.Gather.orbitIff
#print axioms TM17.Gather.allRows
