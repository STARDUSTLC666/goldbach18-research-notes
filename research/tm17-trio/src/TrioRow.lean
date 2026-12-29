import TrioRise
/-! Descending complete row search. No assertion about generating
the next row from a successful exit. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Trio

def Has (n : ℕ) := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n
def Available (p q : ℕ) := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=p+q ∧ a≤p

theorem row (p q : ℕ) (hp : 1≤p) (hq : 2≤q) (even : (p+q)%2=0)
    (skip : p≠2) : Dies (pair p q) ↔ ¬Available p q := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases first : p=1
    · subst p
      refine iff_of_true ⟨2,boundary q⟩ ?_
      rintro ⟨a,b,pa,_,_,_⟩
      have := pa.two_le
      omega
    by_cases lp : p.Prime
    · by_cases rp : q.Prime
      · exact iff_of_false (survive lp rp) (fun h => h ⟨p,q,lp,rp,rfl,le_rfl⟩)
      have po := (Nat.prime_def_lt'.mp lp).2 2 (by omega) (by omega)
      obtain ⟨u,g⟩ := right lp (by omega) hq rp
      rw [detected g,ih (p-2) (by omega) (q+2) (by omega) (by omega) (by omega) (by omega)]
      apply not_congr
      constructor
      · rintro ⟨a,b,pa,pb,eq,le⟩
        exact ⟨a,b,pa,pb,by omega,by omega⟩
      rintro ⟨a,b,pa,pb,eq,le⟩
      have neq : a≠p := by
        intro e
        exact rp ((show b=q by omega) ▸ pb)
      have ne2 : a+1≠p := by
        intro e
        exact (Nat.prime_def_lt'.mp pb).2 2 (by omega) (by omega) (by omega)
      exact ⟨a,b,pa,pb,by omega,by omega⟩
    obtain ⟨u,g⟩ := left (by omega : 2≤p) lp q
    have not3 : p≠3 := by rintro rfl;exact lp (by decide)
    rw [detected g,ih (p-1) (by omega) (q+1) (by omega) (by omega) (by omega) (by omega)]
    apply not_congr
    constructor
    · rintro ⟨a,b,pa,pb,eq,le⟩
      exact ⟨a,b,pa,pb,by omega,by omega⟩
    rintro ⟨a,b,pa,pb,eq,le⟩
    have neq : a≠p := by rintro rfl;exact lp pa
    exact ⟨a,b,pa,pb,by omega,by omega⟩

theorem complete (n : ℕ) (big : 4≤n) (even : n%2=0) :
    Dies (pair (n-2) 2) ↔ ¬Has n := by
  by_cases four : n=4
  · subst n
    exact iff_of_false (survive (by decide : Nat.Prime 2) (by decide))
      (fun h => h ⟨2,2,by decide,by decide,rfl⟩)
  rw [row _ _ (by omega) (by omega) (by omega) (by omega)]
  apply not_congr
  constructor
  · rintro ⟨a,b,pa,pb,eq,_⟩
    exact ⟨a,b,pa,pb,by omega⟩
  rintro ⟨a,b,pa,pb,eq⟩
  have := pb.two_le
  exact ⟨a,b,pa,pb,by omega,by omega⟩

theorem short (p : ℕ) (hp : p.Prime) : run table (pair p 1) (testTime p+4)=none := by
  have f := iterate_sound (leftTest hp 1 [] [])
  rw [viewPair _ _ (by have := hp.two_le;omega) allZero_nil allZero_nil] at f
  rw [run_add,f]
  rfl

theorem oneResult (n : ℕ) (big : 4≤n) (even : n%2=0) :
    Dies (pair n 0) ↔ (n-1).Prime ∨ ¬Has n := by
  have bad : ¬n.Prime := by
    intro h
    exact (Nat.prime_def_lt'.mp h).2 2 (by omega) (by omega) (by omega)
  obtain ⟨t,g⟩ := left (by omega : 2≤n) bad 0
  rw [detected g]
  by_cases h : (n-1).Prime
  · exact iff_of_true ⟨_,short _ h⟩ (.inl h)
  obtain ⟨u,f⟩ := left (by omega : 2≤n-1) h 1
  rw [detected f,or_iff_right h]
  exact complete n big even

end TM17.Trio
#print axioms TM17.Trio.row
#print axioms TM17.Trio.complete
#print axioms TM17.Trio.oneResult
