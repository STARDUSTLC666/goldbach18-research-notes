import SpoolClock
/-! For every cutoff N, a genuine halt on some even two-mark input up
to N is equivalent to a counterexample up to N. The first indices agree. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
namespace TM17.Spool
variable {n t : ℕ} {x : Config 17}

def EvenRow (n : ℕ) := 4≤n ∧ 2∣n
def Bad (n : ℕ) := EvenRow n ∧ ¬Has n
def Fired (n : ℕ) := EvenRow n ∧ ∃ t, HaltAt (seed n) t
def Least (P : ℕ → Prop) (n : ℕ) := P n ∧ ∀ k, P k → n≤k

theorem liveTail {u : Bits} {i : ℕ} (g : run table x i=some (row 4 u)) :
    ¬HaltAt x t := by
  intro h
  obtain ⟨v,path,_⟩ := repeatTail (t+1) u
  have late := tooLate h (show t<i+311*(t+1) by omega)
  have done : run table x (i+311*(t+1))=some (row 4 v) := by
    rw [run_add,g]
    exact path
  rw [done] at late
  contradiction

theorem safeTail (hn : 4≤n) (ev : 2∣n) (safe : Safe n) :
    ∃ j l, ∀ i, ∃ u, run table (seed n) (j+311*i)=some (row 4 u) ∧
      u.length=l+9*i := by
  obtain ⟨k,v,h⟩ := descend hn ev safe [false]
  refine ⟨2*n+9+k,v.length,fun i => ?_⟩
  obtain ⟨u,g,sz⟩ := repeatTail i v
  refine ⟨u,?_,sz⟩
  rw [Nat.add_assoc,run_add,boot hn]
  change run table (row n [false]) (k+311*i)=_
  rw [run_add,h]
  exact g

theorem certify (hn : 4≤n) (ev : 2∣n) (h : HaltAt (seed n) t) :
    2*n+9≤t ∧ ∃ k, Bad k ∧ k≤n ∧ (k=n ∨ 2*k≤n+2) := by
  constructor
  · by_contra early
    have late := tooLate h (show t<2*n+9 by omega)
    rw [boot hn] at late
    contradiction
  by_cases yes : Has n
  · by_cases eq : n=4
    · subst n
      exact (liveTail (boot (by decide : 4≤4)) h).elim
    obtain ⟨a,b,u,_,hb,be,le,g⟩ := branch (by omega : 4<n) ev yes [false]
    by_contra none
    have valid : Safe (b+1) := by
      intro k hk ke cut
      by_contra miss
      exact none ⟨k,⟨⟨hk,ke⟩,miss⟩,by omega,Or.inr (by omega)⟩
    obtain ⟨w,l,endpath⟩ := descend hb be valid (back a [false])
    have all : run table (seed n) (2*n+9+(u+9+w))=some (row 4 l) := by
      rw [run_add,boot hn]
      change run table (row n [false]) (u+9+w)=_
      rw [run_add,g]
      exact endpath
    exact liveTail all h
  exact ⟨n,⟨⟨hn,ev⟩,yes⟩,le_rfl,Or.inl rfl⟩

theorem fire (h : Bad n) : Fired n :=
  ⟨h.1,_,(evenMiss h.1.1 h.1.2 h.2).mpr rfl⟩

theorem boundedIff (N : ℕ) :
    (∃ n, Fired n ∧ n≤N) ↔ ∃ n, Bad n ∧ n≤N := by
  constructor
  · rintro ⟨n,⟨⟨hn,ev⟩,t,h⟩,le⟩
    obtain ⟨_,m,b,lt,_⟩ := certify hn ev h
    exact ⟨m,b,lt.trans le⟩
  rintro ⟨n,b,le⟩
  exact ⟨n,fire b,le⟩

theorem first (n : ℕ) : Least Fired n ↔ Least Bad n := by
  constructor
  · rintro ⟨⟨⟨hn,ev⟩,t,h⟩,lo⟩
    obtain ⟨_,m,b,le,_⟩ := certify hn ev h
    have eq := Nat.le_antisymm le (lo _ (fire b))
    exact ⟨eq ▸ b,fun k e => lo k (fire e)⟩
  rintro ⟨b,lo⟩
  refine ⟨fire b,?_⟩
  rintro k ⟨⟨hk,ev⟩,t,h⟩
  obtain ⟨_,m,z,le,_⟩ := certify hk ev h
  exact (lo m z).trans le

theorem earliestClock (mn : Least Fired n) :
    HaltAt (seed n) t ↔ t=clock n := by
  have b := ((first n).mp mn).1
  exact evenMiss b.1.1 b.1.2 b.2

theorem criterion : (∃ n, Fired n) ↔ ∃ n, Bad n := by
  constructor
  · rintro ⟨n,⟨hn,ev⟩,t,h⟩
    obtain ⟨_,m,b,_⟩ := certify hn ev h
    exact ⟨m,b⟩
  rintro ⟨n,b⟩
  exact ⟨n,fire b⟩

end TM17.Spool
#print axioms TM17.Spool.safeTail
#print axioms TM17.Spool.certify
#print axioms TM17.Spool.boundedIff
#print axioms TM17.Spool.first
#print axioms TM17.Spool.earliestClock
#print axioms TM17.Spool.criterion
