import TrioTail
/-! One initial mark. West is eventual entry into the H state
with only zeros to its left and under the head. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Trio

theorem fullRow (p q : ℕ) (hp : 1≤p) (hq : 2≤q) (even : (p+q)%2=0)
    (skip : p≠2) : West (pair p q) ↔ ¬Available p q := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases first : p=1
    · subst p
      refine iff_of_true (exhausted q) ?_
      rintro ⟨a,b,pa,_,_,_⟩
      have := pa.two_le
      omega
    by_cases lp : p.Prime
    · by_cases rp : q.Prime
      · exact iff_of_false (success lp rp) (fun h => h ⟨p,q,lp,rp,rfl,le_rfl⟩)
      have po := (Nat.prime_def_lt'.mp lp).2 2 (by omega) (by omega)
      obtain ⟨u,g⟩ := right lp (by omega) hq rp
      rw [sameWest (extend g),ih (p-2) (by omega) (q+2) (by omega) (by omega) (by omega) (by omega)]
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
    rw [sameWest (extend g),ih (p-1) (by omega) (q+1) (by omega) (by omega) (by omega) (by omega)]
    apply not_congr
    constructor
    · rintro ⟨a,b,pa,pb,eq,le⟩
      exact ⟨a,b,pa,pb,by omega,by omega⟩
    rintro ⟨a,b,pa,pb,eq,le⟩
    have neq : a≠p := by rintro rfl;exact lp pa
    exact ⟨a,b,pa,pb,by omega,by omega⟩

theorem fullComplete (n : ℕ) (big : 4≤n) (even : n%2=0) :
    West (pair (n-2) 2) ↔ ¬Has n := by
  by_cases four : n=4
  · subst n
    exact iff_of_false (success (by decide : Nat.Prime 2) (by decide))
      (fun h => h ⟨2,2,by decide,by decide,rfl⟩)
  rw [fullRow _ _ (by omega) (by omega) (by omega) (by omega)]
  apply not_congr
  constructor
  · rintro ⟨a,b,pa,pb,eq,_⟩
    exact ⟨a,b,pa,pb,by omega⟩
  rintro ⟨a,b,pa,pb,eq⟩
  have := pb.two_le
  exact ⟨a,b,pa,pb,by omega,by omega⟩

theorem singleWest (n : ℕ) (hn : 6≤n) (even : n%2=0) :
    West (8,single n) ↔ ¬Has n := by
  have bad : ¬n.Prime := by
    intro h
    exact (Nat.prime_def_lt'.mp h).2 2 (by omega) (by omega) (by omega)
  obtain ⟨t,g⟩ := left (by omega : 2≤n) bad 0
  rw [sameWest (extend (tiny n (by omega))),sameWest (extend g)]
  by_cases yes : (n-1).Prime
  · obtain ⟨u,f⟩ := toward yes (by omega)
    rw [sameWest f,fullRow _ _ (by omega) (by omega) (by omega) (by omega)]
    apply not_congr
    constructor
    · rintro ⟨a,b,pa,pb,eq,_⟩
      exact ⟨a,b,pa,pb,by omega⟩
    rintro ⟨a,b,pa,pb,eq⟩
    have := pb.two_le
    have ne : b≠2 := by
      intro h
      exact (Nat.prime_def_lt'.mp pa).2 2 (by omega) (by omega) (by omega)
    exact ⟨a,b,pa,pb,by omega,by omega⟩
  obtain ⟨u,f⟩ := left (by omega : 2≤n-1) yes 1
  rw [sameWest (extend f)]
  exact fullComplete n (by omega) even

theorem allDefined : ∀ s : Fin 17, (full s).1≠none ∧ (full s).2≠none := by decide

theorem prefixFree (n : ℕ) (hn : 6≤n) (t : ℕ) {y : Config 17}
    (h : run full (8,single n) t=some y) (bad : Hwest y) : n+2<t := by
  by_contra! le
  obtain ⟨z,f,g⟩ := runWest bad (n+2-t)
  have b := extend (tiny n (by omega))
  rw [show n+2=t+(n+2-t) by omega,run_add,h,Option.bind_some,f] at b
  injection b with eq
  subst z
  exact (show (1 : Fin 17)≠7 by decide) g.1

theorem allEven :
    (∀ n, 4≤n → n%2=0 → Has n) ↔
      ∀ n, 6≤n → n%2=0 → ¬West (8,single n) := by
  constructor
  · intro h n big e g
    exact (singleWest _ big e).mp g (h n (by omega) e)
  intro h n big e
  by_cases four : n=4
  · exact ⟨2,2,by decide,by decide,by omega⟩
  by_contra bad
  exact h n (by omega) e ((singleWest n (by omega) e).mpr bad)

end TM17.Trio
#print axioms TM17.Trio.singleWest
#print axioms TM17.Trio.allDefined
#print axioms TM17.Trio.prefixFree
#print axioms TM17.Trio.allEven
