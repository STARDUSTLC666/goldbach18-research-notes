import Target17
/-! A positive criterion for the blank-search task. Move obligations are
limited to accessible configurations with no earlier successful pair.
A representation may relate several different tapes to the same pair. -/
set_option autoImplicit false
namespace TM17.Reach
open Rows (Has Bad BlankSpec EarlierClear Halt HaltAt)
variable {k : ℕ} {M : Machine k} {s : Fin k}
  {C : ℕ → ℕ → Config k → Prop} {x y : Config k} {p q a b u t n : ℕ}

structure AtPair (M : Machine k) (s : Fin k) (C : ℕ → ℕ → Config k → Prop)
    (p q t : ℕ) (x : Config k) : Prop where
  seen : run M (blank s) t=some x
  tape : C p q x
  left : 1≤p
  right : 2≤q
  even : (p+q)%2=0
  clear : EarlierClear (p+q) q
  past : ∀ n, 4≤n → n<p+q → n%2=0 → Has n
  cost : p+q≤2*t+4

def Next (M : Machine k) (s : Fin k) (C : ℕ → ℕ → Config k → Prop)
    (p q t : ℕ) : Prop :=
  ∃ a b u y, t<u ∧ AtPair M s C a b u y ∧
    (p+q<a+b ∨ (p+q=a+b ∧ q<b))

def Advance (M : Machine k) (s : Fin k) (C : ℕ → ℕ → Config k → Prop) : Prop :=
  ∀ {p q t x}, AtPair M s C p q t x →
    (¬Has (p+q) ∧ Halt M x) ∨ Next M s C p q t

theorem AtPair.follow (h : AtPair M s C p q t x)
    (e : run M x u=some y) : run M (blank s) (t+u)=some y := by
  rw [run_add,h.seen]; exact e

theorem AtPair.endOfRow (h : AtPair M s C p q t x) (le : p≤q)
    (bad : ¬(p.Prime ∧ q.Prime)) : ¬Has (p+q) := by
  rintro ⟨i,j,pi,pj,eq⟩
  have a := h.clear i j pi pj eq
  have b := h.clear j i pj pi (by omega)
  exact bad ⟨by rwa [show p=i by omega],by rwa [show q=j by omega]⟩

theorem inside (h : AtPair M s C p q t x)
    (go : reaches M x y) (rep : C a b y) (ha : 1≤a) (eq : a+b=p+q) (jump : q<b)
    (clear : EarlierClear (p+q) b) : Next M s C p q t := by
  obtain ⟨d,pos,g⟩ := go
  have := h.right
  have := h.cost
  exact ⟨a,b,t+d,y,by omega,⟨h.follow g,rep,ha,by omega,by rw [eq];exact h.even,
    by rwa [eq],by rw [eq];exact h.past,by omega⟩,.inr ⟨eq.symm,jump⟩⟩

theorem one (h : AtPair M s C p q t x) (hp : 2≤p) (bad : ¬(p.Prime ∧ q.Prime))
    (go : reaches M x y) (rep : C (p-1) (q+1) y) : Next M s C p q t :=
  inside h go rep (by omega) (by omega) (by omega) (Rows.advanceClear h.clear rfl bad)

/-- An odd right argument can skip its even successor. -/
theorem two (h : AtPair M s C p q t x) (hp : 3≤p) (odd : q%2=1)
    (bad : ¬(p.Prime ∧ q.Prime))
    (go : reaches M x y) (rep : C (p-2) (q+2) y) : Next M s C p q t := by
  refine inside h go rep (by omega) (by omega) (by omega) ?_
  intro i j pi pj eq
  have a := Rows.advanceClear h.clear rfl bad i j pi pj eq
  by_contra! less
  have b := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pj).mp
    (Nat.dvd_of_mod_eq_zero (by omega))
  have := h.right
  omega

theorem merge (h : AtPair M s C p q t x) (hp : p.Prime) (hq : q.Prime)
    (go : reaches M x y) (rep : C a b y) (ha : 1≤a) (hb : 2≤b)
    (eq : a+b=p+q+2) (clear : EarlierClear (a+b) b) : Next M s C p q t := by
  obtain ⟨d,pos,g⟩ := go
  have := h.cost
  have := h.even
  refine ⟨a,b,t+d,y,by omega,⟨h.follow g,rep,ha,hb,by omega,clear,?_,by omega⟩,
    .inl (by omega)⟩
  intro i lo hi ev
  by_cases hit : i=p+q
  · exact ⟨p,q,hp,hq,hit.symm⟩
  exact h.past i lo (by omega) ev

theorem AtPair.beforeStop (h : AtPair M s C p q t x) (stop : HaltAt M (blank s) u) :
    t≤u := by
  obtain ⟨z,e,a⟩ := stop
  have seen := h.seen
  by_contra! lt
  rw [show t=u+(1+(t-u-1)) by omega,run_add,e,Option.bind_some,run_add] at seen
  change (step M z).bind _=some x at seen
  rw [a] at seen
  contradiction

theorem witness (g : Advance M s C) {p q t : ℕ} {x : Config k} (h : AtPair M s C p q t x)
    (stop : HaltAt M (blank s) u) : ∃ n, Bad n ∧ n≤2*u+4 := by
  rcases g h with ⟨bad,_⟩ | ⟨a,b,v,y,lt,next,_⟩
  · have := h.left
    have := h.right
    have := h.even
    have := h.beforeStop stop
    have := h.cost
    exact ⟨p+q,(Rows.badIff _).mpr ⟨by omega,h.even,bad⟩,by omega⟩
  have := next.beforeStop stop
  exact witness g next stop
termination_by u-t
decreasing_by omega

theorem AtPair.bounded (h : AtPair M s C p q t x) (bad : Bad n) :
    p+q≤n := by
  obtain ⟨lo,ev,no⟩ := (Rows.badIff _).mp bad
  by_contra! lt
  exact no (h.past n lo lt ev)

theorem complete (g : Advance M s C) {p q t : ℕ} {x : Config k} (h : AtPair M s C p q t x)
    (bad : Bad n) : ∃ m, HaltAt M (blank s) m := by
  rcases g h with ⟨_,d,z,e,f⟩ | ⟨a,b,v,y,lt,next,order⟩
  · exact ⟨t+d,z,h.follow e,f⟩
  have := next.bounded bad
  exact complete g next bad
termination_by (n-(p+q),p)
decreasing_by
  rcases order with larger|⟨same,inc⟩
  · exact Prod.Lex.left _ _ (by omega)
  · rw [same]
    exact Prod.Lex.right _ (by omega)

theorem criterion (g : Advance M s C) (h : AtPair M s C p q t x) : BlankSpec M s := by
  refine ⟨⟨?_,?_⟩,fun _ stop => witness g h stop⟩
  · rintro ⟨u,d⟩
    obtain ⟨n,bad,_⟩ := witness g h d
    exact ⟨n,bad⟩
  rintro ⟨n,bad⟩
  exact complete g h bad

theorem goal {M : Machine 17} {C : ℕ → ℕ → Config 17 → Prop}
    {x : Config 17} (g : Advance M 0 C) (h : AtPair M 0 C p q t x) : Rows.PublicGoal :=
  Rows.matchesGoal.mpr ⟨M,criterion g h⟩

end TM17.Reach
#print axioms TM17.Reach.AtPair.endOfRow
#print axioms TM17.Reach.one
#print axioms TM17.Reach.two
#print axioms TM17.Reach.merge
#print axioms TM17.Reach.goal
