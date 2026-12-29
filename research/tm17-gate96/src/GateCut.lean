import GateRay

/-!
A path which starts outside {E,J} has to cross the boundary of that set to
complete an ordinary rightward restoration. If either zero rule is absent,
the return tests prohibit that crossing.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace TM17.Gate

def sweep (m : M) : Prop :=
  ∃ (u : Word) (k : ℕ) (c : Config 17) (z t : State),
    run m (15,u) k = some c ∧
    act m c.1 (c.2 0) = some (false,true,z) ∧ c.2 1 = true ∧ c.2 2 = true ∧
    act m z true = some (true,true,t) ∧ act m t true = some (true,true,2)

def ready (m : M) : Prop := ∀ s, port s → returns m s

variable {m : M} {s t z : State}

theorem toHub {x y : Config 17} {k : ℕ}
    (a : run m x k = some y) (outside : ¬hub x.1) (inside : hub y.1) :
    ∃ (start stop : State) (b w d : Bool),
      ¬hub start ∧ hub stop ∧ act m start b = some (w,d,stop) := by
  induction k generalizing y with
  | zero =>
    change some x = some y at a
    rw [←Option.some.inj a] at inside
    contradiction
  | succ n ih =>
    change (run m x n).bind (step m) = some y at a
    obtain ⟨c,h,st⟩ := Option.bind_eq_some_iff.mp a
    by_cases e : hub c.1
    · exact ih h e
    unfold step at st
    obtain ⟨⟨w,d,q⟩,r,rfl⟩ := Option.map_eq_some_iff.mp st
    exact ⟨c.1,q,c.2 0,w,d,e,inside,r⟩

theorem noEntrance (base : Skeleton m) (h : ready m) (ht : hub t) (hz : hub z)
    (t1 : act m t true = some (true,true,2)) (z1 : act m z true = some (true,true,t))
    (t0 : act m t false = none ∨ act m t false = some (false,true,z))
    {u : Word} {k : ℕ} {x : Config 17}
    (fromP : run m (15,u) k = some x) : ¬hub x.1 := by
  intro hx
  obtain ⟨s,v,b,w,d,hs,hv,a⟩ := toHub fromP (by change ¬hub 15; unfold hub; decide) hx
  obtain ⟨p,rfl⟩ := (base.enter s b w d v a hv).resolve_left hs
  have ne : z ≠ t := by
    intro e
    rw [e,t1] at z1
    have f : t = 2 := by simpa using z1.symm
    rw [f] at ht
    exact (show ¬hub 2 by unfold hub; decide) ht
  have run1 := initial (h s p) a
  rcases inHub hz ht ne hv with rfl|rfl
  · cases d with
    | true => exact viaZ base ht t1 hz z1 (afterRight w) run1
    | false => exact leftZ base ht t1 hz z1 t0 w run1
  · cases d with
    | true => exact viaT base ht t1 (afterRight w) run1
    | false => exact leftT base ht t1 w run1

def shape (m : M) : Prop :=
  ∃ (z t : State), hub z ∧ hub t ∧ z ≠ t ∧
    act m z false = some (false,true,z) ∧ act m z true = some (true,true,t) ∧
    act m t true = some (true,true,2) ∧ act m t false ≠ none ∧
    act m t false ≠ some (false,true,z)

theorem forced (base : Skeleton m) (h : ready m) (g : sweep m) :
    shape m := by
  obtain ⟨u,k,c,z,t,r,a,_,_,z1,t1⟩ := g
  have ht := base.toC t t1
  have hz : hub z := by
    rcases base.enter z true true true t z1 ht with v|⟨_,v⟩
    · exact v
    · contradiction
  have ne : z ≠ t := by
    intro e
    rw [e,t1] at z1
    have f : t = 2 := by simpa using z1.symm
    rw [f] at ht
    exact (show ¬hub 2 by unfold hub; decide) ht
  have hc : hub c.1 := by
    rcases base.enter c.1 (c.2 0) false true z a hz with v|⟨p,e⟩
    · exact v
    · rw [e] at a
      exact (viaZ base ht t1 hz z1 (afterRight false) (initial (h c.1 p) a)).elim
  have eb : c.2 0 = false := by
    cases e : c.2 0 with
    | false => rfl
    | true =>
      rw [e] at a
      rcases inHub hz ht ne hc with eq|eq
      · rw [eq,z1] at a
        simp at a
      · rw [eq,t1] at a
        simp at a
  rw [eb] at a
  have t0 : act m t false ≠ none ∧ act m t false ≠ some (false,true,z) := by
    constructor
    · exact fun f => noEntrance base h ht hz t1 z1 (.inl f) r hc
    · exact fun f => noEntrance base h ht hz t1 z1 (.inr f) r hc
  have cz : c.1 = z :=
    (inHub hz ht ne hc).resolve_right (fun e => t0.2 (e ▸ a))
  rw [cz] at a
  exact ⟨z,t,hz,ht,ne,a,z1,t1,t0⟩

theorem required (base : Skeleton m) (h : ready m) (g : sweep m) :
    ∀ s b, six s b → act m s b ≠ none := by
  obtain ⟨z,t,hz,ht,ne,a,z1,t1,t0⟩ := forced base h g
  intro s b hs
  rcases hs with v|⟨p,rfl⟩
  · rcases inHub hz ht ne v with rfl|rfl
    · cases b
      · rw [a];simp
      · rw [z1];simp
    · cases b
      · exact t0.1
      · rw [t1];simp
  · exact defined (h s p)

#print axioms forced
#print axioms required
end TM17.Gate
