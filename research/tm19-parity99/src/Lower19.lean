import Online19
/-! A sharp conditional cost for a one-pass detector.
A reused state is called old. The conditions on old states say that they
are full, a 1R instruction remains inside this set, and a zero that returns
to M by 0L is read in a state which advances over 1 by a self-loop.
They hold for the old sixteen states once M0 has been redirected by 0R. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM19.Gate
open ZeroStart
variable {σ : Type}

structure Reserved (m : Rules σ) (old : σ → Prop) (entry : σ) : Prop where
  full : ∀ s b, old s → m s b ≠ none
  stay : ∀ s b t, old s → m s b = some (true,true,t) → old t
  back : ∀ s, old s → m s false = some (false,false,entry) →
    m s true = some (true,true,s)

def Line (m : Rules σ) (s : σ) : Nat → σ → Prop
  | 0,t => s=t
  | k+1,t => ∃ u, Line m s k u ∧ m u true = some (true,true,t)

def Release (m : Rules σ) (entry : σ) (length : ℕ) :=
  ∃ x s y, m entry false = some (false,true,x) ∧
    m x false = some (true,true,s) ∧
    Line m s length y ∧ m y false = some (false,false,entry)

variable {m : Rules σ} {old : σ → Prop} {e : σ}
theorem closed (h : Reserved m old e) {s t : σ} {k : ℕ} (a : old s) (p : Line m s k t) :
    old t := by
  induction k generalizing t with
  | zero => exact (show s=t from p) ▸ a
  | succ k ih =>
    obtain ⟨u,b,c⟩ := p
    exact h.stay _ _ _ (ih b) c

theorem uniqueLine {s i j : σ} {k : ℕ} (a : Line m s k i) (b : Line m s k j) : i=j := by
  induction k generalizing i j with
  | zero => exact (show s=i from a).symm.trans b
  | succ k ih =>
    obtain ⟨v,a,h⟩:=a
    obtain ⟨w,b,g⟩:=b
    have vw := ih a b
    subst w
    exact congrArg (fun z => z.2.2) (Option.some.inj (h.symm.trans g))

theorem need_three (h : Reserved m old e) {k : ℕ} (yes : Release m e (k+2))
    (no : ¬ Release m e (k+3)) (hole : ∃ z b, m z b = none) :
    ∃ u v z, ¬old u ∧ ¬old v ∧ ¬old z ∧ u≠v ∧ u≠z ∧ v≠z := by
  obtain ⟨x,s,y,a,b,c,d⟩ := yes
  have endloop : m y true ≠ some (true,true,y) := by
    intro loop
    exact no ⟨x,s,y,a,b,⟨y,c,loop⟩,d⟩
  have fy : ¬old y := fun u => endloop (h.back y u d)
  have fx : ¬old x := fun u => fy (closed h (h.stay _ _ _ u b) c)
  have diff : x≠y := by
    intro eq
    subst x
    rw [d] at b
    simp at b
  obtain ⟨v,g,last⟩ := c
  obtain ⟨u,_,prev⟩ := g
  have fv : ¬old v := fun o => fy (h.stay _ _ _ o last)
  have fu : ¬old u := fun o => fv (h.stay _ _ _ o prev)
  have uv : u≠v := by
    intro eq
    subst u
    have f := Option.some.inj (prev.symm.trans last)
    have vy : v=y := congrArg (fun t => t.2.2) f
    subst v
    exact endloop last
  obtain ⟨z,w,stop⟩ := hole
  have fz : ¬old z := fun o => h.full z w o stop
  cases w with
  | false =>
    exact ⟨x,y,z,fx,fy,fz,diff,
      fun e => by subst z; rw [b] at stop; contradiction,
      fun e => by subst z; rw [d] at stop; contradiction⟩
  | true =>
    exact ⟨u,v,z,fu,fv,fz,uv,
      fun e => by subst z; rw [prev] at stop; contradiction,
      fun e => by subst z; rw [last] at stop; contradiction⟩

end TM19.Gate
namespace TM19.Online
open ZeroStart S TM19.Gate
def old (s : S) := s≠X ∧ s≠Y ∧ s≠Z

theorem reserved : Reserved prog old M := by
  constructor
  · intro s b h
    cases s <;> cases b <;> simp_all [old,prog]
  · intro s b t h hit
    cases s <;> cases b <;> simp_all [old,prog] <;> subst t <;> simp
  · intro s h hit
    cases s <;> simp_all [old,prog]

theorem pairsLine (k : ℕ) : Line prog Y (2*k) Y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    exact ⟨Z,⟨Y,ih,rfl⟩,rfl⟩

theorem oddRelease (k : ℕ) : Release prog M (2*k+1) :=
  ⟨X,Y,Z,rfl,rfl,⟨Y,pairsLine k,rfl⟩,rfl⟩

theorem evenNotRelease (k : ℕ) : ¬Release prog M (2*k) := by
  rintro ⟨x,s,y,a,b,c,d⟩
  have ex : X=x := by simpa [prog] using a
  subst x
  have es : Y=s := by simpa [prog] using b
  subst s
  have ey := uniqueLine c (pairsLine k)
  subst y
  simp [prog] at d

theorem exactEvenStop (k : ℕ) (l r : Bits) :
    Stops watch ⟨M,l,false::false::pad true (2*k) (false::r)⟩ (2+2*k) := by
  have count (u : ℕ) (a : Bits) :
      iter watch ⟨Y,a,pad true (2*u) (false::r)⟩ (2*u) =
         some ⟨Y,pad true (2*u) a,false::r⟩ := by
    induction u generalizing a with
    | zero => rfl
    | succ u ih =>
      rw [Nat.mul_succ,pad_s true (2*u+1),pad_s true (2*u),
        ←pad_append true (2*u+1),←pad_append true (2*u)]
      rw [show 2*u+2=2+2*u by omega,iter_add]
      exact ih (true::true::a)
  exact ⟨_,by rw [iter_add];exact count k (true::false::l),rfl⟩
end TM19.Online
#print axioms TM19.Gate.need_three
#print axioms TM19.Online.reserved
#print axioms TM19.Online.oddRelease
#print axioms TM19.Online.exactEvenStop
#print axioms TM19.Online.evenNotRelease
