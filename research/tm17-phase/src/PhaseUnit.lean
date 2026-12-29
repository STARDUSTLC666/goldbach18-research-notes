import PhaseRows
/-! Two mirror pairs surviving the first three exact restarts.
For any tape fragments a divisor marker of size one shortens that trial. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4500
namespace TM17.Phase.Four
open TM17.Phase
/-- Swap C and P and choose I or O for the zero exit of the sweep. -/
def fill (swap detour : Bool) : Free :=
  let c : Fin 17 := if swap then 15 else 2
  let p : Fin 17 := if swap then 2 else 15
  let cr : Row 17 := (some (true,false,c),some (false,false,p))
  let pr : Row 17 := (some (false,true,if detour then 14 else 8),some (true,false,p))
  ⟨if swap then pr else cr, some (true,true,c), if swap then cr else pr⟩

def extra (d : Bool) := if d then 2 else 0
def unitCost (jump : Bool) (n : ℕ) := 2*n+6+extra jump
def scanner (swap : Bool) : Fin 17 := if swap then 2 else 15
theorem sweepBack (swap jump : Bool) (k : ℕ) (hk : 1≤k) (l r : Bits) :
    Go (table (fill swap jump)) (2*k+7+extra jump)
      (L (scanner swap) (one (k+2) (false::l)) (false::r)) (trial (k+1) l r) := by
  let y : Fin 17 := if swap then 2 else 15
  let a := false::l
  let b := false::r
  have rev := Go.sweepL (show act (table (fill swap jump)) y true=some (true,false,y)
      from by cases swap <;> rfl) (k+2) a b
  have post : Go (table (fill swap jump)) (5+(if jump then 2 else 0))
      (L y a (one (k+2) b)) (R 1 (true::true::a) (one k b)) := by
    cases jump <;> cases swap <;> cases k <;> first | rfl | omega
  have clear := Go.sweepR (show act (table (fill swap jump)) 1 true=some (false,true,1) from rfl)
    k (true::true::a) b
  exact ((rev.plus post).plus clear).time (by unfold extra;omega)

theorem shorten (swap jump : Bool) (n : ℕ) (hn : 3≤n) (l r : Bits) :
    Go (table (fill swap jump)) (unitCost jump n) (gate n 1 l r) (trial (n-1) l (true::r)) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
  let y : Fin 17 := if swap then 2 else 15
  let a := false::l
  let b := false::true::r
  have pre : Go (table (fill swap jump)) 3 (gate (k+2) 1 l r)
      (L y (one (k+2) a) b) := by cases swap <;> rfl
  exact (pre.plus (sweepBack swap jump k (by omega) l (true::r))).time (by unfold unitCost;omega)

theorem unitReturn (swap jump : Bool) (n q : ℕ) (hn : 3≤n) (l r : Bits) :
    Go (table (fill swap jump)) (unitCost jump n) (gate n 1 (false::l) (one (q+1) (false::r)))
      (point (n-1) (q+1) l r) := shorten swap jump n hn _ _

/-- If the marker has more than one bit, the original gap remains. -/
theorem splitReturn (s d : Bool) (n a : ℕ) (ha : 2≤a) (hn : a<n) (l r : Bits) :
    Go (table (fill s d)) (2*(n-a)+9+extra d) (gate n a l r)
      (trial (n-a+1) l (one (a-2) (false::r))) := by
  obtain ⟨b,rfl⟩ : ∃ b,a=b+2 := ⟨a-2,by omega⟩
  have pre : Go (table (fill s d)) 2 (gate n (b+2) l r)
      (L (scanner s) (one (n-(b+2)+2) (false::l)) (false::one b (false::r))) := by
    cases s <;> rfl
  exact (pre.plus (sweepBack s d (n-(b+2)) (by omega) l (one b (false::r)))).time (by omega)

def liftTime (d : Bool) (p q : ℕ) := both p q + reload p q + unitCost d (p+q)

theorem liftPair (s d : Bool) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (big : 3≤q) (he : 2∣p+q)
    (clean : ∀ m, 3≤m → m<q → ¬m∣p+q) (l r : Bits) :
    Go (table (fill s d)) (liftTime d p q) (point p q l (false::false::r))
      (point (p+q-1) 3 l r) := by
  obtain ⟨a,pos,u,g⟩ := restore (fill s d) hp hq big he
  have le := u.2.1
  have eq : a=1 := by
    by_contra neq
    exact clean (a+1) (by omega) (by omega) u.1
  subst a
  exact (g l r).plus (unitReturn s d (p+q) 2 (by omega) l r)

theorem liftThree (s d : Bool) {p : ℕ} (hp : p.Prime) (odd : 2∣p+3) (l r : Bits) :
    Go (table (fill s d)) (liftTime d p 3) (point p 3 l (false::false::r))
      (point (p+2) 3 l r) := by
  exact liftPair s d hp (q:=3) (by decide) (by decide) odd (by intros;omega) l r

end TM17.Phase.Four
#print axioms TM17.Phase.Four.unitReturn
#print axioms TM17.Phase.Four.splitReturn
#print axioms TM17.Phase.Four.liftPair
#print axioms TM17.Phase.Four.liftThree
