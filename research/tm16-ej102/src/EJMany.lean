import EJBarrier
/-! Uniform obstruction to any fixed number of candidate left operands
chosen as functions of the largest eligible prime. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM102.EJ

/-- The bound M is chosen before seeing the offsets. Adding the next
constraint enlarges the step from m to 2*m*(m+1). The old constraints are
preserved and the new sum is a proper multiple of m+1. -/
theorem simultaneous (r : ℕ) :
    ∃ m, 0 < m ∧ ∀ f : ℕ → ℕ, ∃ x, 0 < x ∧ x ≤ m ∧
      ∀ i, i < r → ∀ t, ¬ (x+t*m+f i).Prime := by
  induction r with
  | zero =>
    refine ⟨1,by omega,?_⟩
    intro f
    exact ⟨1,by omega,by omega,fun _ h => False.elim (by omega)⟩
  | succ r ih =>
    obtain ⟨m,mp,h⟩ := ih
    refine ⟨2*m*(m+1),by positivity,?_⟩
    intro f
    obtain ⟨x,xp,xu,old⟩ := h f
    let u := (x+f r)%(m+1)
    have ul : u < m+1 := Nat.mod_lt _ (by omega)
    have mu : u*m ≤ m*m := Nat.mul_le_mul_right m (by omega)
    have mm : m+1 ≤ m*(m+1) := Nat.le_mul_of_pos_left _ mp
    let y := x+u*m+m*(m+1)
    have yp : 0 < y := by unfold y;omega
    have yu : y ≤ 2*m*(m+1) := by unfold y;nlinarith
    refine ⟨y,yp,yu,?_⟩
    intro i hi t
    by_cases e : i=r
    · subst i
      have eq : x+f r = u + (m+1)*((x+f r)/(m+1)) := (Nat.mod_add_div _ _).symm
      have factor : m+1 ∣ y+t*(2*m*(m+1))+f r := by
        refine ⟨(x+f r)/(m+1)+u+m+2*m*t,?_⟩
        unfold y
        calc
          _ = x+f r + u*m+m*(m+1)+t*(2*m*(m+1)) := by ring
          _ = _ := by
            conv_lhs => rw [eq]
            ring
      have proper : m+1 < y+t*(2*m*(m+1))+f r := by unfold y;omega
      exact fun pr => (Nat.prime_def_lt'.mp pr).2 _ (by omega) proper factor
    · have eq : y+t*(2*m*(m+1))+f i =
          x+(u+(m+1)+t*(2*(m+1)))*m+f i := by unfold y;ring
      rw [eq]
      exact old i (by omega) _

/-- Any r proposed left operands fixed by the largest eligible prime can
simultaneously fail throughout k+1 consecutive rows. They need not be
prime or distinct. In particular this applies to the top r primes. -/
theorem manyCorridor (a b k r : ℕ) (candidate : ℕ → ℕ → ℕ)
    (under : ∀ p i, i < r → candidate p i ≤ p) :
    ∃ n p, a < n ∧ 3 ≤ p ∧ p.Prime ∧
      ∀ j, n ≤ j → j ≤ n+k → pick j=p ∧
      ∀ i, i < r → b < j-candidate p i ∧ ¬(j-candidate p i).Prime := by
  obtain ⟨m,_,h⟩ := simultaneous (r*(k+1))
  obtain ⟨p,pl,big,prime,flat⟩ := plateau a (b+2) (m+k) (by omega)
  let f := fun z : ℕ => b+2+(p-candidate p (z/(k+1)))+z%(k+1)
  obtain ⟨x,xp,xu,v⟩ := h f
  let n := p+(b+2)+x
  have ndef : n=p+(b+2)+x := rfl
  refine ⟨n,p,by omega,big,prime,?_⟩
  intro j lo hi
  have eq : p+(j-p)=j := by omega
  have good := (flat (j-p) (by omega) (by omega)).1
  rw [eq] at good
  refine ⟨good,?_⟩
  intro i il
  have small := under p i il
  refine ⟨by omega,?_⟩
  let d := j-n
  have dl : d < k+1 := by unfold d;omega
  have idx : d+(k+1)*i < r*(k+1) := by
    have a1 := Nat.mul_le_mul_left (k+1) (show i+1 ≤ r by omega)
    rw [Nat.mul_succ,Nat.mul_comm (k+1) r] at a1
    omega
  have z := v _ idx 0
  unfold f at z
  rw [Nat.add_mul_div_left (y:=k+1) _ _ (by omega),Nat.div_eq_of_lt dl,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt dl,Nat.zero_add] at z
  have e : j-candidate p i = x+0*m+(b+2+(p-candidate p i)+d) := by unfold d;omega
  rw [e]
  exact z

/-- Bounded progress even when a fixed finite list of alternatives is
allowed for each first prime. Only a row-level rule on joint failure is
assumed. All other behavior may depend on arbitrary memory. -/
theorem manyBarrier (s : ℕ → ℕ) (b k r : ℕ) (candidate : ℕ → ℕ → ℕ)
    (under : ∀ p i, i < r → candidate p i ≤ p)
    (move : ∀ t, s (t+1) ≤ s t+k)
    (miss : ∀ t, (∀ i, i < r →
       b < s t-candidate (pick (s t)) i ∧ ¬(s t-candidate (pick (s t)) i).Prime) →
       s (t+1) ≤ s t) :
    ∃ bound, ∀ t, s t ≤ bound := by
  obtain ⟨n,p,lo,_,_,wall⟩ := manyCorridor (s 0) b k r candidate under
  refine ⟨n+k,?_⟩
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases le : n ≤ s t
    · obtain ⟨eq,all⟩ := wall (s t) le ih
      apply le_trans (miss t _) ih
      rw [eq]
      exact all
    · have := move t
      omega

/-- Decreasing list of primes, padded by zeros after the last prime. -/
def top (p : ℕ) : ℕ → ℕ
  | 0 => p
  | i+1 => Nat.findGreatest Nat.Prime (top p i-1)

theorem topLe (p i : ℕ) : top p i ≤ p := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [top]
    exact (Nat.findGreatest_le _).trans ((Nat.sub_le _ _).trans ih)

theorem topBarrier (s : ℕ → ℕ) (b k r : ℕ)
    (move : ∀ t, s (t+1) ≤ s t+k)
    (miss : ∀ t, (∀ i, i < r →
       b < s t-top (pick (s t)) i ∧ ¬(s t-top (pick (s t)) i).Prime) →
       s (t+1) ≤ s t) :
    ∃ bound, ∀ t, s t ≤ bound :=
  manyBarrier s b k r top (fun p i _ => topLe p i) move miss

end TM102.EJ
#print axioms TM102.EJ.simultaneous
#print axioms TM102.EJ.manyCorridor
#print axioms TM102.EJ.manyBarrier
#print axioms TM102.EJ.topBarrier
