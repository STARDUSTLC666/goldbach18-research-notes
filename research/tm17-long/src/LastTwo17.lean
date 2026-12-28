import Std
/- A two-cell obstruction for arbitrary deterministic binary machines.
   Coordinates are absolute. Paths need only be defined up to their
   respective first returns. -/
set_option autoImplicit false
namespace LastTwo17
variable {S : Type}

structure Config (S : Type) where
  st : S
  head : Int
  cell : Int → Bool

abbrev Machine (S : Type) := S → Bool → Option (S × Bool × Bool)
abbrev Path (S : Type) := Nat → Config S

def Valid (M : Machine S) (X : Path S) (T : Nat) : Prop :=
  ∀ k, k < T → ∃ (w d : Bool),
    M (X k).st ((X k).cell (X k).head) = some ((X (k+1)).st,w,d) ∧
    (X (k+1)).head = (X k).head + (if d then 1 else -1) ∧
    ∀ i, (X (k+1)).cell i = if i=(X k).head then w else (X k).cell i

def First (X : Path S) (T : Nat) (b : S) : Prop :=
  (X T).st=b ∧ (X T).cell (X T).head=false ∧
    ∀ k, k<T → (X k).st=b → (X k).cell (X k).head ≠ false

def Blind (X : Path S) (T : Nat) (lo a : Int) : Prop :=
  (∀ k, k<T → (X k).head≤a) ∧
  ∀ j k, j<k → k<T → (X j).head<lo → (X k).head<a-1

def Pair (x : Config S) (p q : Int) : Prop :=
  ∀ i : Int, x.cell i=true ↔
    i=x.head-p-1 ∨ i=x.head-p ∨ (x.head<i ∧ i≤x.head+q)

def Agree (x y : Config S) (lo a : Int) : Prop :=
  x.st=y.st ∧ x.head=y.head ∧ ∀ i, lo≤i → i≤a → x.cell i=y.cell i

def Ends (x y : Config S) (a : Int) := ∀ i, a-1≤i → i≤a → x.cell i=y.cell i

variable {M : Machine S} {X Y : Path S} {T U : Nat} {lo a : Int}

private theorem same {j : Nat} (v : Valid M X T) (h : j ≤ T) (i : Int)
    (no : ∀ k, j≤k → k<T → (X k).head ≠ i) : (X T).cell i=(X j).cell i := by
  suffices aux : ∀ t, j≤t → t≤T → (X t).cell i=(X j).cell i from aux T h (by omega)
  intro t
  induction t with
  | zero =>
    intro e _
    rw [show j=0 by omega]
  | succ k ih =>
    intro e g
    by_cases hh : j=k+1
    · rw [hh]
    obtain ⟨w,d,_,_,cells⟩ := v k (by omega)
    rw [cells,ite_eq_right (Ne.symm (no k (by omega) (by omega)))]
    exact ih (by omega) (by omega)

private theorem left {j : Nat} (v : Valid M X T) (h : j ≤ T)
    (blind : Blind X T lo a) (ll : lo≤a-1) (inside : (X j).head<lo)
    (i : Int) (hi : a-1≤i) : (X T).cell i=(X j).cell i := by
  apply same v h
  intro k jk kt
  by_cases e : j=k
  · subst k; omega
  have := blind.2 j k (by omega) kt inside
  omega

private theorem freeze {j : Nat} (v : Valid M X T) (w : Valid M Y U)
    (h : j≤T) (g : j≤U) (u : Blind X T lo a) (z : Blind Y U lo a)
    (ll : lo≤a-1) (ag : Agree (X j) (Y j) lo a) (e : (X j).head<lo) :
    Ends (X T) (Y U) a := by
  intro i hi ht
  rw [left v h u ll e i hi,left w g z ll (by rw [←ag.2.1];exact e) i hi]
  exact ag.2.2 i (by omega) ht

private theorem sync (v : Valid M X T) (w : Valid M Y U)
    (u : Blind X T lo a) (z : Blind Y U lo a) (ll : lo≤a-1)
    (initial : Agree (X 0) (Y 0) lo a) (j : Nat) (h : j≤T) (g : j≤U) :
    Agree (X j) (Y j) lo a ∨ Ends (X T) (Y U) a := by
  induction j with
  | zero => exact .inl initial
  | succ k ih =>
    rcases ih (by omega) (by omega) with ag|ok
    · by_cases e : (X k).head<lo
      · exact .inr (freeze v w (by omega) (by omega) u z ll ag e)
      have ht := u.1 k (by omega)
      have eq := ag.2.2 (X k).head (by omega) ht
      obtain ⟨b,d,act,mov,cell⟩ := v k (by omega)
      obtain ⟨c,f,act',mov',cell'⟩ := w k (by omega)
      rw [eq,ag.1,ag.2.1,act'] at act
      have eql := Option.some.inj act
      simp only [Prod.mk.injEq] at eql
      obtain ⟨state,rfl,rfl⟩ := eql
      left
      refine ⟨state.symm,by rw [mov,mov',ag.2.1],?_⟩
      intro i l r
      rw [cell,cell',ag.2.1,ag.2.2 i l r]
    · exact .inr ok

private theorem completed {b : S} (v : Valid M X T) (w : Valid M Y U)
    (u : Blind X T lo a) (z : Blind Y U lo a) (ll : lo≤a-1)
    (initial : Agree (X 0) (Y 0) lo a)
    (f : First X T b) (g : First Y U b) : Ends (X T) (Y U) a := by
  rcases Nat.lt_or_ge T U with h|h
  · rcases sync v w u z ll initial T (by omega) (by omega) with ag|ok
    · by_cases e : (X T).head<lo
      · exact freeze v w (by omega) (by omega) u z ll ag e
      have ht := z.1 T h
      exfalso
      apply g.2.2 T h (ag.1.symm.trans f.1)
      rw [←ag.2.1,←ag.2.2 _ (by omega) (ag.2.1 ▸ ht)]
      exact f.2.1
    · exact ok
  · rcases sync v w u z ll initial U h (by omega) with ag|ok
    · by_cases eq : T=U
      · subst T
        exact fun i l r => ag.2.2 i (by omega) r
      by_cases e : (X U).head<lo
      · exact freeze v w h (by omega) u z ll ag e
      have ht := u.1 U (by omega)
      exfalso
      apply f.2.2 U (by omega) (ag.1.trans g.1)
      rw [ag.2.2 _ (by omega) ht,ag.2.1]
      exact g.2.1
    · exact ok

/-- Either a machine reads beyond the right separator, or one of the
two trajectories comes back to the final two cells after leaving the
common interval on the left. Both output positions are arbitrary. -/
theorem lastTwo {b : S} {r x y z : Int} (v : Valid M X T) (w : Valid M Y U)
    (ll : lo≤a-1) (hr : 1≤r) (hx : 1≤x) (hy : 1≤y) (hz : 2≤z)
    (initial : Agree (X 0) (Y 0) lo a)
    (suffix : ∀ i : Int, a<i → ((X 0).cell i=true ↔ i≤a+r))
    (empty : ∀ i : Int, a<i → (Y 0).cell i=false)
    (f : First X T b) (g : First Y U b)
    (lp : Pair (X T) x (r+1)) (rp : Pair (Y U) y z) :
    ¬(Blind X T lo a ∧ Blind Y U lo a) := by
  rintro ⟨u,t⟩
  have both := completed v w u t ll initial f g
  have endL : ∀ i : Int, a<i → ((X T).cell i=true ↔ i≤a+r) := by
    intro i hi
    rw [same v (Nat.zero_le T) i (fun k _ lt => by have := u.1 k lt; omega)]
    exact suffix i hi
  have endR : ∀ i : Int, a<i → (Y U).cell i=false := by
    intro i hi
    rw [same w (Nat.zero_le U) i (fun k _ lt => by have := t.1 k lt; omega)]
    exact empty i hi
  have bound := (lp (a+r)).mp ((endL (a+r) (by omega)).mpr (by omega))
  have top := (lp ((X T).head+(r+1))).mpr (by omega)
  have up := (endL _ (by omega)).mp top
  have hL : (X T).head=a-1 := by omega
  have one : (Y U).cell a=true := by
    rw [←both a (by omega) (by omega)]
    exact (lp a).mpr (by omega)
  have low := (rp a).mp one
  have high : (Y U).head+z≤a := by
    by_cases e : (Y U).head+z≤a
    · exact e
    have tt := (rp ((Y U).head+z)).mpr (by omega)
    rw [endR _ (by omega)] at tt
    contradiction
  have bad := (rp (a-1)).mpr (by omega)
  rw [←both (a-1) (by omega) (by omega),←hL,f.2.1] at bad
  contradiction

end LastTwo17
#print axioms LastTwo17.lastTwo

namespace LastTwo17
variable {S : Type} {M : Machine S} {X Y : Path S} {T U : Nat}

private theorem unitSpeed {j k : Nat} (v : Valid M X T) (l : j≤k) (r : k≤T) :
    (X j).head-((k:Int)-j) ≤ (X k).head ∧
    (X k).head ≤ (X j).head+((k:Int)-j) := by
  induction k with
  | zero => rw [show j=0 by omega];omega
  | succ k ih =>
    by_cases h : j=k+1
    · rw [h];omega
    have b := ih (by omega) (by omega)
    obtain ⟨w,d,_,walk,_⟩ := v k (by omega)
    cases d <;> simp at walk <;> omega

def Visit (X : Path S) (T : Nat) (u a : Int) : Prop :=
  (∃ k, k<T ∧ a<(X k).head) ∨
  ∃ j k, j<k ∧ k<T ∧ (X j).head < -u-2 ∧ a-1≤(X k).head ∧
    u+a+2≤(k:Int)-j ∧ 2*u+a+5≤(k:Int)

private theorem orVisit {u a : Int} (v : Valid M X T) (start : (X 0).head=0)
   (no : ¬ Visit X T u a) : Blind X T (-u-2) a := by
  constructor
  · intro k t
    by_cases e : (X k).head≤a
    · exact e
    exact False.elim (no (.inl ⟨k,t,by omega⟩))
  intro j k jlt klt far
  by_cases e : (X k).head<a-1
  · exact e
  have x := unitSpeed v (Nat.zero_le j) (by omega)
  have y := unitSpeed v (Nat.le_of_lt jlt) (by omega)
  exact False.elim (no (.inr ⟨j,k,jlt,klt,far,by omega,by omega,by omega⟩))

/-- If neither path reads the right suffix, returning to the last
two cells from beyond the left guard costs at least u+a+2 moves. -/
theorem visitRequired {b : S} {a u r x y z : Int}
    (v : Valid M X T) (w : Valid M Y U)
    (hu : 1≤u) (ha : 1≤a) (hr : 1≤r) (hx : 1≤x) (hy : 1≤y) (hz : 2≤z)
    (start : (X 0).head=0)
    (initial : Agree (X 0) (Y 0) (-u-2) a)
    (suffix : ∀ i : Int, a<i → ((X 0).cell i=true ↔ i≤a+r))
    (empty : ∀ i : Int, a<i → (Y 0).cell i=false)
    (f : First X T b) (g : First Y U b)
    (lp : Pair (X T) x (r+1)) (rp : Pair (Y U) y z) :
    Visit X T u a ∨ Visit Y U u a := by
  by_cases h : Visit X T u a
  · exact .inl h
  by_cases j : Visit Y U u a
  · exact .inr j
  exact False.elim (lastTwo v w (by omega) hr hx hy hz initial suffix empty f g lp rp
    ⟨orVisit v start h,orVisit w (initial.2.1.symm.trans start) j⟩)

end LastTwo17
#print axioms LastTwo17.visitRequired

namespace LastTwo17
variable {S : Type} {M : Machine S} {X Y : Path S} {T U : Nat}

def leftInput (d : S) (u a r : Int) : Config S :=
  ⟨d,0,fun i => decide ((-u-1≤i ∧ i≤ -2) ∨ (0≤i ∧ i<a) ∨ (a<i ∧ i≤a+r))⟩

def rightInput (d : S) (p u a : Int) : Config S :=
  ⟨d,0,fun i => decide ((-u-p-2≤i ∧ i≤ -u-3) ∨ (-u-1≤i ∧ i≤ -2) ∨ (0≤i ∧ i<a))⟩

theorem concrete {b d : S} {a u r p x y z : Int}
    (v : Valid M X T) (w : Valid M Y U)
    (hu : 1≤u) (ha : 1≤a) (hr : 1≤r) (hx : 1≤x) (hy : 1≤y) (hz : 2≤z)
    (l : X 0=leftInput d u a r) (t : Y 0=rightInput d p u a)
    (f : First X T b) (g : First Y U b)
    (lp : Pair (X T) x (r+1)) (rp : Pair (Y U) y z) :
    Visit X T u a ∨ Visit Y U u a := by
  refine visitRequired v w hu ha hr hx hy hz ?_ ?_ ?_ ?_ f g lp rp
  · rw [l];rfl
  · rw [l,t]
    refine ⟨rfl,rfl,?_⟩
    intro i low high
    apply Bool.eq_iff_iff.mpr
    simp only [leftInput,rightInput,decide_eq_true_eq]
    omega
  · intro i bigger
    rw [l]
    simp only [leftInput,decide_eq_true_eq]
    omega
  · intro i bigger
    rw [t]
    simp only [rightInput,decide_eq_false_iff_not]
    omega

end LastTwo17
#print axioms LastTwo17.concrete
