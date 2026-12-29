import SparseCert
/-! Sharp lower bound on the number of marks needed to start a search
row in Cascade17. The starting state and the position of the mark are
unrestricted. The statements concern the infinite two-sided tape. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Cascade.Sparse

def AtMostOne (c : Config 17) : Prop := ∀ i j, c.2 i=true → c.2 j=true → i=j

def dot (s : Fin 17) : ℤ → Tape 17
  | .ofNat 0 => ⟨s,[],true,[]⟩
  | .ofNat (k+1) => ⟨s,[],false,zero k [true]⟩
  | .negSucc k => ⟨s,zero k [true],false,[]⟩

theorem oneAt (k j : ℕ) : (zero k [true])[j]?.getD false=true ↔ j=k := by
  change (zero k (one 1 []))[j]?.getD false=true ↔ _
  simp [zero,one,read_rep]
  omega

theorem viewDot (s : Fin 17) (i j : ℤ) : (view (dot s i)).2 j=true ↔ j=i := by
  match i,j with
  | .ofNat 0, .negSucc _
  | .ofNat (_+1), .negSucc _
  | .negSucc _, .ofNat 0
  | .negSucc _, .ofNat (_+1) => exact iff_of_false Bool.false_ne_true (by intro h;cases h)
  | .ofNat 0, .ofNat 0
  | .ofNat 0, .ofNat (_+1)
  | .ofNat (_+1), .ofNat 0
  | .ofNat (_+1), .ofNat (_+1)
  | .negSucc _, .negSucc _ =>
    simp only [dot,view,oneAt,Int.ofNat.injEq,Int.negSucc.injEq,Nat.succ.injEq,
      Nat.zero_ne_add_one,Nat.add_one_ne_zero,Bool.false_eq_true,iff_self,List.getElem?_nil,Option.getD_none]

theorem safeDot (s : Fin 17) (i : ℤ) : Safe (dot s i) := by
  have hh : ∀ z, valid z true 0 0=true ∧ valid z false 1 0=true ∧
      valid z false 0 1=true ∧ valid z false 0 2=true := by decide +kernel
  match i with
  | .ofNat 0 => exact (hh s).1
  | .ofNat (k+1) =>
    have h : rightClass (zero k [true])=1 ∨ rightClass (zero k [true])=2 := by
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        right
        change east false (rightClass (zero k [true]))=2
        rcases ih with a|a <;> rw [a] <;> rfl
    change valid s false 0 (rightClass (zero k [true]))=true
    rcases h with a|a
    · rw [a]; exact (hh s).2.2.1
    · rw [a]; exact (hh s).2.2.2
  | .negSucc k =>
    have h : leftClass (zero k [true])=1 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        change west false (leftClass (zero k [true]))=1
        rw [ih];rfl
    change valid s false (leftClass (zero k [true])) 0=true
    rw [h];exact (hh s).2.1

theorem init {c : Config 17} (h : AtMostOne c) : ∃ x, view x=c ∧ Safe x := by
  by_cases e : ∃ i, c.2 i=true
  · obtain ⟨i,a⟩ := e
    refine ⟨dot c.1 i, ?_, safeDot _ _⟩
    refine Prod.ext ?_ ?_
    · match i with
      | .ofNat 0 | .ofNat (_+1) | .negSucc _ => rfl
    funext j
    apply Bool.eq_iff_iff.mpr
    rw [viewDot]
    exact ⟨fun hj => hj.symm ▸ a, fun hj => h j i hj a⟩
  · have zeroMask : ∀ s, valid s false 0 0=true := by decide +kernel
    refine ⟨vacant c.1,?_,zeroMask _⟩
    rw [view_vacant]
    refine Prod.ext rfl ?_
    funext j
    exact Bool.eq_iff_iff.mpr ⟨fun hf => by contradiction, fun a => (e ⟨j,a⟩).elim⟩

theorem eastEmpty {r : Bits} (h : rightClass r=0) (i : ℕ) :
    r[i]?.getD false≠true := by
  induction r generalizing i with
  | nil => simp
  | cons b r ih =>
    have e : ∀ z a, east z a=0 → z=false ∧ a=0 := by decide +kernel
    obtain ⟨rfl,g⟩ := e b (rightClass r) h
    cases i with
    | zero => exact Bool.false_ne_true
    | succ i => exact ih g i

theorem eastSingle {r : Bits} (h : rightClass r=0 ∨ rightClass r=1 ∨ rightClass r=2)
    (i j : ℕ) (a : r[i]?.getD false=true) (b : r[j]?.getD false=true) : i=j := by
  induction r generalizing i j with
  | nil => simp at a
  | cons c r ih =>
    have e : ∀ z x, east z x=0 ∨ east z x=1 ∨ east z x=2 →
        (z=false ∧ (x=0 ∨ x=1 ∨ x=2)) ∨ (z=true ∧ x=0) := by decide +kernel
    rcases e c (rightClass r) h with ⟨rfl,f⟩|⟨rfl,f⟩
    · cases i with
      | zero => contradiction
      | succ i =>
        cases j with
        | zero => contradiction
        | succ j => exact congrArg Nat.succ (ih f i j a b)
    · cases i with
      | succ i => exact (eastEmpty f i a).elim
      | zero =>
        cases j with
        | zero => rfl
        | succ j => exact (eastEmpty f j b).elim

theorem oneRight {M : Machine 17} (fit : Fits M) {c d : Config 17} {t : ℕ} (h : AtMostOne c) (g : run M c t=some d)
    (s : d.1=1 ∨ d.1=3) (b : d.2 0=true)
    (i j : ℕ) (a : d.2 (.ofNat (i+1))=true) (e : d.2 (.ofNat (j+1))=true) : i=j := by
  obtain ⟨x,rfl,k⟩ := init h
  obtain ⟨y,rfl,w⟩ := forever fit k g
  change y.s=1 ∨ y.s=3 at s
  change y.here=true at b
  unfold Safe at w
  rw [b] at w
  have v : ∀ l r, valid 3 true l r=true → r=0 ∨ r=2 := by decide +kernel
  have u : rightClass y.right=0 ∨ rightClass y.right=2 := by
    rcases s with s|s
    · rw [s] at w; exact readB _ _ w
    · rw [s] at w; exact v _ _ w
  exact eastSingle (r:=y.right) (u.imp_right Or.inr) i j a e

theorem noPairFor {M : Machine 17} (fit : Fits M) {c : Config 17} (h : AtMostOne c) (p q t : ℕ) (l r : Bits) :
    run M c t≠some (view (pair p q l r)) := by
  intro g
  have eq := oneRight fit h g (Or.inl rfl) rfl (q+1) (q+2)
  have b : ∀ i, q+1≤i → i≤q+2 →
      (view (pair p q l r)).2 (.ofNat (i+1))=true := by
    intro i hi e
    change (zero (q+1) (one 2 r))[i]?.getD false=true
    simp [zero,one,read_rep]
    omega
  have := eq (b _ (by omega) (by omega)) (b _ (by omega) (by omega))
  omega

theorem noPair {c : Config 17} (h : AtMostOne c) (p q t : ℕ) (l r : Bits) :
    run board c t≠some (view (pair p q l r)) := noPairFor table h p q t l r

theorem noPatch {M : Machine 17}
    (eq : ∀ s b, s≠16 ∨ b=false → act M s b=none ∨ act M s b=act board s b)
    {c : Config 17} (h : AtMostOne c) (p q t : ℕ) (l r : Bits) :
    run M c t≠some (view (pair p q l r)) := noPairFor (editQ eq) h p q t l r

end TM17.Cascade.Sparse
#print axioms TM17.Cascade.Sparse.oneRight
#print axioms TM17.Cascade.Sparse.noPair
#print axioms TM17.Cascade.Sparse.noPatch
