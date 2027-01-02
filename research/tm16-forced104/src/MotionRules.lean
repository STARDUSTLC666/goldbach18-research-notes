import Mathlib.Tactic.IntervalCases
/-! First reads are unconstrained except for one case split. Vertices 0 through
15 name states bijectively. At vertex 16+t we record the state before
step t of the sample. The low two bits specify the write and move. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
namespace Cut104

abbrev Machine (n : ℕ) := Fin n → Bool → Option (Bool × Bool × Fin n)
abbrev act {n : ℕ} (m : Machine n) := m
structure Sample where
  size : ℕ
  data : ℕ
  labels : ℕ

def anchors (z : Sample) (i : ℕ) := (z.labels >>> (10*i))%1024
def digit (z : Sample) (i : ℕ) := (z.data >>> (4*(i-16)))%16
def known (z : Sample) (i : ℕ) := decide (digit z i < 8)
def readBit (z : Sample) (i : ℕ) := digit z i / 4 % 2 == 1
def writeBit (z : Sample) (i : ℕ) := digit z i % 2 == 1
def direction (z : Sample) (i : ℕ) := digit z i / 2 % 2 == 1

abbrev Q := ℕ → Fin 16

def Consistent (z : Sample) (m : Machine 16) (q : Q) :=
  ∀ i, 16≤i → i<16+z.size → known z i=true →
    act m (q i) (readBit z i) = some (writeBit z i,direction z i,q (i+1))

structure Counter where
  z : Sample
  m : Machine 16
  q : Q
  steps : Consistent z m q
  unique : ∀ i j, i<16 → j<16 → q i=q j → i=j
  all : ∀ s, ∃ j, j<16 ∧ s=q j
  hole : ∃ s b, act m s b=none
structure Base (p : Counter) : Prop where
  main : ∀ i, i<14 → p.q (16+anchors p.z i)=p.q i

theorem fixed (p : Counter) (a : Base p) (i : ℕ)
    (h : decide (i<14)=true) : p.q (16+anchors p.z i)=p.q i :=
  a.main i (of_decide_eq_true h)

theorem backward (p : Counter) (i j : ℕ) (e : p.q i=p.q j) : p.q j=p.q i := e.symm

theorem chain (p : Counter) (i j k : ℕ) (a : p.q i=p.q j) (b : p.q j=p.q k) :
    p.q i=p.q k := a.trans b

def common (z : Sample) (i j : ℕ) :=
  decide (16≤i ∧ i<16+z.size ∧ 16≤j ∧ j<16+z.size ∧ known z i=true ∧ known z j=true) && (readBit z i == readBit z j)

theorem lockstep {z : Sample} {m : Machine 16} {q : Q} {i j : ℕ}
    (h : Consistent z m q) (a : common z i j=true) (e : q i=q j) :
    writeBit z i=writeBit z j ∧ direction z i=direction z j ∧ q (i+1)=q (j+1) := by
  simp only [common,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a
  obtain ⟨⟨i0,i1,j0,j1,ri,rj⟩,b⟩ := a
  have v := h i i0 i1 ri
  rw [e,b,h j j0 j1 rj] at v
  simpa only [Option.some.injEq, Prod.mk.injEq] using v.symm

theorem follow (p : Counter) (i j : ℕ) (a : common p.z i j=true) (e : p.q i=p.q j) :
    p.q (i+1)=p.q (j+1) := (lockstep p.steps a e).2.2

def conflict (z : Sample) (i j : ℕ) :=
  decide (i<16 ∧ j<16 ∧ i≠j) ||
  (common z i j && ((writeBit z i != writeBit z j) || (direction z i != direction z j)))

theorem fail (p : Counter) (i j : ℕ) (a : conflict p.z i j=true) (e : p.q i=p.q j) :
    False := by
  rw [conflict,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at a
  rcases a with ⟨l,r,n⟩|⟨g,b⟩
  · exact n (p.unique _ _ l r e)
  · obtain ⟨w,d,_⟩ := lockstep p.steps g e
    simp [w,d] at b

def Skips (p : Counter) (x y j : ℕ) := if j=y then True else p.q x≠p.q j

theorem skip (p : Counter) (i : ℕ) : Skips p i i i := by simp [Skips]

theorem take (p : Counter) (x y j : ℕ) (e : p.q x=p.q j) (h : Skips p x y j) :
    p.q x=p.q y := by
  unfold Skips at h
  split at h
  · rename_i hs;exact hs ▸ e
  · contradiction

theorem merge (p : Counter) (x y : ℕ)
    (h0 : Skips p x y 0)
    (h1 : Skips p x y 1)
    (h2 : Skips p x y 2)
    (h3 : Skips p x y 3)
    (h4 : Skips p x y 4)
    (h5 : Skips p x y 5)
    (h6 : Skips p x y 6)
    (h7 : Skips p x y 7)
    (h8 : Skips p x y 8)
    (h9 : Skips p x y 9)
    (h10 : Skips p x y 10)
    (h11 : Skips p x y 11)
    (h12 : Skips p x y 12)
    (h13 : Skips p x y 13)
    (h14 : Skips p x y 14)
    (h15 : Skips p x y 15)
    : p.q x=p.q y := by
  obtain ⟨j,l,e⟩ := p.all (p.q x)
  interval_cases j
  · exact take p x y 0 e h0
  · exact take p x y 1 e h1
  · exact take p x y 2 e h2
  · exact take p x y 3 e h3
  · exact take p x y 4 e h4
  · exact take p x y 5 e h5
  · exact take p x y 6 e h6
  · exact take p x y 7 e h7
  · exact take p x y 8 e h8
  · exact take p x y 9 e h9
  · exact take p x y 10 e h10
  · exact take p x y 11 e h11
  · exact take p x y 12 e h12
  · exact take p x y 13 e h13
  · exact take p x y 14 e h14
  · exact take p x y 15 e h15

theorem splitAll (p : Counter) (x : ℕ)
    (h0 : p.q x≠p.q 0)
    (h1 : p.q x≠p.q 1)
    (h2 : p.q x≠p.q 2)
    (h3 : p.q x≠p.q 3)
    (h4 : p.q x≠p.q 4)
    (h5 : p.q x≠p.q 5)
    (h6 : p.q x≠p.q 6)
    (h7 : p.q x≠p.q 7)
    (h8 : p.q x≠p.q 8)
    (h9 : p.q x≠p.q 9)
    (h10 : p.q x≠p.q 10)
    (h11 : p.q x≠p.q 11)
    (h12 : p.q x≠p.q 12)
    (h13 : p.q x≠p.q 13)
    (h14 : p.q x≠p.q 14)
    (h15 : p.q x≠p.q 15)
    : False := by
  obtain ⟨j,l,e⟩ := p.all (p.q x)
  interval_cases j
  · exact h0 e
  · exact h1 e
  · exact h2 e
  · exact h3 e
  · exact h4 e
  · exact h5 e
  · exact h6 e
  · exact h7 e
  · exact h8 e
  · exact h9 e
  · exact h10 e
  · exact h11 e
  · exact h12 e
  · exact h13 e
  · exact h14 e
  · exact h15 e

def Filled (p : Counter) (n : ℕ) :=
  ∀ j, j<n → (act p.m (p.q (j/2)) (j%2 == 1)).isSome=true

theorem empty (p : Counter) : Filled p 0 := by intro j g;omega

theorem addSlot (p : Counter) (j i : ℕ)
    (a : decide (16 ≤ i ∧ i < 16+p.z.size ∧ known p.z i=true ∧ readBit p.z i=(j%2 == 1))=true)
    (h : Filled p j) (e : p.q i=p.q (j/2)) : Filled p (j+1) := by
  intro k lk
  by_cases l : k=j
  · subst k
    obtain ⟨lo,hi,knownHere,b⟩ := of_decide_eq_true a
    rw [←e,←b]
    rw [p.steps i lo hi knownHere];rfl
  · exact h k (by omega)

theorem full (p : Counter) (h : Filled p 32) : False := by
  obtain ⟨s,b,eq⟩ := p.hole
  obtain ⟨j,bnd,rfl⟩ := p.all s
  cases b
  · have a := h (2*j) (by omega)
    rw [show 2*j/2=j by omega,show 2*j%2=0 by omega] at a
    change (act p.m (p.q j) false).isSome=true at a
    rw [eq] at a;contradiction
  · have a := h (2*j+1) (by omega)
    rw [show (2*j+1)/2=j by omega,show (2*j+1)%2=1 by omega] at a
    change (act p.m (p.q j) true).isSome=true at a
    rw [eq] at a;contradiction

end Cut104
