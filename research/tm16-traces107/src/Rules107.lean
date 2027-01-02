import Mathlib.Tactic.IntervalCases
/-! Small proof rules for identifying a table from partial observations.
Adapted from R105 InferRules. Code 8 is a missing transition on zero,
and 9 is a gap between independent experiments. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
namespace Shape107

abbrev Machine (n : ℕ) := Fin n → Bool → Option (Bool × Bool × Fin n)
abbrev act {n : ℕ} (m : Machine n) := m
structure Sample where
  size : ℕ
  data : ℕ
  labels : ℕ

def anchors (z : Sample) (i : ℕ) := (z.labels >>> (11*i))%2048
def digit (z : Sample) (i : ℕ) := (z.data >>> (4*(i-16)))%16
def known (z : Sample) (i : ℕ) := decide (digit z i < 8)
def readBit (z : Sample) (i : ℕ) := digit z i / 4 % 2 == 1
def writeBit (z : Sample) (i : ℕ) := digit z i % 2 == 1
def direction (z : Sample) (i : ℕ) := digit z i / 2 % 2 == 1

abbrev Q := ℕ → Fin 16


abbrev Table := Machine 16
abbrev Instruction := Option (Bool × Bool × Fin 16)
-- v=0 is Quick16. See tables.txt for the nine cases.
def word : ℕ := 2534878819532756279011789370065302774444735910941706367876102263589
def slot (v j : ℕ) :=
  let old := (word >>> (7*j))%128
  if j=31 then (if v<2 then 12 else 0)
  else if v<4 then (if j=24 then (if v%2=1 then 29 else 18) else old)
  else if j=10 then (if v=6 ∨ v=7 then 53 else 60)
  else if j=11 then (if v=6 ∨ v=7 then 32 else (if v=5 then 42 else 35))
  else if j=22 then (if v=6 ∨ v=7 then 28 else 21)
  else if j=24 then (if v=6 ∨ v=7 ∨ v=8 then 53 else 60)
  else if j=25 then (if v=6 then 35 else if v=7 then 42 else 32)
  else old
def allowed (v : ℕ) := decide (v<9)
def readSlot (e : Q) (u : ℕ) : Instruction :=
  if u=64 then none else some (u/32==1,u/16%2==1,e (u%16))
def Entry (m : Table) (e : Q) (v j : ℕ) :=
  m (e (j/2)) (j%2==1)=readSlot e (slot v j)
def Numbering (e : Q) := (∀ i j, i<16 → j<16 → e i=e j → i=j) ∧
  (∀ s, ∃ j, j<16 ∧ s=e j)
def Classified (m : Table) :=
  ∃ v e, allowed v=true ∧ Numbering e ∧ ∀ j, j<32 → Entry m e v j

def obs (z : Sample) (i : ℕ) := decide (16≤i ∧ i<16+z.size ∧ digit z i≤8)
def answer (z : Sample) (i : ℕ) (s : Fin 16) : Instruction :=
  if digit z i=8 then none else some (writeBit z i,direction z i,s)
def Consistent (z : Sample) (m : Table) (q : Q) :=
  ∀ i, obs z i=true → m (q i) (readBit z i)=answer z i (q (i+1))

structure Counter where
  z : Sample
  m : Table
  q : Q
  steps : Consistent z m q
  unique : ∀ i j, i<16 → j<16 → q i=q j → i=j
  all : ∀ s, ∃ j, j<16 ∧ s=q j
  denied : ¬ Classified m
structure Base (p : Counter) : Prop where
  main : ∀ i, i<14 → p.q (16+anchors p.z i)=p.q i

theorem fixed (p : Counter) (a : Base p) (i : ℕ)
    (h : decide (i<14)=true) : p.q (16+anchors p.z i)=p.q i :=
  a.main i (of_decide_eq_true h)

theorem backward (p : Counter) (i j : ℕ) (e : p.q i=p.q j) : p.q j=p.q i := e.symm

theorem chain (p : Counter) (i j k : ℕ) (a : p.q i=p.q j) (b : p.q j=p.q k) :
    p.q i=p.q k := a.trans b


def common (z : Sample) (i j : ℕ) :=
  obs z i && obs z j && (readBit z i == readBit z j)
def conflict (z : Sample) (i j : ℕ) :=
  decide (i<16 ∧ j<16 ∧ i≠j) || (common z i j && (decide (digit z i=8) != decide (digit z j=8) ||
    (writeBit z i != writeBit z j) || (direction z i != direction z j)))

theorem lockstep {z : Sample} {m : Table} {q : Q} {i j : ℕ}
    (h : Consistent z m q) (a : common z i j=true) (e : q i=q j) :
    answer z i (q (i+1))=answer z j (q (j+1)) := by
  simp only [common,Bool.and_eq_true,beq_iff_eq] at a
  rw [←h _ a.1.1,e,a.2,h _ a.1.2]

theorem follow (p : Counter) (i j : ℕ)
    (a : (common p.z i j && !(digit p.z i == 8))=true) (e : p.q i=p.q j) :
    p.q (i+1)=p.q (j+1) := by
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at a
  have h := lockstep p.steps a.1 e
  simp only [answer,ite_eq_right a.2] at h
  split at h <;> simp_all

theorem incompatible {z : Sample} {m : Table} {q : Q} {i j : ℕ}
    (h : Consistent z m q) (a : common z i j=true) (e : q i=q j)
    (b : (decide (digit z i=8) != decide (digit z j=8) ||
       (writeBit z i != writeBit z j) || (direction z i != direction z j))=true) :
    False := by
  have c := lockstep h a e
  simp only [answer] at c
  by_cases u : digit z i=8 <;> by_cases v : digit z j=8 <;> simp [u,v] at c
  · simp [writeBit,direction,u,v] at b
  · simp [u,v,c.1,c.2.1] at b

theorem fail (p : Counter) (i j : ℕ) (a : conflict p.z i j=true) (e : p.q i=p.q j) :
    False := by
  rw [conflict,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at a
  rcases a with ⟨l,r,n⟩|⟨g,b⟩
  · exact n (p.unique _ _ l r e)
  · exact incompatible p.steps g e b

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


def perm (w i : ℕ) := (w >>> (4*i))%16
def chart (p : Counter) (w : ℕ) : Q := fun i => p.q (perm w i)
def checkPerm (w : ℕ) := decide (∀ i : Fin 16,
  perm w (perm w (16+i.val))=i.val ∧ perm w (16+perm w i.val)=i.val)
theorem numbering (p : Counter) (w : ℕ) (ok : checkPerm w=true) : Numbering (chart p w) := by
  have g := of_decide_eq_true ok
  have b (n : ℕ) : perm w n<16 := Nat.mod_lt _ (by decide)
  constructor
  · intro i j il jl e
    have t := p.unique _ _ (b i) (b j) e
    exact (g ⟨i,il⟩).2.symm.trans ((congrArg (fun u => perm w (16+u)) t).trans (g ⟨j,jl⟩).2)
  · intro s
    obtain ⟨j,h,rfl⟩ := p.all s
    exact ⟨_,b (16+j),congrArg p.q (g ⟨j,h⟩).1.symm⟩

def Filled (p : Counter) (w v n : ℕ) := ∀ j, j<n → Entry p.m (chart p w) v j
theorem empty (p : Counter) (w v : ℕ) : Filled p w v 0 := by intro j g;omega

def okEntry (z : Sample) (v j i : ℕ) :=
  obs z i && (readBit z i == (j%2==1)) && (decide (digit z i=8) == decide (slot v j=64)) &&
    (decide (digit z i=8) ||
       (writeBit z i == (slot v j/32==1)) && (direction z i == (slot v j/16%2==1)))
theorem add (p : Counter) (w v j i : ℕ)
    (a : okEntry p.z v j i=true) (h : Filled p w v j)
    (e : p.q i=chart p w (j/2)) (f : p.q (i+1)=chart p w (slot v j%16) ∨ digit p.z i=8) :
    Filled p w v (j+1) := by
  intro k hk
  by_cases l : k=j
  · subst k
    simp only [okEntry,Bool.and_eq_true,beq_iff_eq] at a
    obtain ⟨⟨⟨g,r⟩,c⟩,d⟩ := a
    unfold Entry
    rw [←e,←r,p.steps i g]
    by_cases u : digit p.z i=8
    · have t : slot v j=64 := of_decide_eq_true (c.symm.trans (decide_eq_true u))
      simp [answer,readSlot,u,t]
    · have t : slot v j≠64 := fun eq => u (of_decide_eq_true (c.trans (decide_eq_true eq)))
      simp only [u,decide_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at d
      simp [answer,readSlot,u,t,d.1,d.2,f.resolve_right u]
  · exact h k (by omega)

theorem normalSlot (p : Counter) (w v j i : ℕ)
    (a : okEntry p.z v j i=true) (h : Filled p w v j)
    (e : p.q i=chart p w (j/2)) (f : p.q (i+1)=chart p w (slot v j%16)) :
    Filled p w v (j+1) := add p w v j i a h e (.inl f)
theorem missingSlot (p : Counter) (w v j i : ℕ)
    (a : okEntry p.z v j i=true) (h : Filled p w v j)
    (e : p.q i=chart p w (j/2)) (f : decide (digit p.z i=8)=true) :
    Filled p w v (j+1) := add p w v j i a h e (.inr (of_decide_eq_true f))
theorem full (p : Counter) (w v : ℕ) (ok : checkPerm w=true) (good : allowed v=true)
    (h : Filled p w v 32) : False :=
  p.denied ⟨v,chart p w,good,numbering p w ok,h⟩
end Shape107
