import MapProof
/-! Deduce injectivity by combining the 120 separation proofs. -/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 4600000

namespace QuickMap
open ZeroStart QuickStream
variable (c : Case)

def row (i n : ℕ) := ∀ j, i < j → j < n → ¬eq c i j
def rows (n : ℕ) := ∀ i, i < n → row c i 16
theorem startR (i : ℕ) : row c i (i+1) := by intro j l h;omega
theorem moreR (i n : ℕ) (a : row c i n) (b : ¬eq c i n) : row c i (n+1) := by
  intro j l h
  rcases Nat.lt_or_eq_of_le (show j≤n by omega) with e|rfl
  · exact a j l e
  exact b

theorem startAll : rows c 0 := by intro i h;omega
theorem moreAll (n : ℕ) (a : rows c n) (b : row c n 16) : rows c (n+1) := by
  intro i h
  rcases Nat.lt_or_eq_of_le (show i≤n by omega) with e|rfl
  · exact a i e
  exact b

theorem distinct : rows c 16 := by
  have r0 := startAll c
  have r1 := moreAll c 0 r0 (moreR c 0 15 (moreR c 0 14 (moreR c 0 13 (moreR c 0 12 (moreR c 0 11 (moreR c 0 10 (moreR c 0 9 (moreR c 0 8 (moreR c 0 7 (moreR c 0 6 (moreR c 0 5 (moreR c 0 4 (moreR c 0 3 (moreR c 0 2 (moreR c 0 1 (startR c 0) (d0_1 c)) (d0_2 c)) (d0_3 c)) (d0_4 c)) (d0_5 c)) (d0_6 c)) (d0_7 c)) (d0_8 c)) (d0_9 c)) (d0_10 c)) (d0_11 c)) (d0_12 c)) (d0_13 c)) (d0_14 c)) (d0_15 c))
  have r2 := moreAll c 1 r1 (moreR c 1 15 (moreR c 1 14 (moreR c 1 13 (moreR c 1 12 (moreR c 1 11 (moreR c 1 10 (moreR c 1 9 (moreR c 1 8 (moreR c 1 7 (moreR c 1 6 (moreR c 1 5 (moreR c 1 4 (moreR c 1 3 (moreR c 1 2 (startR c 1) (d1_2 c)) (d1_3 c)) (d1_4 c)) (d1_5 c)) (d1_6 c)) (d1_7 c)) (d1_8 c)) (d1_9 c)) (d1_10 c)) (d1_11 c)) (d1_12 c)) (d1_13 c)) (d1_14 c)) (d1_15 c))
  have r3 := moreAll c 2 r2 (moreR c 2 15 (moreR c 2 14 (moreR c 2 13 (moreR c 2 12 (moreR c 2 11 (moreR c 2 10 (moreR c 2 9 (moreR c 2 8 (moreR c 2 7 (moreR c 2 6 (moreR c 2 5 (moreR c 2 4 (moreR c 2 3 (startR c 2) (d2_3 c)) (d2_4 c)) (d2_5 c)) (d2_6 c)) (d2_7 c)) (d2_8 c)) (d2_9 c)) (d2_10 c)) (d2_11 c)) (d2_12 c)) (d2_13 c)) (d2_14 c)) (d2_15 c))
  have r4 := moreAll c 3 r3 (moreR c 3 15 (moreR c 3 14 (moreR c 3 13 (moreR c 3 12 (moreR c 3 11 (moreR c 3 10 (moreR c 3 9 (moreR c 3 8 (moreR c 3 7 (moreR c 3 6 (moreR c 3 5 (moreR c 3 4 (startR c 3) (d3_4 c)) (d3_5 c)) (d3_6 c)) (d3_7 c)) (d3_8 c)) (d3_9 c)) (d3_10 c)) (d3_11 c)) (d3_12 c)) (d3_13 c)) (d3_14 c)) (d3_15 c))
  have r5 := moreAll c 4 r4 (moreR c 4 15 (moreR c 4 14 (moreR c 4 13 (moreR c 4 12 (moreR c 4 11 (moreR c 4 10 (moreR c 4 9 (moreR c 4 8 (moreR c 4 7 (moreR c 4 6 (moreR c 4 5 (startR c 4) (d4_5 c)) (d4_6 c)) (d4_7 c)) (d4_8 c)) (d4_9 c)) (d4_10 c)) (d4_11 c)) (d4_12 c)) (d4_13 c)) (d4_14 c)) (d4_15 c))
  have r6 := moreAll c 5 r5 (moreR c 5 15 (moreR c 5 14 (moreR c 5 13 (moreR c 5 12 (moreR c 5 11 (moreR c 5 10 (moreR c 5 9 (moreR c 5 8 (moreR c 5 7 (moreR c 5 6 (startR c 5) (d5_6 c)) (d5_7 c)) (d5_8 c)) (d5_9 c)) (d5_10 c)) (d5_11 c)) (d5_12 c)) (d5_13 c)) (d5_14 c)) (d5_15 c))
  have r7 := moreAll c 6 r6 (moreR c 6 15 (moreR c 6 14 (moreR c 6 13 (moreR c 6 12 (moreR c 6 11 (moreR c 6 10 (moreR c 6 9 (moreR c 6 8 (moreR c 6 7 (startR c 6) (d6_7 c)) (d6_8 c)) (d6_9 c)) (d6_10 c)) (d6_11 c)) (d6_12 c)) (d6_13 c)) (d6_14 c)) (d6_15 c))
  have r8 := moreAll c 7 r7 (moreR c 7 15 (moreR c 7 14 (moreR c 7 13 (moreR c 7 12 (moreR c 7 11 (moreR c 7 10 (moreR c 7 9 (moreR c 7 8 (startR c 7) (d7_8 c)) (d7_9 c)) (d7_10 c)) (d7_11 c)) (d7_12 c)) (d7_13 c)) (d7_14 c)) (d7_15 c))
  have r9 := moreAll c 8 r8 (moreR c 8 15 (moreR c 8 14 (moreR c 8 13 (moreR c 8 12 (moreR c 8 11 (moreR c 8 10 (moreR c 8 9 (startR c 8) (d8_9 c)) (d8_10 c)) (d8_11 c)) (d8_12 c)) (d8_13 c)) (d8_14 c)) (d8_15 c))
  have r10 := moreAll c 9 r9 (moreR c 9 15 (moreR c 9 14 (moreR c 9 13 (moreR c 9 12 (moreR c 9 11 (moreR c 9 10 (startR c 9) (d9_10 c)) (d9_11 c)) (d9_12 c)) (d9_13 c)) (d9_14 c)) (d9_15 c))
  have r11 := moreAll c 10 r10 (moreR c 10 15 (moreR c 10 14 (moreR c 10 13 (moreR c 10 12 (moreR c 10 11 (startR c 10) (d10_11 c)) (d10_12 c)) (d10_13 c)) (d10_14 c)) (d10_15 c))
  have r12 := moreAll c 11 r11 (moreR c 11 15 (moreR c 11 14 (moreR c 11 13 (moreR c 11 12 (startR c 11) (d11_12 c)) (d11_13 c)) (d11_14 c)) (d11_15 c))
  have r13 := moreAll c 12 r12 (moreR c 12 15 (moreR c 12 14 (moreR c 12 13 (startR c 12) (d12_13 c)) (d12_14 c)) (d12_15 c))
  have r14 := moreAll c 13 r13 (moreR c 13 15 (moreR c 13 14 (startR c 13) (d13_14 c)) (d13_15 c))
  have r15 := moreAll c 14 r14 (moreR c 14 15 (startR c 14) (d14_15 c))
  have r16 := moreAll c 15 r15 (startR c 15)
  exact r16
def repN (i : ℕ) := (10876855771667024632935618399740188815656285848152058047381418097919914418944 >>> (8*i))%256


theorem injective : Function.Injective c.f := by
  have e (i : Fin 16) : label i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  intro i j a
  rcases lt_trichotomy i.val j.val with l|l|l
  · exact False.elim (distinct c i.val i.isLt j.val l j.isLt (by unfold eq; rwa [e,e]))
  · exact Fin.ext l
  · exact False.elim (distinct c j.val j.isLt i.val l i.isLt (by unfold eq; rw [e,e];exact a.symm))

def rep (q : Fin 16) (b : Bool) := repN (2*q.val+b.toNat)
theorem cover : ∀ (q : Fin 16) (b : Bool),
    let i := rep q b
    i<186 ∧ label (role i)=q ∧ QuickStream.table q b =
      (ink0 i == 1,direction i,label (role (i+1))) := by decide +kernel

def input (q : Fin 16) (b : Bool) := c.bit (prev (rep q b))
def written (q : Fin 16) (b : Bool) := c.bit (rep q b)

theorem used (q : Fin 16) (b : Bool) :
    c.machine (c.f q) (input c q b) =
      some (written c q b,(table q b).2.1,c.f (table q b).2.2) := by
  obtain ⟨l,r,a⟩ := cover q b
  have v := c.steps _ l
  rw [r] at v
  rw [a]
  exact v

theorem different : ∀ q : Fin 16,
    (table q false).2.2 ≠ (table q true).2.2 := by decide +kernel

theorem opposite (q : Fin 16) : input c q false ≠ input c q true := by
  intro e
  have h := used c q false
  rw [e, used c q true] at h
  exact different q (injective c (congrArg (fun z : Instr c.S => z.2.2) (Option.some.inj h.symm)))

theorem recode (q : Fin 16) (b : Bool) : input c q b=(b ^^ input c q false) := by
  have h := opposite c q
  cases b <;> cases f : input c q false <;> cases g : input c q true <;> simp_all

theorem onto (q : Fin 16) (b : Bool) : ∃ a, b=input c q a := by
  refine ⟨b ^^ input c q false,?_⟩
  rw [recode]
  cases b <;> cases input c q false <;> rfl

theorem trapped (q : Fin 16) (b : Bool) :
    ∃ w d q', c.machine (c.f q) b = some (w,d,c.f q') := by
  obtain ⟨a,rfl⟩ := onto c q b
  exact ⟨_,_,_,used c q a⟩

end QuickMap
#print axioms QuickMap.injective
#print axioms QuickMap.trapped
