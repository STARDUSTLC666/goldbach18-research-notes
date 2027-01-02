import MapGauge
/-! A spanning forest of 45 links determines all the polarities up to
three bits, one of which is fixed by the blank start. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace QuickMap
open QuickStream ZeroStart
variable (c : Case)
def stack (k : ℕ) := ∀ i, i<k → pAt c i=pAt c (which i)
theorem init : stack c 0 := by intro i h;omega
theorem add (k : ℕ) (p : stack c k) (e : pAt c k=pAt c (which k)) : stack c (k+1) := by
  intro i l
  rcases Nat.lt_or_eq_of_le (show i≤k by omega) with h|rfl
  · exact p i h
  exact e

theorem forest : stack c 48 := by
  have h0 : pAt c 0=pAt c 0 := rfl
  have h21 : pAt c 21=pAt c 0 := (forward c 35 33 0 21 rfl rfl rfl).symm.trans h0
  have h22 : pAt c 22=pAt c 0 := (forward c 44 42 0 22 rfl rfl rfl).symm.trans h0
  have h43 : pAt c 43=pAt c 0 := (forward c 74 72 0 43 rfl rfl rfl).symm.trans h0
  have h6 : pAt c 6=pAt c 0 := (forward c 61 57 6 21 rfl rfl rfl).symm.symm.trans h21
  have h35 : pAt c 35=pAt c 0 := (forward c 26 20 6 35 rfl rfl rfl).symm.trans h6
  have h18 : pAt c 18=pAt c 0 := (forward c 48 40 6 18 rfl rfl rfl).symm.trans h6
  have h40 : pAt c 40=pAt c 0 := (forward c 62 56 6 40 rfl rfl rfl).symm.trans h6
  have h36 : pAt c 36=pAt c 0 := (forward c 75 71 6 36 rfl rfl rfl).symm.trans h6
  have h45 : pAt c 45=pAt c 0 := (forward c 175 169 6 45 rfl rfl rfl).symm.trans h6
  have h15 : pAt c 15=pAt c 0 := (forward c 12 8 15 18 rfl rfl rfl).symm.symm.trans h18
  have h8 : pAt c 8=pAt c 0 := (forward c 38 30 8 18 rfl rfl rfl).symm.symm.trans h18
  have h7 : pAt c 7=pAt c 0 := (forward c 76 70 7 18 rfl rfl rfl).symm.symm.trans h18
  have h12 : pAt c 12=pAt c 0 := (forward c 25 21 12 45 rfl rfl rfl).symm.symm.trans h45
  have h25 : pAt c 25=pAt c 0 := (forward c 15 13 15 25 rfl rfl rfl).symm.trans h15
  have h34 : pAt c 34=pAt c 0 := (forward c 28 18 8 34 rfl rfl rfl).symm.trans h8
  have h19 : pAt c 19=pAt c 0 := (forward c 51 29 8 19 rfl rfl rfl).symm.trans h8
  have h32 : pAt c 32=pAt c 0 := (forward c 66 28 8 32 rfl rfl rfl).symm.trans h8
  have h37 : pAt c 37=pAt c 0 := (forward c 37 31 7 37 rfl rfl rfl).symm.trans h7
  have h39 : pAt c 39=pAt c 0 := (forward c 63 53 7 39 rfl rfl rfl).symm.trans h7
  have h33 : pAt c 33=pAt c 0 := (forward c 65 51 7 33 rfl rfl rfl).symm.trans h7
  have h26 : pAt c 26=pAt c 0 := (forward c 3 1 12 26 rfl rfl rfl).symm.trans h12
  have h38 : pAt c 38=pAt c 0 := (forward c 56 54 12 38 rfl rfl rfl).symm.trans h12
  have h4 : pAt c 4=pAt c 0 := (forward c 13 7 4 19 rfl rfl rfl).symm.symm.trans h19
  have h14 : pAt c 14=pAt c 0 := (forward c 11 9 14 37 rfl rfl rfl).symm.symm.trans h37
  have h5 : pAt c 5=pAt c 0 := (forward c 45 41 5 37 rfl rfl rfl).symm.symm.trans h37
  have h46 : pAt c 46=pAt c 0 := (forward c 14 12 14 46 rfl rfl rfl).symm.trans h14
  have h44 : pAt c 44=pAt c 0 := (forward c 21 11 14 44 rfl rfl rfl).symm.trans h14
  have h23 : pAt c 23=pAt c 0 := (forward c 22 10 14 23 rfl rfl rfl).symm.trans h14
  have h20 : pAt c 20=pAt c 0 := (forward c 172 124 14 20 rfl rfl rfl).symm.trans h14
  have h16 : pAt c 16=pAt c 0 := (forward c 2 0 5 16 rfl rfl rfl).symm.trans h5
  have h41 : pAt c 41=pAt c 0 := (forward c 55 47 5 41 rfl rfl rfl).symm.trans h5
  have h17 : pAt c 17=pAt c 0 := (forward c 80 74 5 17 rfl rfl rfl).symm.trans h5
  have h9 : pAt c 9=pAt c 0 := (forward c 19 15 9 46 rfl rfl rfl).symm.symm.trans h46
  have h2 : pAt c 2=pAt c 0 := (forward c 33 23 2 44 rfl rfl rfl).symm.symm.trans h44
  have h3 : pAt c 3=pAt c 0 := (forward c 42 34 3 20 rfl rfl rfl).symm.symm.trans h20
  have h10 : pAt c 10=pAt c 0 := (forward c 9 3 10 41 rfl rfl rfl).symm.symm.trans h41
  have h13 : pAt c 13=pAt c 0 := (forward c 72 60 13 17 rfl rfl rfl).symm.symm.trans h17
  have h24 : pAt c 24=pAt c 0 := (forward c 18 16 9 24 rfl rfl rfl).symm.trans h9
  have h27 : pAt c 27=pAt c 0 := (forward c 57 55 2 27 rfl rfl rfl).symm.trans h2
  have h47 : pAt c 47=pAt c 0 := (forward c 32 24 3 47 rfl rfl rfl).symm.trans h3
  have h29 : pAt c 29=pAt c 0 := (forward c 71 61 10 29 rfl rfl rfl).symm.trans h10
  have h1 : pAt c 1=pAt c 1 := rfl
  have h30 : pAt c 30=pAt c 1 := (forward c 7 5 1 30 rfl rfl rfl).symm.trans h1
  have h28 : pAt c 28=pAt c 1 := (forward c 8 4 1 28 rfl rfl rfl).symm.trans h1
  have h31 : pAt c 31=pAt c 1 := (forward c 68 64 1 31 rfl rfl rfl).symm.trans h1
  have h11 : pAt c 11=pAt c 1 := (forward c 52 50 11 30 rfl rfl rfl).symm.symm.trans h30
  have h42 : pAt c 42=pAt c 42 := rfl
  have l0 := init c
  have l1 := add c 0 l0 h0
  have l2 := add c 1 l1 h1
  have l3 := add c 2 l2 h2
  have l4 := add c 3 l3 h3
  have l5 := add c 4 l4 h4
  have l6 := add c 5 l5 h5
  have l7 := add c 6 l6 h6
  have l8 := add c 7 l7 h7
  have l9 := add c 8 l8 h8
  have l10 := add c 9 l9 h9
  have l11 := add c 10 l10 h10
  have l12 := add c 11 l11 h11
  have l13 := add c 12 l12 h12
  have l14 := add c 13 l13 h13
  have l15 := add c 14 l14 h14
  have l16 := add c 15 l15 h15
  have l17 := add c 16 l16 h16
  have l18 := add c 17 l17 h17
  have l19 := add c 18 l18 h18
  have l20 := add c 19 l19 h19
  have l21 := add c 20 l20 h20
  have l22 := add c 21 l21 h21
  have l23 := add c 22 l22 h22
  have l24 := add c 23 l23 h23
  have l25 := add c 24 l24 h24
  have l26 := add c 25 l25 h25
  have l27 := add c 26 l26 h26
  have l28 := add c 27 l27 h27
  have l29 := add c 28 l28 h28
  have l30 := add c 29 l29 h29
  have l31 := add c 30 l30 h30
  have l32 := add c 31 l31 h31
  have l33 := add c 32 l32 h32
  have l34 := add c 33 l33 h33
  have l35 := add c 34 l34 h34
  have l36 := add c 35 l35 h35
  have l37 := add c 36 l36 h36
  have l38 := add c 37 l37 h37
  have l39 := add c 38 l38 h38
  have l40 := add c 39 l39 h39
  have l41 := add c 40 l40 h40
  have l42 := add c 41 l41 h41
  have l43 := add c 42 l42 h42
  have l44 := add c 43 l43 h43
  have l45 := add c 44 l44 h44
  have l46 := add c 45 l45 h45
  have l47 := add c 46 l46 h46
  have l48 := add c 47 l47 h47
  exact l48

def pick (a b d : Bool) (n : ℕ) := if which n=0 then a else if which n=1 then b else d
theorem picked (n : ℕ) (h : n<48) :
    pAt c n=pick (pAt c 0) (pAt c 1) (pAt c 42) n := by
  rw [forest c n h]
  have h : which n=0 ∨ which n=1 ∨ which n=42 := by unfold which;split_ifs <;> simp
  unfold pick
  rcases h with e|e|e <;> rw [e] <;> rfl

def recolor (a b d : Bool) (q : Fin 16) (z : Bool) : Act :=
  let x := z ^^ pick a b d q.val
  let y := table q x
  (y.1 ^^ pick a b d (16+2*q.val+x.toNat),y.2)

def lift {σ : Type} (f : Fin 16 → σ) (r : Act) : Instr σ := (r.1,r.2.1,f r.2.2)

theorem paintAt (q : Fin 16) : pAt c q.val=paint c q := by
  have e : label q.val=q := Fin.ext (Nat.mod_eq_of_lt q.isLt)
  rw [pAt,ite_eq_left q.isLt,e]

theorem colorAt (q : Fin 16) (x : Bool) : pAt c (16+2*q.val+x.toNat)=color c q x := by
  rw [pAt,ite_eq_right (by omega : ¬16+2*q.val+x.toNat<16)]
  have t : x.toNat ≤ 1 := by cases x <;> decide
  rw [show (16+2*q.val+x.toNat-16)/2=q.val by omega,
      show (16+2*q.val+x.toNat-16)%2=x.toNat by omega,
      show label q.val=q from Fin.ext (Nat.mod_eq_of_lt q.isLt)]
  cases x <;> rfl

theorem classify (q : Fin 16) (z : Bool) : c.machine (c.f q) z =
    some (lift c.f (recolor (pAt c 0) (pAt c 1) (pAt c 42) q z)) := by
  obtain ⟨x,rfl⟩ := onto c q z
  unfold recolor
  rw [←picked c q.val (by omega),paintAt]
  have e : (input c q x ^^ paint c q)=x := by
    rw [recode];unfold paint
    cases x <;> cases input c q false <;> rfl
  simp only [e]
  have t : x.toNat ≤ 1 := by cases x <;> decide
  rw [←picked c (16+2*q.val+x.toNat) (by omega),colorAt,used]
  unfold color lift
  simp only
  cases (table q x).1 <;> cases written c q x <;> rfl

end QuickMap
#print axioms QuickMap.forest
#print axioms QuickMap.classify
