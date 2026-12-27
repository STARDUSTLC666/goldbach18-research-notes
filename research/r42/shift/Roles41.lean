import Shift41
/-! Equality of two state labels forces equality of the moves on each symbol.
The open entries C0, u0 and w0 are never inspected here. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Goldbach18.Mirror41

structure Names (k : ℕ) where
  qA : Fin k
  qM : Fin k
  qG : Fin k
  qH : Fin k
  qI : Fin k
  qL : Fin k
  qF : Fin k
  qB : Fin k
  qK : Fin k
  qN : Fin k
  qX : Fin k
  z : Fin k
  qO : Fin k
  qY : Fin k
  qC : Fin k
  u : Fin k
  v : Fin k
  w : Fin k
  y : Fin k

variable {k : ℕ} {M : Machine k}
def Shift.names (s : Shift M) : Names k :=
  ⟨s.qA, s.qM, s.qG, s.qH, s.qI, s.qL, s.qF, s.qB, s.qK, s.qN, s.qX, s.z, s.qO, s.qY, s.qC, s.u, s.v, s.w, s.y⟩

def Names.active (l : Names k) : List (Fin k) :=
  [l.qA, l.qM, l.qG, l.qH, l.qI, l.qL, l.qF, l.qB, l.qK, l.qN, l.qX, l.z, l.qO, l.qY, l.u, l.v, l.w, l.y]

structure Known (M : Machine k) (l : Names k) (bi bj : Bool) : Prop where
  cO1 : act M l.qO true  = some (false, true,  l.qM)
  cM1 : act M l.qM true  = some (true,  true,  l.qC)
  cM0 : act M l.qM false = some (bj,    false, l.qG)
  cC1 : act M l.qC true  = some (false, true,  l.qB)
  cB1 : act M l.qB true  = some (false, true,  l.qB)
  cB0 : act M l.qB false = some (false, false, l.qM)
  cG0 : act M l.qG false = some (!bj,   false, l.qG)
  cG1 : act M l.qG true  = some (bi,    false, l.qH)
  cH1 : act M l.qH true  = some (!bi,   false, l.qH)
  cH0 : act M l.qH false = some (!bi,   false, l.qI)
  cI1 : act M l.qI true  = some (false, true,  l.qL)
  cI0 : act M l.qI false = some (false, true,  l.qA)
  cL1 : act M l.qL (!bi) = some (true,  true,  l.qL)
  cL0 : act M l.qL bi    = some (true,  true,  l.qF)
  cF1 : act M l.qF (!bj) = some (false, true,  l.qF)
  cF0 : act M l.qF bj    = some (true,  false, l.qM)
  cA1 : act M l.qA (!bi) = some (true,  true,  l.qA)
  cA0 : act M l.qA bi    = some (true, true,  l.qK)
  cK1 : act M l.qK (!bj) = some (false, false, l.qY)
  cY1 : act M l.qY true  = some (false, true, l.qY)
  cY0 : act M l.qY false = some (true, true, l.qN)
  cK0 : act M l.qK bj    = some (true,  true,  l.qX)
  cN1 : act M l.qN (!bj) = some (false, true,  l.qN)
  cN0 : act M l.qN bj    = some (false, true,  l.qB)
  cX0 : act M l.qX false = some (false, true,  l.qO)
  xleft : act M l.qX true = some (true,false,l.z)
  zleft : act M l.z true = some (true,false,l.z)
  zback : act M l.z false = some (false,false,l.qX)
  o0 : act M l.qO false = some (false,true,l.u)
  u1 : act M l.u true = some (false,true,l.v)
  v0 : act M l.v false = some (true,false,l.w)
  v1 : act M l.v true = some (true,true,l.v)
  w1 : act M l.w true = some (false,false,l.y)
  y0 : act M l.y false = some (true,false,l.qX)
  y1 : act M l.y true = some (true,false,l.y)

theorem Shift.known (s : Shift M) : Known M s.names s.bi s.bj :=
  ⟨s.cO1, s.cM1, s.cM0, s.cC1, s.cB1, s.cB0, s.cG0, s.cG1, s.cH1, s.cH0, s.cI1, s.cI0, s.cL1, s.cL0, s.cF1, s.cF0, s.cA1, s.cA0, s.cK1, s.cY1, s.cY0, s.cK0, s.cN1, s.cN0, s.cX0, s.xleft, s.zleft, s.zback, s.o0, s.u1, s.v0, s.v1, s.w1, s.y0, s.y1⟩

namespace Known
variable {l : Names k} {i j : Bool}

private theorem sep {s t p q : Fin k} {b x y d e : Bool}
    (a : act M s b = some (x,d,p)) (c : act M t b = some (y,e,q))
    (r : (x,d,p) ≠ (y,e,q)) : s ≠ t := by
  rintro rfl
  exact r (Option.some.inj (a.symm.trans c))

private theorem bit {s t p q : Fin k} {b x y d e : Bool}
    (a : act M s b = some (x,d,p)) (c : act M t b = some (y,e,q))
    (r : x ≠ y) : s ≠ t :=
  sep a c (fun h => r (congrArg Prod.fst h))
private theorem way {s t p q : Fin k} {b x y d e : Bool}
    (a : act M s b = some (x,d,p)) (c : act M t b = some (y,e,q))
    (r : d ≠ e) : s ≠ t :=
  sep a c (fun h => r (congrArg (fun z => z.2.1) h))
private theorem dest {s t p q : Fin k} {b x y d e : Bool}
    (a : act M s b = some (x,d,p)) (c : act M t b = some (y,e,q))
    (r : p ≠ q) : s ≠ t :=
  sep a c (fun h => r (congrArg (fun z => z.2.2) h))
private theorem skipName {a b : Fin k} {t : List (Fin k)}
    (h : a ≠ b) (r : a ∉ t) : a ∉ b::t :=
  fun e => (List.mem_cons.mp e).elim h r

def Constraints (l : Names k) (j : Bool) : Prop :=
  l.active.Nodup ∧ (l.qC ∈ l.active →
    l.qC = l.qB ∨ (j = true ∧ l.qC = l.qN))

private theorem polar00 (e : Known M l false false) : Constraints l false := by
  have h00_01 := bit e.cA0 e.cM0 (by decide)
  have h00_02 := way e.cA0 e.cG0 (by decide)
  have h00_03 := way e.cA0 e.cH0 (by decide)
  have h00_04 := bit e.cA0 e.cI0 (by decide)
  have h00_06 := way e.cA0 e.cF0 (by decide)
  have h00_07 := bit e.cA0 e.cB0 (by decide)
  have h00_08 := bit e.cA1 e.cK1 (by decide)
  have h00_09 := bit e.cA0 e.cN0 (by decide)
  have h00_10 := bit e.cA0 e.cX0 (by decide)
  have h00_11 := bit e.cA0 e.zback (by decide)
  have h00_12 := bit e.cA0 e.o0 (by decide)
  have h00_13 := bit e.cA1 e.cY1 (by decide)
  have h00_14 := bit e.cA1 e.cC1 (by decide)
  have h00_15 := bit e.cA1 e.u1 (by decide)
  have h00_16 := way e.cA0 e.v0 (by decide)
  have h00_17 := bit e.cA1 e.w1 (by decide)
  have h00_18 := way e.cA0 e.y0 (by decide)
  have h01_02 := bit e.cM0 e.cG0 (by decide)
  have h01_03 := bit e.cM0 e.cH0 (by decide)
  have h01_04 := way e.cM0 e.cI0 (by decide)
  have h01_05 := bit e.cM0 e.cL0 (by decide)
  have h01_06 := bit e.cM0 e.cF0 (by decide)
  have h01_07 := bit e.cM1 e.cB1 (by decide)
  have h01_08 := bit e.cM0 e.cK0 (by decide)
  have h01_09 := way e.cM0 e.cN0 (by decide)
  have h01_10 := way e.cM0 e.cX0 (by decide)
  have h01_11 := way e.cM1 e.zleft (by decide)
  have h01_12 := way e.cM0 e.o0 (by decide)
  have h01_13 := bit e.cM0 e.cY0 (by decide)
  have h01_14 := bit e.cM1 e.cC1 (by decide)
  have h01_15 := bit e.cM1 e.u1 (by decide)
  have h01_16 := bit e.cM0 e.v0 (by decide)
  have h01_17 := bit e.cM1 e.w1 (by decide)
  have h01_18 := bit e.cM0 e.y0 (by decide)
  have h02_03 := bit e.cG1 e.cH1 (by decide)
  have h02_04 := bit e.cG0 e.cI0 (by decide)
  have h02_05 := way e.cG0 e.cL0 (by decide)
  have h02_06 := way e.cG1 e.cF1 (by decide)
  have h02_07 := bit e.cG0 e.cB0 (by decide)
  have h02_08 := way e.cG0 e.cK0 (by decide)
  have h02_09 := bit e.cG0 e.cN0 (by decide)
  have h02_10 := bit e.cG0 e.cX0 (by decide)
  have h02_11 := bit e.cG0 e.zback (by decide)
  have h02_12 := bit e.cG0 e.o0 (by decide)
  have h02_13 := way e.cG0 e.cY0 (by decide)
  have h02_14 := way e.cG1 e.cC1 (by decide)
  have h02_15 := way e.cG1 e.u1 (by decide)
  have h02_16 := bit e.cG1 e.v1 (by decide)
  have h02_18 := bit e.cG1 e.y1 (by decide)
  have h03_04 := bit e.cH0 e.cI0 (by decide)
  have h03_05 := way e.cH0 e.cL0 (by decide)
  have h03_06 := bit e.cH1 e.cF1 (by decide)
  have h03_07 := bit e.cH0 e.cB0 (by decide)
  have h03_08 := way e.cH0 e.cK0 (by decide)
  have h03_09 := bit e.cH0 e.cN0 (by decide)
  have h03_10 := bit e.cH0 e.cX0 (by decide)
  have h03_11 := bit e.cH0 e.zback (by decide)
  have h03_12 := bit e.cH0 e.o0 (by decide)
  have h03_13 := way e.cH0 e.cY0 (by decide)
  have h03_14 := bit e.cH1 e.cC1 (by decide)
  have h03_15 := bit e.cH1 e.u1 (by decide)
  have h03_16 := way e.cH1 e.v1 (by decide)
  have h03_17 := bit e.cH1 e.w1 (by decide)
  have h04_05 := bit e.cI0 e.cL0 (by decide)
  have h04_06 := bit e.cI0 e.cF0 (by decide)
  have h04_07 := way e.cI0 e.cB0 (by decide)
  have h04_08 := bit e.cI0 e.cK0 (by decide)
  have h04_10 := bit e.cI1 e.xleft (by decide)
  have h04_11 := way e.cI0 e.zback (by decide)
  have h04_13 := bit e.cI0 e.cY0 (by decide)
  have h04_16 := bit e.cI0 e.v0 (by decide)
  have h04_17 := way e.cI1 e.w1 (by decide)
  have h04_18 := bit e.cI0 e.y0 (by decide)
  have h05_06 := way e.cL0 e.cF0 (by decide)
  have h05_07 := bit e.cL0 e.cB0 (by decide)
  have h05_08 := bit e.cL1 e.cK1 (by decide)
  have h05_09 := bit e.cL0 e.cN0 (by decide)
  have h05_10 := bit e.cL0 e.cX0 (by decide)
  have h05_11 := bit e.cL0 e.zback (by decide)
  have h05_12 := bit e.cL0 e.o0 (by decide)
  have h05_13 := bit e.cL1 e.cY1 (by decide)
  have h05_14 := bit e.cL1 e.cC1 (by decide)
  have h05_15 := bit e.cL1 e.u1 (by decide)
  have h05_16 := way e.cL0 e.v0 (by decide)
  have h05_17 := bit e.cL1 e.w1 (by decide)
  have h05_18 := way e.cL0 e.y0 (by decide)
  have h06_07 := bit e.cF0 e.cB0 (by decide)
  have h06_08 := way e.cF0 e.cK0 (by decide)
  have h06_09 := bit e.cF0 e.cN0 (by decide)
  have h06_10 := bit e.cF0 e.cX0 (by decide)
  have h06_11 := bit e.cF0 e.zback (by decide)
  have h06_12 := bit e.cF0 e.o0 (by decide)
  have h06_13 := way e.cF0 e.cY0 (by decide)
  have h06_16 := bit e.cF1 e.v1 (by decide)
  have h06_17 := way e.cF1 e.w1 (by decide)
  have h06_18 := bit e.cF1 e.y1 (by decide)
  have h07_08 := bit e.cB0 e.cK0 (by decide)
  have h07_09 := way e.cB0 e.cN0 (by decide)
  have h07_10 := way e.cB0 e.cX0 (by decide)
  have h07_11 := bit e.cB1 e.zleft (by decide)
  have h07_12 := way e.cB0 e.o0 (by decide)
  have h07_13 := bit e.cB0 e.cY0 (by decide)
  have h07_16 := bit e.cB0 e.v0 (by decide)
  have h07_17 := way e.cB1 e.w1 (by decide)
  have h07_18 := bit e.cB0 e.y0 (by decide)
  have h08_09 := bit e.cK0 e.cN0 (by decide)
  have h08_10 := bit e.cK0 e.cX0 (by decide)
  have h08_11 := bit e.cK0 e.zback (by decide)
  have h08_12 := bit e.cK0 e.o0 (by decide)
  have h08_13 := way e.cK1 e.cY1 (by decide)
  have h08_14 := way e.cK1 e.cC1 (by decide)
  have h08_15 := way e.cK1 e.u1 (by decide)
  have h08_16 := way e.cK0 e.v0 (by decide)
  have h08_18 := way e.cK0 e.y0 (by decide)
  have h09_10 := bit e.cN1 e.xleft (by decide)
  have h09_11 := way e.cN0 e.zback (by decide)
  have h09_13 := bit e.cN0 e.cY0 (by decide)
  have h09_16 := bit e.cN0 e.v0 (by decide)
  have h09_17 := way e.cN1 e.w1 (by decide)
  have h09_18 := bit e.cN0 e.y0 (by decide)
  have h10_11 := way e.cX0 e.zback (by decide)
  have h10_12 := bit e.xleft e.cO1 (by decide)
  have h10_13 := bit e.cX0 e.cY0 (by decide)
  have h10_14 := bit e.xleft e.cC1 (by decide)
  have h10_15 := bit e.xleft e.u1 (by decide)
  have h10_16 := bit e.cX0 e.v0 (by decide)
  have h10_17 := bit e.xleft e.w1 (by decide)
  have h10_18 := bit e.cX0 e.y0 (by decide)
  have h11_12 := way e.zback e.o0 (by decide)
  have h11_13 := bit e.zback e.cY0 (by decide)
  have h11_14 := bit e.zleft e.cC1 (by decide)
  have h11_15 := bit e.zleft e.u1 (by decide)
  have h11_16 := bit e.zback e.v0 (by decide)
  have h11_17 := bit e.zleft e.w1 (by decide)
  have h11_18 := bit e.zback e.y0 (by decide)
  have h12_13 := bit e.o0 e.cY0 (by decide)
  have h12_16 := bit e.o0 e.v0 (by decide)
  have h12_17 := way e.cO1 e.w1 (by decide)
  have h12_18 := bit e.o0 e.y0 (by decide)
  have h13_16 := way e.cY0 e.v0 (by decide)
  have h13_17 := way e.cY1 e.w1 (by decide)
  have h13_18 := way e.cY0 e.y0 (by decide)
  have h14_16 := bit e.cC1 e.v1 (by decide)
  have h14_17 := way e.cC1 e.w1 (by decide)
  have h14_18 := bit e.cC1 e.y1 (by decide)
  have h15_16 := bit e.u1 e.v1 (by decide)
  have h15_17 := way e.u1 e.w1 (by decide)
  have h15_18 := bit e.u1 e.y1 (by decide)
  have h16_17 := bit e.v1 e.w1 (by decide)
  have h16_18 := way e.v1 e.y1 (by decide)
  have h17_18 := bit e.w1 e.y1 (by decide)
  have h00_05 := dest e.cA0 e.cL0 h06_08.symm
  have h03_18 := dest e.cH0 e.y0 h04_10
  have h04_09 := dest e.cI0 e.cN0 h00_07
  have h04_12 := dest e.cI0 e.o0 h00_15
  have h04_14 := dest e.cI1 e.cC1 h05_07
  have h04_15 := dest e.cI1 e.u1 h05_16
  have h06_14 := dest e.cF1 e.cC1 h06_07
  have h06_15 := dest e.cF1 e.u1 h06_16
  have h07_15 := dest e.cB1 e.u1 h07_16
  have h08_17 := dest e.cK1 e.w1 h13_18
  have h09_12 := dest e.cN1 e.cO1 h01_09.symm
  have h09_14 := dest e.cN1 e.cC1 h07_09.symm
  have h09_15 := dest e.cN1 e.u1 h09_16
  have h12_14 := dest e.cO1 e.cC1 h01_07
  have h12_15 := dest e.cO1 e.u1 h01_16
  have h13_14 := dest e.cY1 e.cC1 h07_13.symm
  have h13_15 := dest e.cY1 e.u1 h13_16
  have h14_15 := dest e.cC1 e.u1 h07_16
  have h02_17 := dest e.cG1 e.w1 h03_18
  constructor
  · unfold Names.active
    refine List.nodup_cons.mpr ⟨(skipName h00_01 (skipName h00_02 (skipName h00_03 (skipName h00_04 (skipName h00_05 (skipName h00_06 (skipName h00_07 (skipName h00_08 (skipName h00_09 (skipName h00_10 (skipName h00_11 (skipName h00_12 (skipName h00_13 (skipName h00_15 (skipName h00_16 (skipName h00_17 (skipName h00_18 (List.not_mem_nil)))))))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h01_02 (skipName h01_03 (skipName h01_04 (skipName h01_05 (skipName h01_06 (skipName h01_07 (skipName h01_08 (skipName h01_09 (skipName h01_10 (skipName h01_11 (skipName h01_12 (skipName h01_13 (skipName h01_15 (skipName h01_16 (skipName h01_17 (skipName h01_18 (List.not_mem_nil))))))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h02_03 (skipName h02_04 (skipName h02_05 (skipName h02_06 (skipName h02_07 (skipName h02_08 (skipName h02_09 (skipName h02_10 (skipName h02_11 (skipName h02_12 (skipName h02_13 (skipName h02_15 (skipName h02_16 (skipName h02_17 (skipName h02_18 (List.not_mem_nil)))))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h03_04 (skipName h03_05 (skipName h03_06 (skipName h03_07 (skipName h03_08 (skipName h03_09 (skipName h03_10 (skipName h03_11 (skipName h03_12 (skipName h03_13 (skipName h03_15 (skipName h03_16 (skipName h03_17 (skipName h03_18 (List.not_mem_nil))))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h04_05 (skipName h04_06 (skipName h04_07 (skipName h04_08 (skipName h04_09 (skipName h04_10 (skipName h04_11 (skipName h04_12 (skipName h04_13 (skipName h04_15 (skipName h04_16 (skipName h04_17 (skipName h04_18 (List.not_mem_nil)))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h05_06 (skipName h05_07 (skipName h05_08 (skipName h05_09 (skipName h05_10 (skipName h05_11 (skipName h05_12 (skipName h05_13 (skipName h05_15 (skipName h05_16 (skipName h05_17 (skipName h05_18 (List.not_mem_nil))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h06_07 (skipName h06_08 (skipName h06_09 (skipName h06_10 (skipName h06_11 (skipName h06_12 (skipName h06_13 (skipName h06_15 (skipName h06_16 (skipName h06_17 (skipName h06_18 (List.not_mem_nil)))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h07_08 (skipName h07_09 (skipName h07_10 (skipName h07_11 (skipName h07_12 (skipName h07_13 (skipName h07_15 (skipName h07_16 (skipName h07_17 (skipName h07_18 (List.not_mem_nil))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h08_09 (skipName h08_10 (skipName h08_11 (skipName h08_12 (skipName h08_13 (skipName h08_15 (skipName h08_16 (skipName h08_17 (skipName h08_18 (List.not_mem_nil)))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h09_10 (skipName h09_11 (skipName h09_12 (skipName h09_13 (skipName h09_15 (skipName h09_16 (skipName h09_17 (skipName h09_18 (List.not_mem_nil))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h10_11 (skipName h10_12 (skipName h10_13 (skipName h10_15 (skipName h10_16 (skipName h10_17 (skipName h10_18 (List.not_mem_nil)))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h11_12 (skipName h11_13 (skipName h11_15 (skipName h11_16 (skipName h11_17 (skipName h11_18 (List.not_mem_nil))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h12_13 (skipName h12_15 (skipName h12_16 (skipName h12_17 (skipName h12_18 (List.not_mem_nil)))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h13_15 (skipName h13_16 (skipName h13_17 (skipName h13_18 (List.not_mem_nil))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h15_16 (skipName h15_17 (skipName h15_18 (List.not_mem_nil)))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h16_17 (skipName h16_18 (List.not_mem_nil))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h17_18 (List.not_mem_nil)), ?_⟩
    refine List.nodup_cons.mpr ⟨(List.not_mem_nil), ?_⟩
    exact List.nodup_nil
  intro h
  simp only [Names.active, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with s | s | s | s | s | s | s | s | s | s | s | s | s | s | s | s | s | s
  · exact (h00_14.symm s).elim
  · exact (h01_14.symm s).elim
  · exact (h02_14.symm s).elim
  · exact (h03_14.symm s).elim
  · exact (h04_14.symm s).elim
  · exact (h05_14.symm s).elim
  · exact (h06_14.symm s).elim
  · exact Or.inl s
  · exact (h08_14.symm s).elim
  · exact (h09_14.symm s).elim
  · exact (h10_14.symm s).elim
  · exact (h11_14.symm s).elim
  · exact (h12_14.symm s).elim
  · exact (h13_14.symm s).elim
  · exact (h14_15 s).elim
  · exact (h14_16 s).elim
  · exact (h14_17 s).elim
  · exact (h14_18 s).elim
private theorem polar01 (e : Known M l false true) : Constraints l true := by
  have h00_01 := way e.cA0 e.cM0 (by decide)
  have h00_02 := bit e.cA0 e.cG0 (by decide)
  have h00_03 := way e.cA0 e.cH0 (by decide)
  have h00_04 := bit e.cA0 e.cI0 (by decide)
  have h00_06 := bit e.cA0 e.cF1 (by decide)
  have h00_07 := bit e.cA0 e.cB0 (by decide)
  have h00_08 := bit e.cA0 e.cK1 (by decide)
  have h00_09 := bit e.cA0 e.cN1 (by decide)
  have h00_10 := bit e.cA0 e.cX0 (by decide)
  have h00_11 := bit e.cA0 e.zback (by decide)
  have h00_12 := bit e.cA0 e.o0 (by decide)
  have h00_13 := bit e.cA1 e.cY1 (by decide)
  have h00_14 := bit e.cA1 e.cC1 (by decide)
  have h00_15 := bit e.cA1 e.u1 (by decide)
  have h00_16 := way e.cA0 e.v0 (by decide)
  have h00_17 := bit e.cA1 e.w1 (by decide)
  have h00_18 := way e.cA0 e.y0 (by decide)
  have h01_02 := bit e.cM0 e.cG0 (by decide)
  have h01_03 := way e.cM1 e.cH1 (by decide)
  have h01_04 := bit e.cM0 e.cI0 (by decide)
  have h01_05 := way e.cM0 e.cL0 (by decide)
  have h01_06 := bit e.cM0 e.cF1 (by decide)
  have h01_07 := bit e.cM0 e.cB0 (by decide)
  have h01_08 := bit e.cM0 e.cK1 (by decide)
  have h01_09 := bit e.cM0 e.cN1 (by decide)
  have h01_10 := bit e.cM0 e.cX0 (by decide)
  have h01_11 := bit e.cM0 e.zback (by decide)
  have h01_12 := bit e.cM0 e.o0 (by decide)
  have h01_13 := way e.cM0 e.cY0 (by decide)
  have h01_14 := bit e.cM1 e.cC1 (by decide)
  have h01_15 := bit e.cM1 e.u1 (by decide)
  have h01_17 := bit e.cM1 e.w1 (by decide)
  have h01_18 := way e.cM1 e.y1 (by decide)
  have h02_03 := bit e.cG0 e.cH0 (by decide)
  have h02_04 := way e.cG0 e.cI0 (by decide)
  have h02_05 := bit e.cG0 e.cL0 (by decide)
  have h02_06 := way e.cG0 e.cF1 (by decide)
  have h02_07 := way e.cG1 e.cB1 (by decide)
  have h02_08 := bit e.cG1 e.cK0 (by decide)
  have h02_09 := way e.cG0 e.cN1 (by decide)
  have h02_10 := way e.cG0 e.cX0 (by decide)
  have h02_11 := bit e.cG1 e.zleft (by decide)
  have h02_12 := way e.cG0 e.o0 (by decide)
  have h02_13 := bit e.cG0 e.cY0 (by decide)
  have h02_14 := way e.cG1 e.cC1 (by decide)
  have h02_15 := way e.cG1 e.u1 (by decide)
  have h02_16 := bit e.cG0 e.v0 (by decide)
  have h02_18 := bit e.cG0 e.y0 (by decide)
  have h03_04 := bit e.cH0 e.cI0 (by decide)
  have h03_05 := way e.cH0 e.cL0 (by decide)
  have h03_06 := bit e.cH0 e.cF1 (by decide)
  have h03_07 := bit e.cH0 e.cB0 (by decide)
  have h03_08 := bit e.cH0 e.cK1 (by decide)
  have h03_09 := bit e.cH0 e.cN1 (by decide)
  have h03_10 := bit e.cH0 e.cX0 (by decide)
  have h03_11 := bit e.cH0 e.zback (by decide)
  have h03_12 := bit e.cH0 e.o0 (by decide)
  have h03_13 := way e.cH0 e.cY0 (by decide)
  have h03_14 := bit e.cH1 e.cC1 (by decide)
  have h03_15 := bit e.cH1 e.u1 (by decide)
  have h03_16 := way e.cH1 e.v1 (by decide)
  have h03_17 := bit e.cH1 e.w1 (by decide)
  have h04_05 := bit e.cI0 e.cL0 (by decide)
  have h04_06 := bit e.cI1 e.cF0 (by decide)
  have h04_07 := way e.cI0 e.cB0 (by decide)
  have h04_08 := way e.cI0 e.cK1 (by decide)
  have h04_10 := bit e.cI1 e.xleft (by decide)
  have h04_11 := way e.cI0 e.zback (by decide)
  have h04_13 := bit e.cI0 e.cY0 (by decide)
  have h04_16 := bit e.cI0 e.v0 (by decide)
  have h04_17 := way e.cI1 e.w1 (by decide)
  have h04_18 := bit e.cI0 e.y0 (by decide)
  have h05_06 := bit e.cL0 e.cF1 (by decide)
  have h05_07 := bit e.cL0 e.cB0 (by decide)
  have h05_08 := bit e.cL0 e.cK1 (by decide)
  have h05_09 := bit e.cL0 e.cN1 (by decide)
  have h05_10 := bit e.cL0 e.cX0 (by decide)
  have h05_11 := bit e.cL0 e.zback (by decide)
  have h05_12 := bit e.cL0 e.o0 (by decide)
  have h05_13 := bit e.cL1 e.cY1 (by decide)
  have h05_14 := bit e.cL1 e.cC1 (by decide)
  have h05_15 := bit e.cL1 e.u1 (by decide)
  have h05_16 := way e.cL0 e.v0 (by decide)
  have h05_17 := bit e.cL1 e.w1 (by decide)
  have h05_18 := way e.cL0 e.y0 (by decide)
  have h06_07 := way e.cF1 e.cB0 (by decide)
  have h06_08 := way e.cF1 e.cK1 (by decide)
  have h06_09 := bit e.cF0 e.cN0 (by decide)
  have h06_11 := way e.cF1 e.zback (by decide)
  have h06_12 := bit e.cF0 e.cO1 (by decide)
  have h06_13 := bit e.cF1 e.cY0 (by decide)
  have h06_14 := bit e.cF0 e.cC1 (by decide)
  have h06_15 := bit e.cF0 e.u1 (by decide)
  have h06_16 := bit e.cF1 e.v0 (by decide)
  have h06_17 := bit e.cF0 e.w1 (by decide)
  have h06_18 := bit e.cF1 e.y0 (by decide)
  have h07_08 := bit e.cB1 e.cK0 (by decide)
  have h07_09 := way e.cB0 e.cN1 (by decide)
  have h07_10 := way e.cB0 e.cX0 (by decide)
  have h07_11 := bit e.cB1 e.zleft (by decide)
  have h07_12 := way e.cB0 e.o0 (by decide)
  have h07_13 := bit e.cB0 e.cY0 (by decide)
  have h07_16 := bit e.cB0 e.v0 (by decide)
  have h07_17 := way e.cB1 e.w1 (by decide)
  have h07_18 := bit e.cB0 e.y0 (by decide)
  have h08_09 := way e.cK1 e.cN1 (by decide)
  have h08_10 := way e.cK1 e.cX0 (by decide)
  have h08_11 := way e.cK0 e.zleft (by decide)
  have h08_12 := way e.cK1 e.o0 (by decide)
  have h08_13 := bit e.cK1 e.cY0 (by decide)
  have h08_14 := bit e.cK0 e.cC1 (by decide)
  have h08_15 := bit e.cK0 e.u1 (by decide)
  have h08_16 := bit e.cK1 e.v0 (by decide)
  have h08_17 := bit e.cK0 e.w1 (by decide)
  have h08_18 := bit e.cK1 e.y0 (by decide)
  have h09_10 := bit e.cN0 e.xleft (by decide)
  have h09_11 := way e.cN1 e.zback (by decide)
  have h09_13 := bit e.cN1 e.cY0 (by decide)
  have h09_16 := bit e.cN1 e.v0 (by decide)
  have h09_17 := way e.cN0 e.w1 (by decide)
  have h09_18 := bit e.cN1 e.y0 (by decide)
  have h10_11 := way e.cX0 e.zback (by decide)
  have h10_12 := bit e.xleft e.cO1 (by decide)
  have h10_13 := bit e.cX0 e.cY0 (by decide)
  have h10_14 := bit e.xleft e.cC1 (by decide)
  have h10_15 := bit e.xleft e.u1 (by decide)
  have h10_16 := bit e.cX0 e.v0 (by decide)
  have h10_17 := bit e.xleft e.w1 (by decide)
  have h10_18 := bit e.cX0 e.y0 (by decide)
  have h11_12 := way e.zback e.o0 (by decide)
  have h11_13 := bit e.zback e.cY0 (by decide)
  have h11_14 := bit e.zleft e.cC1 (by decide)
  have h11_15 := bit e.zleft e.u1 (by decide)
  have h11_16 := bit e.zback e.v0 (by decide)
  have h11_17 := bit e.zleft e.w1 (by decide)
  have h11_18 := bit e.zback e.y0 (by decide)
  have h12_13 := bit e.o0 e.cY0 (by decide)
  have h12_16 := bit e.o0 e.v0 (by decide)
  have h12_17 := way e.cO1 e.w1 (by decide)
  have h12_18 := bit e.o0 e.y0 (by decide)
  have h13_16 := way e.cY0 e.v0 (by decide)
  have h13_17 := way e.cY1 e.w1 (by decide)
  have h13_18 := way e.cY0 e.y0 (by decide)
  have h14_16 := bit e.cC1 e.v1 (by decide)
  have h14_17 := way e.cC1 e.w1 (by decide)
  have h14_18 := bit e.cC1 e.y1 (by decide)
  have h15_16 := bit e.u1 e.v1 (by decide)
  have h15_17 := way e.u1 e.w1 (by decide)
  have h15_18 := bit e.u1 e.y1 (by decide)
  have h16_17 := bit e.v1 e.w1 (by decide)
  have h16_18 := way e.v1 e.y1 (by decide)
  have h17_18 := bit e.w1 e.y1 (by decide)
  have h00_05 := dest e.cA0 e.cL0 h06_08.symm
  have h01_16 := dest e.cM1 e.v1 h14_16
  have h03_18 := dest e.cH0 e.y0 h04_10
  have h04_09 := dest e.cI0 e.cN1 h00_09
  have h04_12 := dest e.cI0 e.o0 h00_15
  have h04_14 := dest e.cI1 e.cC1 h05_07
  have h04_15 := dest e.cI1 e.u1 h05_16
  have h06_10 := dest e.cF1 e.cX0 h06_12
  have h07_15 := dest e.cB1 e.u1 h07_16
  have h09_12 := dest e.cN0 e.cO1 h01_07.symm
  have h09_15 := dest e.cN0 e.u1 h07_16
  have h12_14 := dest e.cO1 e.cC1 h01_07
  have h13_14 := dest e.cY1 e.cC1 h07_13.symm
  have h13_15 := dest e.cY1 e.u1 h13_16
  have h14_15 := dest e.cC1 e.u1 h07_16
  have h02_17 := dest e.cG1 e.w1 h03_18
  have h12_15 := dest e.cO1 e.u1 h01_16
  constructor
  · unfold Names.active
    refine List.nodup_cons.mpr ⟨(skipName h00_01 (skipName h00_02 (skipName h00_03 (skipName h00_04 (skipName h00_05 (skipName h00_06 (skipName h00_07 (skipName h00_08 (skipName h00_09 (skipName h00_10 (skipName h00_11 (skipName h00_12 (skipName h00_13 (skipName h00_15 (skipName h00_16 (skipName h00_17 (skipName h00_18 (List.not_mem_nil)))))))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h01_02 (skipName h01_03 (skipName h01_04 (skipName h01_05 (skipName h01_06 (skipName h01_07 (skipName h01_08 (skipName h01_09 (skipName h01_10 (skipName h01_11 (skipName h01_12 (skipName h01_13 (skipName h01_15 (skipName h01_16 (skipName h01_17 (skipName h01_18 (List.not_mem_nil))))))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h02_03 (skipName h02_04 (skipName h02_05 (skipName h02_06 (skipName h02_07 (skipName h02_08 (skipName h02_09 (skipName h02_10 (skipName h02_11 (skipName h02_12 (skipName h02_13 (skipName h02_15 (skipName h02_16 (skipName h02_17 (skipName h02_18 (List.not_mem_nil)))))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h03_04 (skipName h03_05 (skipName h03_06 (skipName h03_07 (skipName h03_08 (skipName h03_09 (skipName h03_10 (skipName h03_11 (skipName h03_12 (skipName h03_13 (skipName h03_15 (skipName h03_16 (skipName h03_17 (skipName h03_18 (List.not_mem_nil))))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h04_05 (skipName h04_06 (skipName h04_07 (skipName h04_08 (skipName h04_09 (skipName h04_10 (skipName h04_11 (skipName h04_12 (skipName h04_13 (skipName h04_15 (skipName h04_16 (skipName h04_17 (skipName h04_18 (List.not_mem_nil)))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h05_06 (skipName h05_07 (skipName h05_08 (skipName h05_09 (skipName h05_10 (skipName h05_11 (skipName h05_12 (skipName h05_13 (skipName h05_15 (skipName h05_16 (skipName h05_17 (skipName h05_18 (List.not_mem_nil))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h06_07 (skipName h06_08 (skipName h06_09 (skipName h06_10 (skipName h06_11 (skipName h06_12 (skipName h06_13 (skipName h06_15 (skipName h06_16 (skipName h06_17 (skipName h06_18 (List.not_mem_nil)))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h07_08 (skipName h07_09 (skipName h07_10 (skipName h07_11 (skipName h07_12 (skipName h07_13 (skipName h07_15 (skipName h07_16 (skipName h07_17 (skipName h07_18 (List.not_mem_nil))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h08_09 (skipName h08_10 (skipName h08_11 (skipName h08_12 (skipName h08_13 (skipName h08_15 (skipName h08_16 (skipName h08_17 (skipName h08_18 (List.not_mem_nil)))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h09_10 (skipName h09_11 (skipName h09_12 (skipName h09_13 (skipName h09_15 (skipName h09_16 (skipName h09_17 (skipName h09_18 (List.not_mem_nil))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h10_11 (skipName h10_12 (skipName h10_13 (skipName h10_15 (skipName h10_16 (skipName h10_17 (skipName h10_18 (List.not_mem_nil)))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h11_12 (skipName h11_13 (skipName h11_15 (skipName h11_16 (skipName h11_17 (skipName h11_18 (List.not_mem_nil))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h12_13 (skipName h12_15 (skipName h12_16 (skipName h12_17 (skipName h12_18 (List.not_mem_nil)))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h13_15 (skipName h13_16 (skipName h13_17 (skipName h13_18 (List.not_mem_nil))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h15_16 (skipName h15_17 (skipName h15_18 (List.not_mem_nil)))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h16_17 (skipName h16_18 (List.not_mem_nil))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h17_18 (List.not_mem_nil)), ?_⟩
    refine List.nodup_cons.mpr ⟨(List.not_mem_nil), ?_⟩
    exact List.nodup_nil
  intro h
  simp only [Names.active, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with s | s | s | s | s | s | s | s | s | s | s | s | s | s | s | s | s | s
  · exact (h00_14.symm s).elim
  · exact (h01_14.symm s).elim
  · exact (h02_14.symm s).elim
  · exact (h03_14.symm s).elim
  · exact (h04_14.symm s).elim
  · exact (h05_14.symm s).elim
  · exact (h06_14.symm s).elim
  · exact Or.inl s
  · exact (h08_14.symm s).elim
  · exact Or.inr ⟨rfl,s⟩
  · exact (h10_14.symm s).elim
  · exact (h11_14.symm s).elim
  · exact (h12_14.symm s).elim
  · exact (h13_14.symm s).elim
  · exact (h14_15 s).elim
  · exact (h14_16 s).elim
  · exact (h14_17 s).elim
  · exact (h14_18 s).elim
private theorem polar10 (e : Known M l true false) : Constraints l false := by
  have h00_01 := bit e.cA1 e.cM0 (by decide)
  have h00_02 := way e.cA1 e.cG0 (by decide)
  have h00_03 := bit e.cA1 e.cH0 (by decide)
  have h00_04 := bit e.cA1 e.cI0 (by decide)
  have h00_06 := way e.cA1 e.cF0 (by decide)
  have h00_07 := bit e.cA1 e.cB0 (by decide)
  have h00_08 := bit e.cA0 e.cK1 (by decide)
  have h00_09 := bit e.cA1 e.cN0 (by decide)
  have h00_10 := bit e.cA1 e.cX0 (by decide)
  have h00_11 := bit e.cA1 e.zback (by decide)
  have h00_12 := bit e.cA1 e.o0 (by decide)
  have h00_13 := bit e.cA0 e.cY1 (by decide)
  have h00_14 := bit e.cA0 e.cC1 (by decide)
  have h00_15 := bit e.cA0 e.u1 (by decide)
  have h00_16 := way e.cA1 e.v0 (by decide)
  have h00_17 := bit e.cA0 e.w1 (by decide)
  have h00_18 := way e.cA1 e.y0 (by decide)
  have h01_02 := bit e.cM0 e.cG0 (by decide)
  have h01_03 := bit e.cM1 e.cH1 (by decide)
  have h01_04 := way e.cM0 e.cI0 (by decide)
  have h01_05 := bit e.cM0 e.cL1 (by decide)
  have h01_06 := bit e.cM0 e.cF0 (by decide)
  have h01_07 := bit e.cM1 e.cB1 (by decide)
  have h01_08 := bit e.cM0 e.cK0 (by decide)
  have h01_09 := way e.cM0 e.cN0 (by decide)
  have h01_10 := way e.cM0 e.cX0 (by decide)
  have h01_11 := way e.cM1 e.zleft (by decide)
  have h01_12 := way e.cM0 e.o0 (by decide)
  have h01_13 := bit e.cM0 e.cY0 (by decide)
  have h01_14 := bit e.cM1 e.cC1 (by decide)
  have h01_15 := bit e.cM1 e.u1 (by decide)
  have h01_16 := bit e.cM0 e.v0 (by decide)
  have h01_17 := bit e.cM1 e.w1 (by decide)
  have h01_18 := bit e.cM0 e.y0 (by decide)
  have h02_03 := bit e.cG0 e.cH0 (by decide)
  have h02_04 := bit e.cG0 e.cI0 (by decide)
  have h02_05 := way e.cG0 e.cL1 (by decide)
  have h02_06 := bit e.cG1 e.cF1 (by decide)
  have h02_07 := bit e.cG0 e.cB0 (by decide)
  have h02_08 := way e.cG0 e.cK0 (by decide)
  have h02_09 := bit e.cG0 e.cN0 (by decide)
  have h02_10 := bit e.cG0 e.cX0 (by decide)
  have h02_11 := bit e.cG0 e.zback (by decide)
  have h02_12 := bit e.cG0 e.o0 (by decide)
  have h02_13 := way e.cG0 e.cY0 (by decide)
  have h02_14 := bit e.cG1 e.cC1 (by decide)
  have h02_15 := bit e.cG1 e.u1 (by decide)
  have h02_16 := way e.cG1 e.v1 (by decide)
  have h02_17 := bit e.cG1 e.w1 (by decide)
  have h03_04 := way e.cH0 e.cI0 (by decide)
  have h03_05 := bit e.cH0 e.cL1 (by decide)
  have h03_06 := bit e.cH0 e.cF0 (by decide)
  have h03_07 := way e.cH1 e.cB1 (by decide)
  have h03_08 := bit e.cH0 e.cK0 (by decide)
  have h03_09 := way e.cH0 e.cN0 (by decide)
  have h03_10 := way e.cH0 e.cX0 (by decide)
  have h03_11 := bit e.cH1 e.zleft (by decide)
  have h03_12 := way e.cH0 e.o0 (by decide)
  have h03_13 := bit e.cH0 e.cY0 (by decide)
  have h03_14 := way e.cH1 e.cC1 (by decide)
  have h03_15 := way e.cH1 e.u1 (by decide)
  have h03_16 := bit e.cH0 e.v0 (by decide)
  have h03_18 := bit e.cH0 e.y0 (by decide)
  have h04_05 := bit e.cI0 e.cL1 (by decide)
  have h04_06 := bit e.cI0 e.cF0 (by decide)
  have h04_07 := way e.cI0 e.cB0 (by decide)
  have h04_08 := bit e.cI0 e.cK0 (by decide)
  have h04_10 := bit e.cI1 e.xleft (by decide)
  have h04_11 := way e.cI0 e.zback (by decide)
  have h04_13 := bit e.cI0 e.cY0 (by decide)
  have h04_16 := bit e.cI0 e.v0 (by decide)
  have h04_17 := way e.cI1 e.w1 (by decide)
  have h04_18 := bit e.cI0 e.y0 (by decide)
  have h05_06 := way e.cL1 e.cF0 (by decide)
  have h05_07 := bit e.cL1 e.cB0 (by decide)
  have h05_08 := bit e.cL0 e.cK1 (by decide)
  have h05_09 := bit e.cL1 e.cN0 (by decide)
  have h05_10 := bit e.cL1 e.cX0 (by decide)
  have h05_11 := bit e.cL1 e.zback (by decide)
  have h05_12 := bit e.cL1 e.o0 (by decide)
  have h05_13 := bit e.cL0 e.cY1 (by decide)
  have h05_14 := bit e.cL0 e.cC1 (by decide)
  have h05_15 := bit e.cL0 e.u1 (by decide)
  have h05_16 := way e.cL1 e.v0 (by decide)
  have h05_17 := bit e.cL0 e.w1 (by decide)
  have h05_18 := way e.cL1 e.y0 (by decide)
  have h06_07 := bit e.cF0 e.cB0 (by decide)
  have h06_08 := way e.cF0 e.cK0 (by decide)
  have h06_09 := bit e.cF0 e.cN0 (by decide)
  have h06_10 := bit e.cF0 e.cX0 (by decide)
  have h06_11 := bit e.cF0 e.zback (by decide)
  have h06_12 := bit e.cF0 e.o0 (by decide)
  have h06_13 := way e.cF0 e.cY0 (by decide)
  have h06_16 := bit e.cF1 e.v1 (by decide)
  have h06_17 := way e.cF1 e.w1 (by decide)
  have h06_18 := bit e.cF1 e.y1 (by decide)
  have h07_08 := bit e.cB0 e.cK0 (by decide)
  have h07_09 := way e.cB0 e.cN0 (by decide)
  have h07_10 := way e.cB0 e.cX0 (by decide)
  have h07_11 := bit e.cB1 e.zleft (by decide)
  have h07_12 := way e.cB0 e.o0 (by decide)
  have h07_13 := bit e.cB0 e.cY0 (by decide)
  have h07_16 := bit e.cB0 e.v0 (by decide)
  have h07_17 := way e.cB1 e.w1 (by decide)
  have h07_18 := bit e.cB0 e.y0 (by decide)
  have h08_09 := bit e.cK0 e.cN0 (by decide)
  have h08_10 := bit e.cK0 e.cX0 (by decide)
  have h08_11 := bit e.cK0 e.zback (by decide)
  have h08_12 := bit e.cK0 e.o0 (by decide)
  have h08_13 := way e.cK1 e.cY1 (by decide)
  have h08_14 := way e.cK1 e.cC1 (by decide)
  have h08_15 := way e.cK1 e.u1 (by decide)
  have h08_16 := way e.cK0 e.v0 (by decide)
  have h08_18 := way e.cK0 e.y0 (by decide)
  have h09_10 := bit e.cN1 e.xleft (by decide)
  have h09_11 := way e.cN0 e.zback (by decide)
  have h09_13 := bit e.cN0 e.cY0 (by decide)
  have h09_16 := bit e.cN0 e.v0 (by decide)
  have h09_17 := way e.cN1 e.w1 (by decide)
  have h09_18 := bit e.cN0 e.y0 (by decide)
  have h10_11 := way e.cX0 e.zback (by decide)
  have h10_12 := bit e.xleft e.cO1 (by decide)
  have h10_13 := bit e.cX0 e.cY0 (by decide)
  have h10_14 := bit e.xleft e.cC1 (by decide)
  have h10_15 := bit e.xleft e.u1 (by decide)
  have h10_16 := bit e.cX0 e.v0 (by decide)
  have h10_17 := bit e.xleft e.w1 (by decide)
  have h10_18 := bit e.cX0 e.y0 (by decide)
  have h11_12 := way e.zback e.o0 (by decide)
  have h11_13 := bit e.zback e.cY0 (by decide)
  have h11_14 := bit e.zleft e.cC1 (by decide)
  have h11_15 := bit e.zleft e.u1 (by decide)
  have h11_16 := bit e.zback e.v0 (by decide)
  have h11_17 := bit e.zleft e.w1 (by decide)
  have h11_18 := bit e.zback e.y0 (by decide)
  have h12_13 := bit e.o0 e.cY0 (by decide)
  have h12_16 := bit e.o0 e.v0 (by decide)
  have h12_17 := way e.cO1 e.w1 (by decide)
  have h12_18 := bit e.o0 e.y0 (by decide)
  have h13_16 := way e.cY0 e.v0 (by decide)
  have h13_17 := way e.cY1 e.w1 (by decide)
  have h13_18 := way e.cY0 e.y0 (by decide)
  have h14_16 := bit e.cC1 e.v1 (by decide)
  have h14_17 := way e.cC1 e.w1 (by decide)
  have h14_18 := bit e.cC1 e.y1 (by decide)
  have h15_16 := bit e.u1 e.v1 (by decide)
  have h15_17 := way e.u1 e.w1 (by decide)
  have h15_18 := bit e.u1 e.y1 (by decide)
  have h16_17 := bit e.v1 e.w1 (by decide)
  have h16_18 := way e.v1 e.y1 (by decide)
  have h17_18 := bit e.w1 e.y1 (by decide)
  have h00_05 := dest e.cA0 e.cL0 h06_08.symm
  have h02_18 := dest e.cG0 e.y0 h02_10
  have h03_17 := dest e.cH1 e.w1 h03_18
  have h04_09 := dest e.cI0 e.cN0 h00_07
  have h04_12 := dest e.cI0 e.o0 h00_15
  have h04_14 := dest e.cI1 e.cC1 h05_07
  have h04_15 := dest e.cI1 e.u1 h05_16
  have h06_14 := dest e.cF1 e.cC1 h06_07
  have h06_15 := dest e.cF1 e.u1 h06_16
  have h07_15 := dest e.cB1 e.u1 h07_16
  have h08_17 := dest e.cK1 e.w1 h13_18
  have h09_12 := dest e.cN1 e.cO1 h01_09.symm
  have h09_14 := dest e.cN1 e.cC1 h07_09.symm
  have h09_15 := dest e.cN1 e.u1 h09_16
  have h12_14 := dest e.cO1 e.cC1 h01_07
  have h12_15 := dest e.cO1 e.u1 h01_16
  have h13_14 := dest e.cY1 e.cC1 h07_13.symm
  have h13_15 := dest e.cY1 e.u1 h13_16
  have h14_15 := dest e.cC1 e.u1 h07_16
  constructor
  · unfold Names.active
    refine List.nodup_cons.mpr ⟨(skipName h00_01 (skipName h00_02 (skipName h00_03 (skipName h00_04 (skipName h00_05 (skipName h00_06 (skipName h00_07 (skipName h00_08 (skipName h00_09 (skipName h00_10 (skipName h00_11 (skipName h00_12 (skipName h00_13 (skipName h00_15 (skipName h00_16 (skipName h00_17 (skipName h00_18 (List.not_mem_nil)))))))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h01_02 (skipName h01_03 (skipName h01_04 (skipName h01_05 (skipName h01_06 (skipName h01_07 (skipName h01_08 (skipName h01_09 (skipName h01_10 (skipName h01_11 (skipName h01_12 (skipName h01_13 (skipName h01_15 (skipName h01_16 (skipName h01_17 (skipName h01_18 (List.not_mem_nil))))))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h02_03 (skipName h02_04 (skipName h02_05 (skipName h02_06 (skipName h02_07 (skipName h02_08 (skipName h02_09 (skipName h02_10 (skipName h02_11 (skipName h02_12 (skipName h02_13 (skipName h02_15 (skipName h02_16 (skipName h02_17 (skipName h02_18 (List.not_mem_nil)))))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h03_04 (skipName h03_05 (skipName h03_06 (skipName h03_07 (skipName h03_08 (skipName h03_09 (skipName h03_10 (skipName h03_11 (skipName h03_12 (skipName h03_13 (skipName h03_15 (skipName h03_16 (skipName h03_17 (skipName h03_18 (List.not_mem_nil))))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h04_05 (skipName h04_06 (skipName h04_07 (skipName h04_08 (skipName h04_09 (skipName h04_10 (skipName h04_11 (skipName h04_12 (skipName h04_13 (skipName h04_15 (skipName h04_16 (skipName h04_17 (skipName h04_18 (List.not_mem_nil)))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h05_06 (skipName h05_07 (skipName h05_08 (skipName h05_09 (skipName h05_10 (skipName h05_11 (skipName h05_12 (skipName h05_13 (skipName h05_15 (skipName h05_16 (skipName h05_17 (skipName h05_18 (List.not_mem_nil))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h06_07 (skipName h06_08 (skipName h06_09 (skipName h06_10 (skipName h06_11 (skipName h06_12 (skipName h06_13 (skipName h06_15 (skipName h06_16 (skipName h06_17 (skipName h06_18 (List.not_mem_nil)))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h07_08 (skipName h07_09 (skipName h07_10 (skipName h07_11 (skipName h07_12 (skipName h07_13 (skipName h07_15 (skipName h07_16 (skipName h07_17 (skipName h07_18 (List.not_mem_nil))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h08_09 (skipName h08_10 (skipName h08_11 (skipName h08_12 (skipName h08_13 (skipName h08_15 (skipName h08_16 (skipName h08_17 (skipName h08_18 (List.not_mem_nil)))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h09_10 (skipName h09_11 (skipName h09_12 (skipName h09_13 (skipName h09_15 (skipName h09_16 (skipName h09_17 (skipName h09_18 (List.not_mem_nil))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h10_11 (skipName h10_12 (skipName h10_13 (skipName h10_15 (skipName h10_16 (skipName h10_17 (skipName h10_18 (List.not_mem_nil)))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h11_12 (skipName h11_13 (skipName h11_15 (skipName h11_16 (skipName h11_17 (skipName h11_18 (List.not_mem_nil))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h12_13 (skipName h12_15 (skipName h12_16 (skipName h12_17 (skipName h12_18 (List.not_mem_nil)))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h13_15 (skipName h13_16 (skipName h13_17 (skipName h13_18 (List.not_mem_nil))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h15_16 (skipName h15_17 (skipName h15_18 (List.not_mem_nil)))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h16_17 (skipName h16_18 (List.not_mem_nil))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h17_18 (List.not_mem_nil)), ?_⟩
    refine List.nodup_cons.mpr ⟨(List.not_mem_nil), ?_⟩
    exact List.nodup_nil
  intro h
  simp only [Names.active, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with s | s | s | s | s | s | s | s | s | s | s | s | s | s | s | s | s | s
  · exact (h00_14.symm s).elim
  · exact (h01_14.symm s).elim
  · exact (h02_14.symm s).elim
  · exact (h03_14.symm s).elim
  · exact (h04_14.symm s).elim
  · exact (h05_14.symm s).elim
  · exact (h06_14.symm s).elim
  · exact Or.inl s
  · exact (h08_14.symm s).elim
  · exact (h09_14.symm s).elim
  · exact (h10_14.symm s).elim
  · exact (h11_14.symm s).elim
  · exact (h12_14.symm s).elim
  · exact (h13_14.symm s).elim
  · exact (h14_15 s).elim
  · exact (h14_16 s).elim
  · exact (h14_17 s).elim
  · exact (h14_18 s).elim
private theorem polar11 (e : Known M l true true) : Constraints l true := by
  have h00_01 := way e.cA1 e.cM0 (by decide)
  have h00_02 := bit e.cA1 e.cG0 (by decide)
  have h00_03 := bit e.cA1 e.cH0 (by decide)
  have h00_04 := bit e.cA1 e.cI0 (by decide)
  have h00_06 := bit e.cA1 e.cF1 (by decide)
  have h00_07 := bit e.cA1 e.cB0 (by decide)
  have h00_08 := bit e.cA1 e.cK1 (by decide)
  have h00_09 := bit e.cA1 e.cN1 (by decide)
  have h00_10 := bit e.cA1 e.cX0 (by decide)
  have h00_11 := bit e.cA1 e.zback (by decide)
  have h00_12 := bit e.cA1 e.o0 (by decide)
  have h00_13 := bit e.cA0 e.cY1 (by decide)
  have h00_14 := bit e.cA0 e.cC1 (by decide)
  have h00_15 := bit e.cA0 e.u1 (by decide)
  have h00_16 := way e.cA1 e.v0 (by decide)
  have h00_17 := bit e.cA0 e.w1 (by decide)
  have h00_18 := way e.cA1 e.y0 (by decide)
  have h01_02 := bit e.cM0 e.cG0 (by decide)
  have h01_03 := bit e.cM0 e.cH0 (by decide)
  have h01_04 := bit e.cM0 e.cI0 (by decide)
  have h01_05 := way e.cM0 e.cL1 (by decide)
  have h01_06 := bit e.cM0 e.cF1 (by decide)
  have h01_07 := bit e.cM0 e.cB0 (by decide)
  have h01_08 := bit e.cM0 e.cK1 (by decide)
  have h01_09 := bit e.cM0 e.cN1 (by decide)
  have h01_10 := bit e.cM0 e.cX0 (by decide)
  have h01_11 := bit e.cM0 e.zback (by decide)
  have h01_12 := bit e.cM0 e.o0 (by decide)
  have h01_13 := way e.cM0 e.cY0 (by decide)
  have h01_14 := bit e.cM1 e.cC1 (by decide)
  have h01_15 := bit e.cM1 e.u1 (by decide)
  have h01_17 := bit e.cM1 e.w1 (by decide)
  have h01_18 := way e.cM1 e.y1 (by decide)
  have h02_03 := bit e.cG1 e.cH1 (by decide)
  have h02_04 := way e.cG0 e.cI0 (by decide)
  have h02_05 := bit e.cG0 e.cL1 (by decide)
  have h02_06 := way e.cG0 e.cF1 (by decide)
  have h02_07 := bit e.cG1 e.cB1 (by decide)
  have h02_08 := way e.cG1 e.cK0 (by decide)
  have h02_09 := way e.cG0 e.cN1 (by decide)
  have h02_10 := way e.cG0 e.cX0 (by decide)
  have h02_12 := way e.cG0 e.o0 (by decide)
  have h02_13 := bit e.cG0 e.cY0 (by decide)
  have h02_14 := bit e.cG1 e.cC1 (by decide)
  have h02_15 := bit e.cG1 e.u1 (by decide)
  have h02_16 := bit e.cG0 e.v0 (by decide)
  have h02_17 := bit e.cG1 e.w1 (by decide)
  have h02_18 := bit e.cG0 e.y0 (by decide)
  have h03_04 := way e.cH0 e.cI0 (by decide)
  have h03_05 := bit e.cH0 e.cL1 (by decide)
  have h03_06 := way e.cH0 e.cF1 (by decide)
  have h03_07 := way e.cH1 e.cB1 (by decide)
  have h03_08 := bit e.cH1 e.cK0 (by decide)
  have h03_09 := way e.cH0 e.cN1 (by decide)
  have h03_10 := way e.cH0 e.cX0 (by decide)
  have h03_11 := bit e.cH1 e.zleft (by decide)
  have h03_12 := way e.cH0 e.o0 (by decide)
  have h03_13 := bit e.cH0 e.cY0 (by decide)
  have h03_14 := way e.cH1 e.cC1 (by decide)
  have h03_15 := way e.cH1 e.u1 (by decide)
  have h03_16 := bit e.cH0 e.v0 (by decide)
  have h03_18 := bit e.cH0 e.y0 (by decide)
  have h04_05 := bit e.cI0 e.cL1 (by decide)
  have h04_06 := bit e.cI1 e.cF0 (by decide)
  have h04_07 := way e.cI0 e.cB0 (by decide)
  have h04_08 := way e.cI0 e.cK1 (by decide)
  have h04_10 := bit e.cI1 e.xleft (by decide)
  have h04_11 := way e.cI0 e.zback (by decide)
  have h04_13 := bit e.cI0 e.cY0 (by decide)
  have h04_16 := bit e.cI0 e.v0 (by decide)
  have h04_17 := way e.cI1 e.w1 (by decide)
  have h04_18 := bit e.cI0 e.y0 (by decide)
  have h05_06 := bit e.cL1 e.cF1 (by decide)
  have h05_07 := bit e.cL1 e.cB0 (by decide)
  have h05_08 := bit e.cL1 e.cK1 (by decide)
  have h05_09 := bit e.cL1 e.cN1 (by decide)
  have h05_10 := bit e.cL1 e.cX0 (by decide)
  have h05_11 := bit e.cL1 e.zback (by decide)
  have h05_12 := bit e.cL1 e.o0 (by decide)
  have h05_13 := bit e.cL0 e.cY1 (by decide)
  have h05_14 := bit e.cL0 e.cC1 (by decide)
  have h05_15 := bit e.cL0 e.u1 (by decide)
  have h05_16 := way e.cL1 e.v0 (by decide)
  have h05_17 := bit e.cL0 e.w1 (by decide)
  have h05_18 := way e.cL1 e.y0 (by decide)
  have h06_07 := way e.cF1 e.cB0 (by decide)
  have h06_08 := way e.cF1 e.cK1 (by decide)
  have h06_09 := bit e.cF0 e.cN0 (by decide)
  have h06_11 := way e.cF1 e.zback (by decide)
  have h06_12 := bit e.cF0 e.cO1 (by decide)
  have h06_13 := bit e.cF1 e.cY0 (by decide)
  have h06_14 := bit e.cF0 e.cC1 (by decide)
  have h06_15 := bit e.cF0 e.u1 (by decide)
  have h06_16 := bit e.cF1 e.v0 (by decide)
  have h06_17 := bit e.cF0 e.w1 (by decide)
  have h06_18 := bit e.cF1 e.y0 (by decide)
  have h07_08 := bit e.cB1 e.cK0 (by decide)
  have h07_09 := way e.cB0 e.cN1 (by decide)
  have h07_10 := way e.cB0 e.cX0 (by decide)
  have h07_11 := bit e.cB1 e.zleft (by decide)
  have h07_12 := way e.cB0 e.o0 (by decide)
  have h07_13 := bit e.cB0 e.cY0 (by decide)
  have h07_16 := bit e.cB0 e.v0 (by decide)
  have h07_17 := way e.cB1 e.w1 (by decide)
  have h07_18 := bit e.cB0 e.y0 (by decide)
  have h08_09 := way e.cK1 e.cN1 (by decide)
  have h08_10 := way e.cK1 e.cX0 (by decide)
  have h08_11 := way e.cK0 e.zleft (by decide)
  have h08_12 := way e.cK1 e.o0 (by decide)
  have h08_13 := bit e.cK1 e.cY0 (by decide)
  have h08_14 := bit e.cK0 e.cC1 (by decide)
  have h08_15 := bit e.cK0 e.u1 (by decide)
  have h08_16 := bit e.cK1 e.v0 (by decide)
  have h08_17 := bit e.cK0 e.w1 (by decide)
  have h08_18 := bit e.cK1 e.y0 (by decide)
  have h09_10 := bit e.cN0 e.xleft (by decide)
  have h09_11 := way e.cN1 e.zback (by decide)
  have h09_13 := bit e.cN1 e.cY0 (by decide)
  have h09_16 := bit e.cN1 e.v0 (by decide)
  have h09_17 := way e.cN0 e.w1 (by decide)
  have h09_18 := bit e.cN1 e.y0 (by decide)
  have h10_11 := way e.cX0 e.zback (by decide)
  have h10_12 := bit e.xleft e.cO1 (by decide)
  have h10_13 := bit e.cX0 e.cY0 (by decide)
  have h10_14 := bit e.xleft e.cC1 (by decide)
  have h10_15 := bit e.xleft e.u1 (by decide)
  have h10_16 := bit e.cX0 e.v0 (by decide)
  have h10_17 := bit e.xleft e.w1 (by decide)
  have h10_18 := bit e.cX0 e.y0 (by decide)
  have h11_12 := way e.zback e.o0 (by decide)
  have h11_13 := bit e.zback e.cY0 (by decide)
  have h11_14 := bit e.zleft e.cC1 (by decide)
  have h11_15 := bit e.zleft e.u1 (by decide)
  have h11_16 := bit e.zback e.v0 (by decide)
  have h11_17 := bit e.zleft e.w1 (by decide)
  have h11_18 := bit e.zback e.y0 (by decide)
  have h12_13 := bit e.o0 e.cY0 (by decide)
  have h12_16 := bit e.o0 e.v0 (by decide)
  have h12_17 := way e.cO1 e.w1 (by decide)
  have h12_18 := bit e.o0 e.y0 (by decide)
  have h13_16 := way e.cY0 e.v0 (by decide)
  have h13_17 := way e.cY1 e.w1 (by decide)
  have h13_18 := way e.cY0 e.y0 (by decide)
  have h14_16 := bit e.cC1 e.v1 (by decide)
  have h14_17 := way e.cC1 e.w1 (by decide)
  have h14_18 := bit e.cC1 e.y1 (by decide)
  have h15_16 := bit e.u1 e.v1 (by decide)
  have h15_17 := way e.u1 e.w1 (by decide)
  have h15_18 := bit e.u1 e.y1 (by decide)
  have h16_17 := bit e.v1 e.w1 (by decide)
  have h16_18 := way e.v1 e.y1 (by decide)
  have h17_18 := bit e.w1 e.y1 (by decide)
  have h00_05 := dest e.cA0 e.cL0 h06_08.symm
  have h01_16 := dest e.cM0 e.v0 h02_17
  have h02_11 := dest e.cG0 e.zback h02_10
  have h03_17 := dest e.cH1 e.w1 h03_18
  have h04_09 := dest e.cI0 e.cN1 h00_09
  have h04_12 := dest e.cI0 e.o0 h00_15
  have h04_14 := dest e.cI1 e.cC1 h05_07
  have h04_15 := dest e.cI1 e.u1 h05_16
  have h06_10 := dest e.cF1 e.cX0 h06_12
  have h07_15 := dest e.cB1 e.u1 h07_16
  have h09_12 := dest e.cN0 e.cO1 h01_07.symm
  have h09_15 := dest e.cN0 e.u1 h07_16
  have h12_14 := dest e.cO1 e.cC1 h01_07
  have h13_14 := dest e.cY1 e.cC1 h07_13.symm
  have h13_15 := dest e.cY1 e.u1 h13_16
  have h14_15 := dest e.cC1 e.u1 h07_16
  have h12_15 := dest e.cO1 e.u1 h01_16
  constructor
  · unfold Names.active
    refine List.nodup_cons.mpr ⟨(skipName h00_01 (skipName h00_02 (skipName h00_03 (skipName h00_04 (skipName h00_05 (skipName h00_06 (skipName h00_07 (skipName h00_08 (skipName h00_09 (skipName h00_10 (skipName h00_11 (skipName h00_12 (skipName h00_13 (skipName h00_15 (skipName h00_16 (skipName h00_17 (skipName h00_18 (List.not_mem_nil)))))))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h01_02 (skipName h01_03 (skipName h01_04 (skipName h01_05 (skipName h01_06 (skipName h01_07 (skipName h01_08 (skipName h01_09 (skipName h01_10 (skipName h01_11 (skipName h01_12 (skipName h01_13 (skipName h01_15 (skipName h01_16 (skipName h01_17 (skipName h01_18 (List.not_mem_nil))))))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h02_03 (skipName h02_04 (skipName h02_05 (skipName h02_06 (skipName h02_07 (skipName h02_08 (skipName h02_09 (skipName h02_10 (skipName h02_11 (skipName h02_12 (skipName h02_13 (skipName h02_15 (skipName h02_16 (skipName h02_17 (skipName h02_18 (List.not_mem_nil)))))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h03_04 (skipName h03_05 (skipName h03_06 (skipName h03_07 (skipName h03_08 (skipName h03_09 (skipName h03_10 (skipName h03_11 (skipName h03_12 (skipName h03_13 (skipName h03_15 (skipName h03_16 (skipName h03_17 (skipName h03_18 (List.not_mem_nil))))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h04_05 (skipName h04_06 (skipName h04_07 (skipName h04_08 (skipName h04_09 (skipName h04_10 (skipName h04_11 (skipName h04_12 (skipName h04_13 (skipName h04_15 (skipName h04_16 (skipName h04_17 (skipName h04_18 (List.not_mem_nil)))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h05_06 (skipName h05_07 (skipName h05_08 (skipName h05_09 (skipName h05_10 (skipName h05_11 (skipName h05_12 (skipName h05_13 (skipName h05_15 (skipName h05_16 (skipName h05_17 (skipName h05_18 (List.not_mem_nil))))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h06_07 (skipName h06_08 (skipName h06_09 (skipName h06_10 (skipName h06_11 (skipName h06_12 (skipName h06_13 (skipName h06_15 (skipName h06_16 (skipName h06_17 (skipName h06_18 (List.not_mem_nil)))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h07_08 (skipName h07_09 (skipName h07_10 (skipName h07_11 (skipName h07_12 (skipName h07_13 (skipName h07_15 (skipName h07_16 (skipName h07_17 (skipName h07_18 (List.not_mem_nil))))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h08_09 (skipName h08_10 (skipName h08_11 (skipName h08_12 (skipName h08_13 (skipName h08_15 (skipName h08_16 (skipName h08_17 (skipName h08_18 (List.not_mem_nil)))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h09_10 (skipName h09_11 (skipName h09_12 (skipName h09_13 (skipName h09_15 (skipName h09_16 (skipName h09_17 (skipName h09_18 (List.not_mem_nil))))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h10_11 (skipName h10_12 (skipName h10_13 (skipName h10_15 (skipName h10_16 (skipName h10_17 (skipName h10_18 (List.not_mem_nil)))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h11_12 (skipName h11_13 (skipName h11_15 (skipName h11_16 (skipName h11_17 (skipName h11_18 (List.not_mem_nil))))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h12_13 (skipName h12_15 (skipName h12_16 (skipName h12_17 (skipName h12_18 (List.not_mem_nil)))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h13_15 (skipName h13_16 (skipName h13_17 (skipName h13_18 (List.not_mem_nil))))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h15_16 (skipName h15_17 (skipName h15_18 (List.not_mem_nil)))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h16_17 (skipName h16_18 (List.not_mem_nil))), ?_⟩
    refine List.nodup_cons.mpr ⟨(skipName h17_18 (List.not_mem_nil)), ?_⟩
    refine List.nodup_cons.mpr ⟨(List.not_mem_nil), ?_⟩
    exact List.nodup_nil
  intro h
  simp only [Names.active, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with s | s | s | s | s | s | s | s | s | s | s | s | s | s | s | s | s | s
  · exact (h00_14.symm s).elim
  · exact (h01_14.symm s).elim
  · exact (h02_14.symm s).elim
  · exact (h03_14.symm s).elim
  · exact (h04_14.symm s).elim
  · exact (h05_14.symm s).elim
  · exact (h06_14.symm s).elim
  · exact Or.inl s
  · exact (h08_14.symm s).elim
  · exact Or.inr ⟨rfl,s⟩
  · exact (h10_14.symm s).elim
  · exact (h11_14.symm s).elim
  · exact (h12_14.symm s).elim
  · exact (h13_14.symm s).elim
  · exact (h14_15 s).elim
  · exact (h14_16 s).elim
  · exact (h14_17 s).elim
  · exact (h14_18 s).elim

theorem constraints (e : Known M l i j) : Constraints l j := by
  cases i <;> cases j
  · exact polar00 e
  · exact polar01 e
  · exact polar10 e
  · exact polar11 e

theorem atLeast18 (e : Known M l i j) : 18 ≤ k := by
  have h := @Finset.card_le_univ (Fin k) _ l.active.toFinset
  rw [List.toFinset_card_of_nodup e.constraints.1, Fintype.card_fin] at h
  exact h

theorem covers (e : Known M l i j) (cut : k ≤ 18) (q : Fin k) : q ∈ l.active := by
  have f : l.active.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup e.constraints.1, Fintype.card_fin]
    exact Nat.le_antisymm e.atLeast18 cut
  exact List.mem_toFinset.mp (f.symm ▸ Finset.mem_univ q)

theorem alias_or (e : Known M l i j) (cut : k ≤ 18) :
    l.qC = l.qB ∨ (j = true ∧ l.qC = l.qN) :=
  e.constraints.2 (e.covers cut _)

end Known
end Goldbach18.Mirror41
#print axioms Goldbach18.Mirror41.Known.atLeast18
#print axioms Goldbach18.Mirror41.Known.alias_or
