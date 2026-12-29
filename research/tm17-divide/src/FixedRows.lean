import OnePass
import Mathlib.Data.Fintype.Card
/-! A sharp state bound for the two exact rule templates.
No hypothesis about reachability, colors or the free exit. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.FixedRows
open ColorCore OnePass
variable {k : ℕ} {c : Code} {j : Labels k} {m : Machine k}
variable {p q : Fin k} {b a : Bool} {u v w : Move k}

/-- A single instruction incompatible with both instructions
    of another row is a certificate of distinctness. -/
theorem separate (f : act m p b=some u) (s : act m q a=some v)
    (t : act m q (!a)=some w) (nv : u≠v) (nw : u≠w) : p≠q := by
  rintro rfl
  rcases b.eq_or_eq_not a with rfl|rfl
  · exact nv (Option.some.inj (f.symm.trans s))
  exact nw (Option.some.inj (f.symm.trans t))

theorem write {s t : Bool} {x y : Bool × Fin k} (h : s≠t) :
    (s,x)≠(t,y) := fun e => h (congrArg Prod.fst e)
theorem move {s t i j : Bool} (h : s≠t) : (i,s,p)≠(j,t,q) :=
  fun e => h (congrArg (fun z => z.2.1) e)
theorem jump {s t i j : Bool} (h : p≠q) : (i,s,p)≠(j,t,q) :=
  fun e => h (congrArg (fun z => z.2.2) e)

def eight (j : Labels k) := [j.A,j.I,j.L,j.H,j.G,j.F,j.M,j.B]
def ten (j : Labels k) := [j.A,j.I,j.L,j.H,j.G,j.F,j.M,j.B,j.K,j.N]
theorem distinct (w : Thin c j m) :
    (eight j).Nodup ∧ (Rules c j m → (ten j).Nodup) := by
  have nAI : j.A≠j.I := Ne.symm (separate w.ineg w.ax w.an (write (by simp)) (write (by simp)))
  have nAL : j.A≠j.L := Ne.symm (separate w.lx w.ax w.an (write (by simp)) (write (by simp)))
  have nAH : j.A≠j.H := separate w.ax w.hu w.hn (move (by decide)) (move (by decide))
  have nAG : j.A≠j.G := separate w.ax w.gg w.gn (move (by decide)) (move (by decide))
  have nAF : j.A≠j.F := Ne.symm (separate w.fn w.ax w.an (move (by decide)) (move (by decide)))
  have nAM : j.A≠j.M := Ne.symm (separate w.mg w.ax w.an (move (by decide)) (move (by decide)))
  have nAB : j.A≠j.B := Ne.symm (separate w.bn w.ax w.an (move (by decide)) (move (by decide)))
  have nIL : j.I≠j.L := separate w.ineg w.lx w.ln (jump nAL) (jump nAF)
  have nIH : j.I≠j.H := separate w.iu w.hu w.hn (move (by decide)) (move (by decide))
  have nIG : j.I≠j.G := separate w.iu w.gg w.gn (move (by decide)) (move (by decide))
  have nIF : j.I≠j.F := separate w.ineg w.fy w.fn (jump nAF) (move (by decide))
  have nIM : j.I≠j.M := separate w.ineg w.mg w.mn (move (by decide)) (jump nAB)
  have nIB : j.I≠j.B := separate w.ineg w.br w.bn (jump nAB) (move (by decide))
  have nLH : j.L≠j.H := separate w.lx w.hu w.hn (move (by decide)) (move (by decide))
  have nLG : j.L≠j.G := separate w.lx w.gg w.gn (move (by decide)) (move (by decide))
  have nLF : j.L≠j.F := separate w.ln w.fy w.fn (write (by simp)) (move (by decide))
  have nLM : j.L≠j.M := Ne.symm (separate w.mg w.lx w.ln (move (by decide)) (move (by decide)))
  have nLB : j.L≠j.B := separate w.ln w.br w.bn (write (by simp)) (move (by decide))
  have nHG : j.H≠j.G := separate w.hu w.gg w.gn (jump nIG) (write (by simp))
  have nHF : j.H≠j.F := separate w.hu w.fy w.fn (move (by decide)) (jump nIM)
  have nHM : j.H≠j.M := separate w.hu w.mg w.mn (jump nIG) (move (by decide))
  have nHB : j.H≠j.B := separate w.hu w.br w.bn (move (by decide)) (jump nIM)
  have nGF : j.G≠j.F := separate w.gn w.fy w.fn (move (by decide)) (jump nHM)
  have nGM : j.G≠j.M := separate w.gg w.mg w.mn (write (by simp)) (move (by decide))
  have nGB : j.G≠j.B := separate w.gg w.br w.bn (move (by decide)) (jump nGM)
  have nFM : j.F≠j.M := separate w.fy w.mg w.mn (move (by decide)) (write (by simp))
  have nFB : j.F≠j.B := separate w.fn w.br w.bn (move (by decide)) (write (by simp))
  have nMB : j.M≠j.B := separate w.mg w.br w.bn (move (by decide)) (jump nGM)
  refine ⟨by simp [eight,nAI,nAL,nAH,nAG,nAF,nAM,nAB,nIL,nIH,nIG,nIF,nIM,nIB,nLH,nLG,nLF,nLM,nLB,nHG,nHF,nHM,nHB,nGF,nGM,nGB,nFM,nFB,nMB],?_⟩
  intro h
  have nIN : j.I≠j.N := Ne.symm (separate h.nn w.iu w.ineg (jump (Ne.symm nLB)) (jump (Ne.symm nAB)))
  have nLN : j.L≠j.N := separate w.ln h.ny h.nn (write (by simp)) (write (by simp))
  have nHK : j.H≠j.K := separate w.hu h.ky h.kn (move (by decide)) (move (by decide))
  have nHN : j.H≠j.N := separate w.hu h.ny h.nn (move (by decide)) (move (by decide))
  have nGK : j.G≠j.K := separate w.gg h.ky h.kn (move (by decide)) (move (by decide))
  have nGN : j.G≠j.N := separate w.gg h.ny h.nn (move (by decide)) (move (by decide))
  have nFK : j.F≠j.K := separate w.fn h.ky h.kn (move (by decide)) (move (by decide))
  have nFN : j.F≠j.N := separate w.fn h.ny h.nn (move (by decide)) (move (by decide))
  have nMK : j.M≠j.K := separate w.mg h.ky h.kn (move (by decide)) (move (by decide))
  have nMN : j.M≠j.N := separate w.mg h.ny h.nn (move (by decide)) (move (by decide))
  have nBK : j.B≠j.K := separate w.bn h.ky h.kn (move (by decide)) (move (by decide))
  have nBN : j.B≠j.N := separate w.bn h.ny h.nn (move (by decide)) (move (by decide))
  have nKN : j.K≠j.N := separate h.ky h.ny h.nn (write (by simp)) (write (by simp))
  have nAN : j.A≠j.N := separate w.an h.ny h.nn (jump nKN) (jump (Ne.symm nBK))
  have nIK : j.I≠j.K := Ne.symm (separate h.ky w.iu w.ineg (jump (Ne.symm nLN)) (jump (Ne.symm nAN)))
  have nLK : j.L≠j.K := Ne.symm (separate h.ky w.lx w.ln (jump (Ne.symm nLN)) (jump (Ne.symm nFN)))
  have nAK : j.A≠j.K := Ne.symm (separate h.ky w.ax w.an (jump (Ne.symm nAN)) (jump (Ne.symm nKN)))
  simp [ten,nAI,nAL,nAH,nAG,nAF,nAM,nAB,nAK,nAN,nIL,nIH,nIG,nIF,nIM,nIB,nIK,nIN,nLH,nLG,nLF,nLM,nLB,nLK,nLN,nHG,nHF,nHM,nHB,nHK,nHN,nGF,nGM,nGB,nGK,nGN,nFM,nFB,nFK,nFN,nMB,nMK,nMN,nBK,nBN,nKN]

def Live (m : Machine k) (q : Fin k) := ∀ i, act m q i≠none
theorem live (f : act m q b=some u) (g : act m q (!b)=some v) : Live m q := by
  intro i
  rcases i.eq_or_eq_not b with h|h
  · rw [h,f];simp
  rw [h,g];simp

theorem size {l : List (Fin k)} (d : l.Nodup) : l.length≤k := by
  simpa only [Fintype.card_fin] using d.length_le_card

theorem room {l : List (Fin k)} (d : l.Nodup)
    (f : ∀ a∈l, Live m a) (hole : act m q b=none) : l.length+1≤k := by
  apply size (l:=q::l)
  exact List.nodup_cons.mpr ⟨fun e => f _ e b hole,d⟩

theorem thin (h : Rules c j m) : Thin c j m :=
  ⟨h.ax,h.an,h.iu,h.ineg,h.hn,h.hu,h.lx,h.ln,h.gg,h.gn,h.fy,h.fn,h.mg,h.mn,h.br,h.bn⟩

theorem single (w : Thin c j m) :
    8≤k ∧ (∀ a i, act m a i=none → 9≤k) := by
  have d := (distinct w).1
  refine ⟨size d,fun a i hole => room d ?_ hole⟩
  simp only [eight,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact live w.ax w.an
  · exact live w.iu w.ineg
  · exact live w.lx w.ln
  · exact live w.hu w.hn
  · exact live w.gg w.gn
  · exact live w.fy w.fn
  · exact live w.mg w.mn
  · exact live w.br w.bn

theorem full (w : Rules c j m) :
    10≤k ∧ (∀ a i, act m a i=none → 11≤k) := by
  have d := (distinct (thin w)).2 w
  refine ⟨size d,fun a i hole => room d ?_ hole⟩
  simp only [ten,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact live w.ax w.an
  · exact live w.iu w.ineg
  · exact live w.lx w.ln
  · exact live w.hu w.hn
  · exact live w.gg w.gn
  · exact live w.fy w.fn
  · exact live w.mg w.mn
  · exact live w.br w.bn
  · exact live w.ky w.kn
  · exact live w.ny w.nn

end TM17.FixedRows
#print axioms TM17.FixedRows.single
#print axioms TM17.FixedRows.full
