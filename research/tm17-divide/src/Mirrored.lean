import FixedRows
/-! If both orientations of the full trial template are required, the
    two sets of occupied rows are disjoint, even with unrelated colors. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace TM17.FixedRows
open ColorCore
variable {k : ℕ} {m : Machine k} {c d : Code} {j l : Labels k}

def mirror (m : Machine k) : Machine k :=
  fun q => ((m q).1.map (fun z => (z.1,!z.2.1,z.2.2)),
            (m q).2.map (fun z => (z.1,!z.2.1,z.2.2)))

theorem flip {p q : Fin k} {b s i : Bool}
    (f : act (mirror m) p b=some (s,i,q)) : act m p b=some (s,!i,q) := by
  have a : act (mirror m) p b=(act m p b).map (fun z => (z.1,!z.2.1,z.2.2)) := by
    cases b <;> rfl
  rw [a] at f
  obtain ⟨⟨x,y,z⟩,e,r⟩ := Option.map_eq_some_iff.mp f
  rw [e]
  simp only [Prod.mk.injEq] at r
  rw [←r.1,← r.2.1,←r.2.2,Bool.not_not]

theorem disjoint (w : Rules c j m) (h : Rules d l (mirror m)) :
    List.Disjoint (ten j) (ten l) := by
  have zax := flip h.ax
  have zan := flip h.an
  have ziu := flip h.iu
  have zineg := flip h.ineg
  have zlx := flip h.lx
  have zln := flip h.ln
  have zhu := flip h.hu
  have zhn := flip h.hn
  have zgg := flip h.gg
  have zgn := flip h.gn
  have zfy := flip h.fy
  have zfn := flip h.fn
  have zmg := flip h.mg
  have zmn := flip h.mn
  have zbr := flip h.br
  have zbn := flip h.bn
  have zky := flip h.ky
  have zkn := flip h.kn
  have zny := flip h.ny
  have znn := flip h.nn
  have nAA : j.A≠l.A := separate w.ax zax zan (move (by decide)) (move (by decide))
  have nAI : j.A≠l.I := separate w.ax ziu zineg (move (by decide)) (move (by decide))
  have nAL : j.A≠l.L := separate w.ax zlx zln (move (by decide)) (move (by decide))
  have nAF : j.A≠l.F := Ne.symm (separate zfy w.ax w.an (move (by decide)) (move (by decide)))
  have nAM : j.A≠l.M := Ne.symm (separate zmn w.ax w.an (move (by decide)) (move (by decide)))
  have nAB : j.A≠l.B := separate w.ax zbr zbn (move (by decide)) (jump nAM)
  have nAK : j.A≠l.K := separate w.ax zky zkn (move (by decide)) (move (by decide))
  have nAN : j.A≠l.N := separate w.ax zny znn (move (by decide)) (move (by decide))
  have nIA : j.I≠l.A := separate w.iu zax zan (move (by decide)) (move (by decide))
  have nII : j.I≠l.I := separate w.iu ziu zineg (move (by decide)) (move (by decide))
  have nIL : j.I≠l.L := separate w.iu zlx zln (move (by decide)) (move (by decide))
  have nIF : j.I≠l.F := separate w.ineg zfy zfn (move (by decide)) (jump nAM)
  have nIM : j.I≠l.M := Ne.symm (separate zmn w.iu w.ineg (move (by decide)) (move (by decide)))
  have nIB : j.I≠l.B := separate w.ineg zbr zbn (move (by decide)) (jump nAM)
  have nIK : j.I≠l.K := separate w.iu zky zkn (move (by decide)) (move (by decide))
  have nIN : j.I≠l.N := separate w.iu zny znn (move (by decide)) (move (by decide))
  have nLA : j.L≠l.A := separate w.lx zax zan (move (by decide)) (move (by decide))
  have nLI : j.L≠l.I := separate w.lx ziu zineg (move (by decide)) (move (by decide))
  have nLL : j.L≠l.L := separate w.lx zlx zln (move (by decide)) (move (by decide))
  have nLF : j.L≠l.F := Ne.symm (separate zfy w.lx w.ln (move (by decide)) (move (by decide)))
  have nLM : j.L≠l.M := Ne.symm (separate zmn w.lx w.ln (move (by decide)) (move (by decide)))
  have nLB : j.L≠l.B := separate w.lx zbr zbn (move (by decide)) (jump nLM)
  have nLK : j.L≠l.K := separate w.lx zky zkn (move (by decide)) (move (by decide))
  have nLN : j.L≠l.N := separate w.lx zny znn (move (by decide)) (move (by decide))
  have nHA : j.H≠l.A := separate w.hu zax zan (jump nIA) (jump nIK)
  have nHI : j.H≠l.I := separate w.hu ziu zineg (jump nIL) (jump nIA)
  have nHL : j.H≠l.L := separate w.hu zlx zln (jump nIL) (jump nIF)
  have nHH : j.H≠l.H := separate w.hu zhu zhn (move (by decide)) (move (by decide))
  have nHG : j.H≠l.G := separate w.hu zgg zgn (move (by decide)) (move (by decide))
  have nHF : j.H≠l.F := separate w.hu zfy zfn (jump nIF) (move (by decide))
  have nHM : j.H≠l.M := separate w.hu zmg zmn (move (by decide)) (jump nIB)
  have nHB : j.H≠l.B := separate w.hu zbr zbn (jump nIB) (move (by decide))
  have nHN : j.H≠l.N := separate w.hu zny znn (jump nIN) (jump nIB)
  have nGI : j.G≠l.I := separate w.gn ziu zineg (jump nHL) (jump nHA)
  have nGL : j.G≠l.L := separate w.gn zlx zln (jump nHL) (jump nHF)
  have nGH : j.G≠l.H := separate w.gg zhu zhn (move (by decide)) (move (by decide))
  have nGG : j.G≠l.G := separate w.gg zgg zgn (move (by decide)) (move (by decide))
  have nGF : j.G≠l.F := separate w.gn zfy zfn (jump nHF) (move (by decide))
  have nGM : j.G≠l.M := separate w.gn zmg zmn (move (by decide)) (jump nHB)
  have nGB : j.G≠l.B := separate w.gn zbr zbn (jump nHB) (move (by decide))
  have nGN : j.G≠l.N := separate w.gn zny znn (jump nHN) (jump nHB)
  have nFA : j.F≠l.A := separate w.fy zax zan (move (by decide)) (move (by decide))
  have nFI : j.F≠l.I := separate w.fy ziu zineg (move (by decide)) (move (by decide))
  have nFL : j.F≠l.L := separate w.fy zlx zln (move (by decide)) (move (by decide))
  have nFH : j.F≠l.H := separate w.fn zhu zhn (move (by decide)) (move (by decide))
  have nFG : j.F≠l.G := separate w.fn zgg zgn (move (by decide)) (move (by decide))
  have nFM : j.F≠l.M := separate w.fy zmg zmn (jump nFG) (move (by decide))
  have nFB : j.F≠l.B := separate w.fy zbr zbn (move (by decide)) (jump nFM)
  have nFK : j.F≠l.K := separate w.fy zky zkn (move (by decide)) (move (by decide))
  have nFN : j.F≠l.N := separate w.fy zny znn (move (by decide)) (move (by decide))
  have nMA : j.M≠l.A := separate w.mn zax zan (move (by decide)) (move (by decide))
  have nMI : j.M≠l.I := separate w.mn ziu zineg (move (by decide)) (move (by decide))
  have nML : j.M≠l.L := separate w.mg zlx zln (jump nGL) (jump nGF)
  have nMH : j.M≠l.H := separate w.mg zhu zhn (move (by decide)) (move (by decide))
  have nMG : j.M≠l.G := separate w.mg zgg zgn (move (by decide)) (move (by decide))
  have nMF : j.M≠l.F := separate w.mg zfy zfn (jump nGF) (move (by decide))
  have nMM : j.M≠l.M := separate w.mg zmg zmn (move (by decide)) (jump nGB)
  have nMB : j.M≠l.B := separate w.mg zbr zbn (jump nGB) (move (by decide))
  have nMK : j.M≠l.K := separate w.mn zky zkn (move (by decide)) (move (by decide))
  have nMN : j.M≠l.N := separate w.mg zny znn (jump nGN) (jump nGB)
  have nBA : j.B≠l.A := separate w.br zax zan (move (by decide)) (move (by decide))
  have nBI : j.B≠l.I := separate w.br ziu zineg (move (by decide)) (move (by decide))
  have nBL : j.B≠l.L := separate w.br zlx zln (move (by decide)) (move (by decide))
  have nBH : j.B≠l.H := separate w.bn zhu zhn (move (by decide)) (move (by decide))
  have nBG : j.B≠l.G := separate w.bn zgg zgn (move (by decide)) (move (by decide))
  have nBF : j.B≠l.F := separate w.bn zfy zfn (jump nMF) (move (by decide))
  have nBM : j.B≠l.M := separate w.br zmg zmn (jump nBG) (move (by decide))
  have nBB : j.B≠l.B := separate w.br zbr zbn (move (by decide)) (jump nBM)
  have nBK : j.B≠l.K := separate w.br zky zkn (move (by decide)) (move (by decide))
  have nBN : j.B≠l.N := separate w.br zny znn (move (by decide)) (move (by decide))
  have nKA : j.K≠l.A := separate w.ky zax zan (move (by decide)) (move (by decide))
  have nKI : j.K≠l.I := separate w.ky ziu zineg (move (by decide)) (move (by decide))
  have nKL : j.K≠l.L := separate w.ky zlx zln (move (by decide)) (move (by decide))
  have nKF : j.K≠l.F := Ne.symm (separate zfy w.ky w.kn (move (by decide)) (move (by decide)))
  have nKM : j.K≠l.M := Ne.symm (separate zmn w.ky w.kn (move (by decide)) (move (by decide)))
  have nKB : j.K≠l.B := Ne.symm (separate zbr w.ky w.kn (move (by decide)) (move (by decide)))
  have nKK : j.K≠l.K := separate w.ky zky zkn (move (by decide)) (move (by decide))
  have nKN : j.K≠l.N := separate w.ky zny znn (move (by decide)) (move (by decide))
  have nNA : j.N≠l.A := separate w.ny zax zan (move (by decide)) (move (by decide))
  have nNI : j.N≠l.I := separate w.ny ziu zineg (move (by decide)) (move (by decide))
  have nNL : j.N≠l.L := separate w.ny zlx zln (move (by decide)) (move (by decide))
  have nNH : j.N≠l.H := separate w.nn zhu zhn (jump nBI) (jump nBH)
  have nNG : j.N≠l.G := separate w.nn zgg zgn (jump nBG) (jump nBH)
  have nNF : j.N≠l.F := separate w.nn zfy zfn (move (by decide)) (jump nBM)
  have nNM : j.N≠l.M := separate w.ny zmg zmn (jump nNG) (move (by decide))
  have nNB : j.N≠l.B := separate w.ny zbr zbn (move (by decide)) (jump nNM)
  have nNK : j.N≠l.K := separate w.ny zky zkn (move (by decide)) (move (by decide))
  have nNN : j.N≠l.N := separate w.ny zny znn (move (by decide)) (move (by decide))
  have nAH : j.A≠l.H := Ne.symm (separate zhu w.ax w.an (jump (Ne.symm nAI)) (jump (Ne.symm nKI)))
  have nIH : j.I≠l.H := separate w.ineg zhu zhn (jump nAI) (jump nAH)
  have nLH : j.L≠l.H := separate w.ln zhu zhn (jump nFI) (jump nFH)
  have nLG : j.L≠l.G := separate w.ln zgg zgn (jump nFG) (jump nFH)
  have nHK : j.H≠l.K := Ne.symm (separate zky w.hu w.hn (jump (Ne.symm nIN)) (jump (Ne.symm nHN)))
  have nGA : j.G≠l.A := separate w.gn zax zan (jump nHA) (jump nHK)
  have nGK : j.G≠l.K := Ne.symm (separate zky w.gg w.gn (jump (Ne.symm nGN)) (jump (Ne.symm nHN)))
  have nFF : j.F≠l.F := separate w.fy zfy zfn (move (by decide)) (jump nFM)
  have nKH : j.K≠l.H := separate w.ky zhu zhn (jump nNI) (jump nNH)
  have nKG : j.K≠l.G := separate w.ky zgg zgn (jump nNG) (jump nNH)
  have nAG : j.A≠l.G := separate w.an zgg zgn (jump nKG) (jump nKH)
  have nIG : j.I≠l.G := separate w.iu zgg zgn (jump nLG) (jump nLH)
  intro x i y
  simp only [ten,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp [ten,nAA,nAI,nAL,nAH,nAG,nAF,nAM,nAB,nAK,nAN] at y
  · simp [ten,nIA,nII,nIL,nIH,nIG,nIF,nIM,nIB,nIK,nIN] at y
  · simp [ten,nLA,nLI,nLL,nLH,nLG,nLF,nLM,nLB,nLK,nLN] at y
  · simp [ten,nHA,nHI,nHL,nHH,nHG,nHF,nHM,nHB,nHK,nHN] at y
  · simp [ten,nGA,nGI,nGL,nGH,nGG,nGF,nGM,nGB,nGK,nGN] at y
  · simp [ten,nFA,nFI,nFL,nFH,nFG,nFF,nFM,nFB,nFK,nFN] at y
  · simp [ten,nMA,nMI,nML,nMH,nMG,nMF,nMM,nMB,nMK,nMN] at y
  · simp [ten,nBA,nBI,nBL,nBH,nBG,nBF,nBM,nBB,nBK,nBN] at y
  · simp [ten,nKA,nKI,nKL,nKH,nKG,nKF,nKM,nKB,nKK,nKN] at y
  · simp [ten,nNA,nNI,nNL,nNH,nNG,nNF,nNM,nNB,nNK,nNN] at y

theorem allTen (w : Rules c j m) : ∀ s ∈ ten j, Live m s := by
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

theorem pair (w : Rules c j m) (h : Rules d l (mirror m)) :
    20≤k ∧ (∀ a i, act m a i=none → 21≤k) := by
  have both : (ten j ++ ten l).Nodup :=
    List.nodup_append.mpr ⟨(distinct (thin w)).2 w,(distinct (thin h)).2 h,fun _ x _ y e => disjoint w h x (e.symm ▸ y)⟩
  refine ⟨size both,fun a i hole => room both ?_ hole⟩
  intro q mem
  rcases List.mem_append.mp mem with v|v
  · exact allTen w q v
  intro b ne
  apply allTen h q v b
  have a : act (mirror m) q b=(act m q b).map (fun z => (z.1,!z.2.1,z.2.2)) := by
    cases b <;> rfl
  rw [a,ne]
  rfl

theorem no17 {M : Machine 17} {J L : Labels 17}
    (w : Rules c J M) (h : Rules d L (mirror M)) : False := by
  have := (pair w h).1
  omega

end TM17.FixedRows
#print axioms TM17.FixedRows.pair
#print axioms TM17.FixedRows.no17
