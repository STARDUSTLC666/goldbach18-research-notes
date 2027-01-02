import InferRules
/-! The sole missing command names N canonically. Its successor on 1
names C. Continuing along fixed edges determines all sixteen names. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Infer105

def Fits (m : Table) (v : ℕ) (e : Q) : Prop :=
  allowed v=true ∧ Numbering e ∧ ∀ j, j<32 → Entry m e v j

private theorem limits {v : ℕ} (a : allowed v=true) :
    v%16<16 ∧ v/16<16 := by
  simp [allowed] at a
  omega

private theorem missing {m : Table} {v : ℕ} {e : Q} (h : Fits m v e)
    (i : ℕ) (l : i<16) (u : m (e i) false=none) : i=13 := by
  have z := h.2.2 (2*i) (by omega)
  have d : (2*i)%2=0 := by omega
  rw [Entry,show 2*i/2=i by omega,d] at z
  change m (e i) false=_ at z
  rw [u,readSlot] at z
  split at z
  next p =>
    have b := limits h.1
    by_contra bad
    interval_cases i <;> first | contradiction | (simp [slot,word] at p)
    all_goals omega
  · contradiction

theorem rigid {m : Table} {v w : ℕ} {e f : Q} (h : Fits m v e) (g : Fits m w f) :
    v=w ∧ ∀ i, i<16 → e i=f i := by
  have hn : m (e 13) false=none := h.2.2 26 (by decide)
  have hN : e 13=f 13 := by
    obtain ⟨i,a,b⟩ := g.2.1.2 (e 13)
    have l := missing g i a (by rw [←b,hn])
    exact b.trans (congrArg f l)
  have next {i j : ℕ} {b d a : Bool} (l : e i=f i)
      (p : m (e i) b=some (d,a,e j)) (q : m (f i) b=some (d,a,f j)) : e j=f j := by
    rw [l,q] at p
    exact (congrArg (fun u => u.2.2) (Option.some.inj p)).symm
  have hC : e 2=f 2 := next (j:=2) (b:=true) (d:=true) (a:=true) hN
    (by simpa [Entry,slot,word,readSlot] using h.2.2 27 (by decide)) (by simpa [Entry,slot,word,readSlot] using g.2.2 27 (by decide))
  have hM : e 12=f 12 := next (j:=12) (b:=false) (d:=false) (a:=false) hC
    (by simpa [Entry,slot,word,readSlot] using h.2.2 4 (by decide)) (by simpa [Entry,slot,word,readSlot] using g.2.2 4 (by decide))
  have hG : e 6=f 6 := next (j:=6) (b:=true) (d:=true) (a:=false) hM
    (by simpa [Entry,slot,word,readSlot] using h.2.2 25 (by decide)) (by simpa [Entry,slot,word,readSlot] using g.2.2 25 (by decide))
  have hH : e 7=f 7 := next (j:=7) (b:=false) (d:=false) (a:=false) hG
    (by simpa [Entry,slot,word,readSlot] using h.2.2 12 (by decide)) (by simpa [Entry,slot,word,readSlot] using g.2.2 12 (by decide))
  have hI : e 8=f 8 := next (j:=8) (b:=false) (d:=true) (a:=false) hH
    (by simpa [Entry,slot,word,readSlot] using h.2.2 14 (by decide)) (by simpa [Entry,slot,word,readSlot] using g.2.2 14 (by decide))
  have hB : e 1=f 1 := next (j:=1) (b:=false) (d:=false) (a:=true) hI
    (by simpa [Entry,slot,word,readSlot] using h.2.2 16 (by decide)) (by simpa [Entry,slot,word,readSlot] using g.2.2 16 (by decide))
  have hL : e 11=f 11 := next (j:=11) (b:=true) (d:=false) (a:=true) hI
    (by simpa [Entry,slot,word,readSlot] using h.2.2 17 (by decide)) (by simpa [Entry,slot,word,readSlot] using g.2.2 17 (by decide))
  have hK : e 10=f 10 := next (j:=10) (b:=false) (d:=false) (a:=true) hB
    (by simpa [Entry,slot,word,readSlot] using h.2.2 2 (by decide)) (by simpa [Entry,slot,word,readSlot] using g.2.2 2 (by decide))
  have hF : e 5=f 5 := next (j:=5) (b:=false) (d:=false) (a:=true) hL
    (by simpa [Entry,slot,word,readSlot] using h.2.2 22 (by decide)) (by simpa [Entry,slot,word,readSlot] using g.2.2 22 (by decide))
  have hA : e 0=f 0 := next (j:=0) (b:=false) (d:=false) (a:=true) hK
    (by simpa [Entry,slot,word,readSlot] using h.2.2 20 (by decide)) (by simpa [Entry,slot,word,readSlot] using g.2.2 20 (by decide))
  have hD : e 3=f 3 := next (j:=3) (b:=true) (d:=false) (a:=true) hK
    (by simpa [Entry,slot,word,readSlot] using h.2.2 21 (by decide)) (by simpa [Entry,slot,word,readSlot] using g.2.2 21 (by decide))
  have hO : e 14=f 14 := next (j:=14) (b:=true) (d:=true) (a:=false) hD
    (by simpa [Entry,slot,word,readSlot] using h.2.2 7 (by decide)) (by simpa [Entry,slot,word,readSlot] using g.2.2 7 (by decide))
  have hP : e 15=f 15 := next (j:=15) (b:=false) (d:=true) (a:=false) hO
    (by simpa [Entry,slot,word,readSlot] using h.2.2 28 (by decide)) (by simpa [Entry,slot,word,readSlot] using g.2.2 28 (by decide))
  have hE : e 4=f 4 := next (j:=4) (b:=false) (d:=false) (a:=false) hP
    (by simpa [Entry,slot,word,readSlot] using h.2.2 30 (by decide)) (by simpa [Entry,slot,word,readSlot] using g.2.2 30 (by decide))
  have hJ : e 9=f 9 := next (j:=9) (b:=false) (d:=false) (a:=false) hE
    (by simpa [Entry,slot,word,readSlot] using h.2.2 8 (by decide)) (by simpa [Entry,slot,word,readSlot] using g.2.2 8 (by decide))

  have all : ∀ i, i<16 → e i=f i := by
    intro i l
    interval_cases i <;> assumption
  have same (j : ℕ) (l : j<32) :
      readSlot e (slot v j)=readSlot f (slot w j) := by
    rw [←h.2.2 j l,all _ (by omega),g.2.2 j l]
  have b := limits h.1
  have c := limits g.1
  have x := same 6 (by decide)
  have y := same 24 (by decide)
  have edge (a d : ℕ) (la : a<16) (ld : d<16)
      (t : readSlot e (16+a)=readSlot f (16+d)) : a=d := by
    simp only [readSlot,ite_eq_right (by omega : 16+a≠64),ite_eq_right (by omega : 16+d≠64),
      Option.some.injEq,Prod.mk.injEq] at t
    have p := t.2.2
    rw [show (16+a)%16=a by omega,show (16+d)%16=d by omega,all a la] at p
    exact g.2.1.1 _ _ la ld p
  have x0 := edge _ _ b.1 c.1 x
  have y0 := edge _ _ b.2 c.2 y
  exact ⟨by omega,all⟩
end Infer105
#print axioms Infer105.rigid
