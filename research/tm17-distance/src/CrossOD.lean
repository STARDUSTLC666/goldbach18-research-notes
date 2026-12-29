import CrossSingle
/-! Sharp distance results for O and D with a single marker to the left.
The entry condition allows arbitrary even rows and noninitial candidates. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace TM17.Next.Cross
variable {x : X} {i r : ℕ}

def Enters (x : X) : Prop :=
  ∃ p q : ℕ, 2≤p ∧ 3≤q ∧ 2∣p+q ∧ Seen x (view (point p q [] []))

theorem Enters.live (h : Enters x) : Live x := by
  obtain ⟨p,q,hp,hq,e,g⟩ := h
  exact (shift g).mpr (legal hp hq e)

theorem nearZero : ¬Live (single 0) := by
  let a := R (k:=17) 14 [] [true]
  have e : view a=single 0 := by
    refine Prod.ext rfl ?_
    funext j
    cases j with
    | ofNat k => cases k <;> rfl
    | negSucc k => rfl
  have h : Go machine 3 a (R 11 [true,false] []) := rfl
  rw [←e,shift (go h)]
  exact rightRay (b:=false) rfl (by decide) (by decide) _

theorem nearOne : ¬Live (single 1) := by
  have h : Go machine 8 (singleTape 1 []) (R 5 [true,true,true,false,true,false,false] []) := rfl
  rw [←singleCoords (by decide : 1≤1),shift (go h)]
  exact rightRay (b:=true) rfl (by decide) (by decide) _

theorem nearSmall (low : r<7) : ¬Live (single r) := by
  rcases r with _|_|r
  · exact nearZero
  · exact nearOne
  by_cases hp : (r+2).Prime
  · exact startsPrime hp
  have other : (r+2-1).Prime := by
    have e : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl <;> first | decide | exact (hp (by decide)).elim
  rw [←singleCoords (by omega : 1≤r+2),shift (go (singleFirst (by omega) hp []))]
  exact rightZero other

theorem liveIff : Live (single r) ↔ Eligible r := by
  by_cases h : 7≤r
  · exact largeIff h
  exact iff_of_false (nearSmall (by omega)) (fun e => h e.1)

theorem entersO : Enters (single r) ↔ Eligible r := by
  refine ⟨fun h => liveIff.mp h.live,?_⟩
  rintro ⟨h,e,a,c⟩
  exact ⟨r-1-3,3,by omega,by decide,by omega,_,singleBoot h e a c⟩

def fromD (r : ℕ) : X := (3,fun i => decide (i= -(r:ℤ)))

theorem translate (pos : 0<r) : run machine (fromD r) 1=some (single (r+1)) := by
  have h : (fromD r).2 0=false := by simp [fromD];omega
  change step machine (fromD r)=_
  simp only [step,h,Bool.false_eq_true,ite_false]
  change some ((14,fun i : ℤ => if i+1=0 then false else (fromD r).2 (i+1)) : X)=_
  apply congrArg some
  refine Prod.ext rfl ?_
  funext j
  simp only [fromD,single]
  split
  · symm;apply decide_eq_false;omega
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem entersD (pos : 0<r) : Enters (fromD r) ↔ Eligible (r+1) := by
  have g : Seen (fromD r) (single (r+1)) := ⟨1,translate pos⟩
  constructor
  · intro h
    exact liveIff.mp ((shift g).mp h.live)
  intro e
  obtain ⟨p,q,hp,hq,ev,path⟩ := entersO.mpr e
  exact ⟨p,q,hp,hq,ev,g.thenDo path⟩

theorem lower (e : Eligible r) : 27≤r := by
  have small : ∀ i : Fin 27, ¬Eligible i.val := by unfold Eligible;decide +kernel
  by_contra! low
  exact small ⟨r,low⟩ e

theorem tightO : Enters (single 27) ∧ ∀ r, Enters (single r) → 27≤r :=
  ⟨entersO.mpr (by unfold Eligible;decide),fun _ h => lower (entersO.mp h)⟩

theorem tightD : Enters (fromD 26) ∧ ∀ r, 0<r → Enters (fromD r) → 26≤r := by
  refine ⟨(entersD (by decide)).mpr (by unfold Eligible;decide),?_⟩
  intro r pos g
  have := lower ((entersD pos).mp g)
  omega

theorem bootD : run machine (fromD 26) 20623=some (view (lane 26 [])) := by
    rw [show 20623=1+20622 from rfl,run_add,translate (by decide : 0<26),Option.bind_some]
    exact boot

end TM17.Next.Cross
#print axioms TM17.Next.Cross.entersO
#print axioms TM17.Next.Cross.entersD
#print axioms TM17.Next.Cross.tightO
#print axioms TM17.Next.Cross.tightD
#print axioms TM17.Next.Cross.bootD
