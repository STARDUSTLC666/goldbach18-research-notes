import PeriodStep
/-! External observer. It reads the state, the scanned cell and the
cell three places to the right. It does not modify the transition table. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Period

def Alarm (x : Config 17) : Prop := x.1=9 ∧ x.2 0=true ∧ x.2 3=true
def Signal (x : Config 17) (t : ℕ) : Prop := ∃ y, run machine x t=some y ∧ Alarm y
def Quiet (x : Config 17) (t : ℕ) := ∀ i<t, ¬Signal x i

variable {x y : Config 17} {i j t : ℕ} {a b d : Tape 17}

theorem compatible (h : step cut x=some y) : step machine x=some y ∧ ¬Alarm x := by
  by_cases hs : x.1=9
  · by_cases hb : x.2 0=true
    · unfold step at h
      rw [hs,hb] at h
      contradiction
    refine ⟨?_,fun w => hb w.2.1⟩
    unfold step at *
    simp only [hs,hb] at h ⊢
    exact h
  have same : machine x.1=cut x.1 := by
    have eq (q : Fin 17) (ne : q≠9) : machine q=cut q := by
      revert ne
      decide +revert
    exact eq _ hs
  exact ⟨by unfold step at *; rw [same];exact h,fun w => hs w.1⟩

theorem safeRun (h : run cut x t=some y) : run machine x t=some y ∧ Quiet x t := by
  induction t generalizing y with
  | zero => exact ⟨h,fun i hi => by omega⟩
  | succ t ih =>
    change (run cut x t).bind (step cut)=some y at h
    cases hz : run cut x t with
    | none => rw [hz] at h;contradiction
    | some z =>
      rw [hz] at h
      obtain ⟨stepOK,safe⟩ := compatible (x:=z) h
      obtain ⟨runOK,quiet⟩ := ih hz
      constructor
      · change (run machine x t).bind (step machine)=some y
        rw [runOK];exact stepOK
      · intro i hi
        by_cases eq : i=t
        · subst i
          rintro ⟨w,hw,a⟩
          rw [runOK] at hw
          cases hw;exact safe a
        exact quiet _ (by omega)

def Good (t : ℕ) (a b : Tape 17) : Prop :=
  run machine (view a) t=some (view b) ∧ Quiet (view a) t

theorem good (h : Go cut t a b) : Good t a b := safeRun (iterate_sound h)

theorem Good.plus (h : Good i a b) (g : Good j b d) : Good (i+j) a d := by
  constructor
  · rw [run_add,h.1]; exact g.1
  intro s hs
  by_cases before : s<i
  · exact h.2 s before
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i≤s)
  unfold Signal
  rw [run_add,h.1]
  exact g.2 k (by omega)

variable {p q n : ℕ}

theorem clearTurn (hp : 3≤p) (l r : Bits) :
    Good (2*p+3) (returnWord p l r) (focus (p-1) l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+3 := ⟨p-3,by omega⟩
  have sweep := good (Go.sweepL (show act cut 9 false=some (false,false,9) from rfl)
    (k+3) (true::l) (true::r))
  let a := L (k:=17) 9 (true::l) (zero (k+3) (true::r))
  let b := R (k:=17) 8 (true::l) (zero (k+3) (true::r))
  have turn : Good 1 a b := by
    refine ⟨iterate_sound (show Go machine 1 a b from rfl),?_⟩
    rintro i hi ⟨z,hz,_,_,yes⟩
    rw [show i=0 by omega] at hz
    change some (view a)=some z at hz
    cases hz
    contradiction
  have nextSteps := good (show Go cut 5 b
      (R 1 (false::true::false::true::l) (zero k (true::r))) from rfl)
  have home := Go.sweepR (show act cut 1 false=some (false,true,1) from rfl)
    k (false::true::false::true::l) (true::r)
  rw [rep_push] at home
  have g := ((sweep.plus turn).plus nextSteps).plus (good home)
  rw [show 2*(k+3)+3=k+3+1+5+k by omega]
  exact g

theorem leftGood (hp : 3≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Good (leftTime p) (point p q l r) (point (p-1) (q+1) l r) :=
  (good (((left none (by omega : 2≤p) q (true::l) r).plus
    (advance none (by omega : 2≤p) bad _ _)).plus
    (guard none p l _))).plus (clearTurn hp _ _)

theorem rightGood (large : 3≤p) (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Good (rightTime p q) (point p q l r) (point (p-1) (q+1) l r) :=
  (good (((right none hp hq (true::l) r).plus (advance none hq bad _ _)).plus
    (single none p q (true::l) _))).plus (clearTurn large _ _)

theorem successGood (hp : p.Prime) (hq : q.Prime) (he : 2 ∣ p+q) (l : Bits) :
    ∃ t, 0<t ∧ ∀ r, Good t (point p q l (more r)) (point (p+q+1) 3 l r) := by
  have paths (r : Bits) :
      ∃ x, 0<x ∧ x≤q ∧ x+1 ∣ p+q+2 ∧
        (∀ d, x+1<d → d≤q+1 → ¬d ∣ p+q+2) ∧
        Good (bothTime p q + transferTime p q x) (point p q l (more r))
          (point (p+q+1) 3 l r) := by
    have h := right none hp hq.two_le (true::l) (more r)
    rw [(test none hq.two_le l r).1.zero.mpr hq] at h
    obtain ⟨x,⟨dv,bd,maximal⟩,g⟩ :=
      bounded none q p (p+q+2) (by omega) (true::l) (false::more r)
    have pos : 0<x := by
      by_contra! low
      exact maximal 2 (by omega) (by have := hq.two_le; omega) (by omega)
    have h1 := (reload none p q l (more r)).plus g
    have h2 := h1.plus (retreat none pos (by omega) _ _)
    have h3 := h2.plus (guard none (p+q+2) l _)
    have h4 := (good h3).plus (clearTurn (by omega : 3≤p+q+2) _ _)
    exact ⟨x,pos,bd,dv,maximal,(good h).plus h4⟩
  obtain ⟨x,_,hx,dx,mx,_⟩ := paths []
  refine ⟨bothTime p q + transferTime p q x,by unfold transferTime;omega,?_⟩
  intro r
  obtain ⟨y,_,hy,dy,my,g⟩ := paths r
  have eq : x=y := by
    by_contra ne
    by_cases gt : x<y
    · exact mx (y+1) (by omega) (by omega) dy
    exact my (x+1) (by omega) (by omega) dx
  rw [eq];exact g

def failTime (q : ℕ) := bothTime 2 q + (q+2-Split.mark q) + 2 + 2

theorem failureSignal (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Signal (view (point 2 q l r)) (failTime q) := by
  have g := ((right liveJ (p:=2) (by decide) hq (true::l) r).plus
    (advance liveJ hq bad _ _)).plus (single liveJ 2 q (true::l) _)
  let z := L (k:=17) 9 (true::true::l) (zero 2 (true::zero (q+2) (true::true::r)))
  have stop : Go machine 2 (returnWord 2 (true::l) (zero (q+2) (true::true::r))) z := rfl
  exact ⟨view z,iterate_sound (g.plus stop),rfl,rfl,rfl⟩

end TM17.Period
#print axioms TM17.Period.leftGood
#print axioms TM17.Period.rightGood
#print axioms TM17.Period.successGood
#print axioms TM17.Period.failureSignal
