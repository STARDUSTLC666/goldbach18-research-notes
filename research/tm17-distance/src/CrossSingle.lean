import CrossDouble
/-! Exact arithmetic test for entry to any well-formed even search
with one initial one to the left of O. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace TM17.Next.Cross
open Split (testTime)
variable {x : X} {t n p q r : ℕ} {s : Fin 17} {b : Bool}

theorem blocked (h : ∀ t, ∃ y, run machine x t=some y ∧ y.1≠3 ∧ y.1≠12) : ¬Live x := by
  intro l
  obtain ⟨t,_,z,g,sig⟩ := l 0
  obtain ⟨y,f,a,d⟩ := h t
  rw [g] at f
  obtain rfl := Option.some.inj f
  rcases sig with v|⟨_,_,_,rfl⟩
  · exact a v.1
  exact d rfl

theorem rightRay (v : act machine s false=some (b,true,s))
    (a : s≠3) (d : s≠12) (l : Bits) : ¬Live (view (R s l [])) := by
  apply blocked
  intro t
  have path : Go machine t (R s l []) (R s (rep b t l) []) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have step : Go machine 1 (R s (rep b t l) []) (R s (rep b (t+1) l) []) :=
        Go.stepR v _ []
      exact ih.plus step
  exact ⟨_,iterate_sound path,a,d⟩

theorem leftRay (v : act machine s false=some (b,false,s))
    (a : s≠3) (d : s≠12) (r : Bits) : ¬Live (view (L s [] r)) := by
  apply blocked
  intro t
  have path : Go machine t (L s [] r) (L s [] (rep b t r)) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have step : Go machine 1 (L s [] (rep b t r)) (L s [] (rep b (t+1) r)) :=
        Go.stepL v [] _
      exact ih.plus step
  exact ⟨_,iterate_sound path,a,d⟩

theorem startsPrime (hp : p.Prime) : ¬Live (single p) := by
  rw [←singleCoords (by have := hp.two_le;omega : 1≤p)]
  have path := (singleTrial hp.two_le []).plus (test hp.two_le [false] [false,false]).2
  rw [(test hp.two_le [] []).1.zero.mpr hp] at path
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by have := hp.two_le;omega⟩
  let y := [true,false,true,true,true,false]
  have f : Go machine 6 (gate (k+2) 0 [false] [false,false])
      (L 6 (one k [false,false]) y) := rfl
  have h := Go.sweepL (show act machine 6 true=some (false,false,6) from rfl)
    k [false,false] y
  have last : Go machine 2 (L 6 [false,false] (zero k y))
      (L 7 [] (false::true::zero k y)) := rfl
  rw [shift (go (((path.plus f).plus h).plus last))]
  exact leftRay (b:=false) rfl (by decide) (by decide) _

theorem primeLeft (h : p.Prime) (q : ℕ) :
    Seen (view (point p q [] []))
      (view (gate p 0 [false] (one (q+1) [false,false]))) := by
  have path := left h.two_le q [false] []
  rw [(test h.two_le [] []).1.zero.mpr h] at path
  have pos : 0<testTime p := by
    unfold testTime
    cases p-2 <;> simp only [Split.trialCost,Split.passCost] <;> omega
  exact go (cancel (first _ _ _ _) pos path)

theorem rightZero (h : p.Prime) : ¬Live (view (point p 0 [] [])) := by
  have g : Go machine 6 (gate p 0 [false] (one 1 [false,false]))
      (R 11 (false::false::true::false::one (p+1) [false,false]) []) := rfl
  rw [shift ((primeLeft h 0).thenDo (go g))]
  exact rightRay (b:=false) rfl (by decide) (by decide) _

theorem rightOne (h : p.Prime) : ¬Live (view (point p 1 [] [])) := by
  have g : Go machine 7 (gate p 0 [false] (one 2 [false,false]))
      (R 5 (true::true::false::true::false::one (p+1) [false,false]) []) := rfl
  rw [shift ((primeLeft h 1).thenDo (go g))]
  exact rightRay (b:=true) rfl (by decide) (by decide) _

theorem oddStuck (big : 6≤n) (odd : ¬2∣n) (bad : ¬(n-2).Prime) :
    ¬Live (view (lane n [])) := by
  have none : ¬Remaining (n-3) 3 := by
    rintro ⟨a,b,ap,bp,e,hb⟩
    have := ap.two_le
    by_cases oa : 2∣a
    · have z : a=2 := by
        by_contra ne
        exact evenComposite (by omega) oa ap
      apply bad;rw [show n-2=b by omega];exact bp
    exact evenComposite (by omega) (by omega) bp
  obtain ⟨t,g⟩ := exhausted (by omega : 2≤n-3) (by decide : 3≤3) none
  rw [show n-3+3=n by omega] at g
  unfold lane
  rw [shift (go (g []))]
  exact oddEnd odd

def Eligible (r : ℕ) :=
  7≤r ∧ 2∣r-1 ∧ ¬r.Prime ∧ ¬(r-2).Prime

theorem largeIff (h : 7≤r) : Live (single r) ↔ Eligible r := by
  refine ⟨fun l => ?_,?_⟩
  · have a : ¬r.Prime := fun hp => startsPrime hp l
    have g := singleFirst (by omega) a []
    rw [←singleCoords (by omega : 1≤r),shift (go g)] at l
    have b : ¬(r-1).Prime := fun hp => rightZero hp l
    have f := leftComposite (by omega) b 0 [] []
    rw [show r-1-1=r-2 by omega] at f
    rw [shift (go f)] at l
    have c : ¬(r-2).Prime := fun hp => rightOne hp l
    have k := leftComposite (by omega) c 1 [] []
    rw [shift (go k)] at l
    refine ⟨h,?_,a,c⟩
    by_contra odd
    have d : ¬(r-2-1).Prime := fun hp => rightTwo hp l
    have last := leftComposite (by omega) d 2 [] []
    rw [shift (go last),show r-2-1-1=r-1-3 by omega] at l
    exact oddStuck (by omega) odd d l
  rintro ⟨_,ev,a,c⟩
  rw [shift (show Seen _ _ from ⟨_,singleBoot h ev a c⟩)]
  exact line (by omega) ev

end TM17.Next.Cross
#print axioms TM17.Next.Cross.largeIff
