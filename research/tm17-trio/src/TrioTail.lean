import TrioSpec
/-! Completing E1 admits a single mark on every even input n ≥ 6.
This changes the observable to eventual left drift. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Trio

def full : Machine 17 := fun i =>
  if i=4 then ((table i).1,some (true,false,16)) else table i

theorem extendStep {x y : Config 17} (h : step table x=some y) : step full x=some y := by
  by_cases f : x.1=4
  · unfold step full at *
    simp only [f,ite_true] at *
    cases e : x.2 0
    · rw [e] at h
      exact h
    · rw [e] at h
      contradiction
  simp only [step,full,ite_eq_right f] at *
  exact h

theorem extend {x y : Config 17} {t : ℕ} (h : run table x t=some y) :
    run full x t=some y := by
  induction t generalizing y with
  | zero => exact h
  | succ t ih =>
    rw [run_add] at h ⊢
    cases e : run table x t with
    | none => rw [e] at h;contradiction
    | some z =>
      rw [e] at h
      rw [ih e]
      exact extendStep h

def Hwest (x : Config 17) := x.1=7 ∧ ∀ i : ℤ, i≤0 → x.2 i=false
def West (x : Config 17) := ∃ t y, run full x t=some y ∧ Hwest y

theorem runWest {x : Config 17} (f : Hwest x) (k : ℕ) :
    ∃ y, run full x k=some y ∧ Hwest y := by
  induction k with
  | zero => exact ⟨x,rfl,f⟩
  | succ k ih =>
    obtain ⟨⟨s,b⟩,g,eq,w⟩ := ih
    change s=7 at eq
    subst s
    rw [run_add,g]
    change ∃ c, step full (7,b)=some c ∧ _
    change ∀ i : ℤ, i≤0 → b i=false at w
    unfold step
    simp only [w 0 (by omega), Bool.false_eq_true, ite_false]
    refine ⟨_,rfl,rfl,?_⟩
    intro i hi
    change (if i+ -1=0 then true else b (i+ -1))=false
    simp [w (i+ -1) (by omega),show i+ -1≠0 by omega]

theorem sameWest {x y : Config 17} {t : ℕ} (f : run full x t=some y) :
    West x ↔ West y := by
  constructor
  · rintro ⟨u,z,g,h⟩
    obtain ⟨v,k,l⟩ := runWest h t
    refine ⟨u,v,?_,l⟩
    have a : run full x (u+t)=some v := by rw [run_add,g];exact k
    rw [Nat.add_comm,run_add,f] at a
    exact a
  rintro ⟨u,z,g,h⟩
  exact ⟨t+u,z,by rw [run_add,f];exact g,h⟩

theorem exhausted (q : ℕ) : West (pair 1 q) := by
  let x := [false,false,false]
  let y := [false,false]
  have a : Go full 9 (pairZ 1 q [] [])
      (R 1 (true::x) (one (q+2) y)) := rfl
  have b := Go.sweepR (show act full 1 true=some (false,true,1) from rfl) (q+2) (true::x) y
  have c : Go full 2 (R 1 (zero (q+2) (true::x)) y)
      (L 6 (zero (q+1) (true::x)) (true::y)) := rfl
  have d := Go.sweepL (show act full 6 false=some (false,false,6) from rfl) (q+1)
    (true::x) (true::y)
  have e : Go full 1 (L 6 (true::x) (zero (q+1) (true::y)))
      (L 7 x (false::zero (q+1) (true::y))) := rfl
  have f := iterate_sound ((((a.plus b).plus c).plus d).plus e)
  rw [viewPair _ _ (by decide) allZero_nil allZero_nil] at f
  refine ⟨_,_,f,rfl,?_⟩
  intro i hi
  cases i with
  | negSucc j => exact allZero_zero 2 allZero_nil j
  | ofNat j => have : j=0 := by change (j:ℤ)≤0 at hi;omega
               subst j
               rfl

theorem success {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : ¬West (pair p q) := by
  have f := iterate_sound ((leftTest hp q [] []).plus (rightTest p hq [] []))
  rw [viewPair _ _ (by have := hp.two_le;omega) allZero_nil allZero_nil] at f
  rw [sameWest (extend f)]
  rintro ⟨k,y,g,h⟩
  obtain ⟨u,le,b⟩ := grow p (show 1≤q by have := hq.two_le;omega) k
  have a := extend b
  unfold out at a
  obtain ⟨z,e,l⟩ := runWest h (u-k)
  rw [show u=k+(u-k) by omega,run_add,g,Option.bind_some,e] at a
  injection a with eq
  subst z
  exact (show (3 : Fin 17) ≠ 7 by decide) l.1

theorem toward {p : ℕ} (hp : p.Prime) (big : 3≤p) :
    ∃ t, run full (pair p 1) t=some (pair (p-2) 3) := by
  have f := extend (iterate_sound (leftTest hp 1 [] []))
  let y := false::one 2 [false,false]
  have introQ : Go full 6 (mid p 1 [] [])
      (L 15 (one p [false,false,false]) y) := rfl
  have scan := Go.sweepL (show act full 15 true=some (true,false,15) from rfl)
    p [false,false,false] y
  have turn : Go full 1 (L 15 [false,false,false] (one p y))
      (R 9 [false,false,false] (one p y)) := rfl
  have a := advance (show 1≤p-2 by omega) 2 [] []
  rw [show p-2+2=p by omega] at a
  have b := iterate_sound ((introQ.plus scan).plus turn)
  have c := extend (iterate_sound a)
  rw [viewPair _ _ (by omega) allZero_nil allZero_nil] at f c
  exact ⟨testTime p+((6+p+1)+(p-2+3)),by rw [run_add,f,Option.bind_some,run_add,b];exact c⟩
end TM17.Trio
#print axioms TM17.Trio.exhausted
#print axioms TM17.Trio.success
#print axioms TM17.Trio.toward
