import MergeGeometry
/-! A finite path can be transplanted to an input with a different unseen
right tail. The budget keeps the final absolute head coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace SesameDown.Window
open Speed
variable {k : ℕ} {M : Machine k} {x y : Config k} {n : ℕ}

def splice (y z : Config k) (b h : ℤ) : Config k :=
  (y.1,fun i => if i+h ≤ b then y.2 i else z.2 (i+h))

structure Span (M : Machine k) (x : Config k) (n : ℕ) (y : Config k) (b h : ℤ) : Prop where
  nonneg : 0 ≤ b
  endpoint : h ≤ b
  cost : 2*b ≤ (n:ℤ)+h
  untouched : ∀ i : ℤ, b < i+h → y.2 i = x.2 (i+h)
  tight : (n:ℤ)+h = 2*b →
    (h < 0 → y.2 0 = x.2 h) ∧
    (h = 0 → 0 < n → ∃ s, act M x.1 (x.2 0) = some (y.2 0,true,s))
  copy : ∀ z : Config k, z.1 = x.1 → (∀ i : ℤ, i ≤ b → z.2 i = x.2 i) →
    run M z n = some (splice y z b h)

private lemma rise {w d : Bool} {s : Fin k}
    (e : act M x.1 (x.2 0)=some (w,d,s)) (g : run M (push x w d s) n = some y) :
    run M x (n+1) = some y := by
  rw [Nat.add_comm,run_add]
  change (step M x).bind _ = _
  change ((act M x.1 (x.2 0)).map fun m => push x m.1 m.2.1 m.2.2).bind _ = _
  rw [e]
  exact g

private lemma lift {w d : Bool} {s : Fin k} {b h : ℤ}
    (e : act M x.1 (x.2 0)=some (w,d,s)) (g : run M (push x w d s) n = some y)
    (a : Span M (push x w d s) n y b h) :
    let v : ℤ := if d then 1 else -1
    Span M x (n+1) y (max 0 (b+v)) (h+v) := by
  let v : ℤ := if d then 1 else -1
  have dirs : (d=true ∧ v=1) ∨ (d=false ∧ v= -1) := by cases d <;> simp [v]
  have u := a.nonneg
  have t := a.cost
  have r := a.endpoint
  refine ⟨by omega,by omega,by omega,?_,?_,?_⟩
  · intro i hi
    rw [a.untouched i (by omega)]
    change (if i+h+v=0 then w else x.2 (i+h+v)) = x.2 (i+(h+v))
    rw [ite_eq_right (show i+h+v≠0 by omega),add_assoc]
  · intro eq
    have q : (n:ℤ)+h=2*b := by omega
    constructor
    · intro neg
      have first : y.2 0 = (push x w d s).2 h := by
        by_cases z : h<0
        · exact (a.tight q).1 z
        have hn : n=0 := by omega
        have hh : h=0 := by omega
        subst n h
        rw [← Option.some.inj (show some (push x w d s)=_ from g)]
      rw [first]
      exact ite_eq_right neg.ne
    intro zero _
    have dr : d=true := by rcases dirs with h|h;exact h.1;omega
    have hh : h<0 := by omega
    have val := (a.tight q).1 hh
    change y.2 0 = (if h+v=0 then w else x.2 (h+v)) at val
    rw [ite_eq_left zero] at val
    exact ⟨s,by rw [val,←dr];exact e⟩
  intro z state agree
  apply rise (w:=w) (d:=d) (s:=s)
  · rw [state,agree 0 (by omega)]
    exact e
  have sub : ∀ i : ℤ, i ≤ b → (push z w d s).2 i = (push x w d s).2 i := by
    intro i hi
    change (if i+v=0 then w else z.2 (i+v)) = (if i+v=0 then w else x.2 (i+v))
    rw [agree (i+v) (by omega)]
  rw [a.copy (push z w d s) rfl sub]
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  change (if i+h ≤ b then y.2 i else if i+h+v=0 then w else z.2 (i+h+v)) =
    (if i+(h+v) ≤ max 0 (b+v) then y.2 i else z.2 (i+(h+v)))
  rw [←add_assoc]
  by_cases hb : i+h ≤ b
  · rw [ite_eq_left hb,ite_eq_left (show i+h+v ≤ max 0 (b+v) by omega)]
  rw [ite_eq_right hb]
  by_cases hz : i+h+v=0
  · have val := a.untouched i (by omega)
    change y.2 i = (if i+h+v=0 then w else x.2 (i+h+v)) at val
    rw [ite_eq_left hz] at val
    rw [ite_eq_left hz,ite_eq_left (show i+h+v ≤ max 0 (b+v) by omega),val]
  rw [ite_eq_right hz,ite_eq_right (show ¬i+h+v ≤ max 0 (b+v) by omega)]

theorem window (g : run M x n = some y) : ∃ b h : ℤ, Span M x n y b h := by
  induction n generalizing x with
  | zero =>
    have eq := Option.some.inj (show some x=some y from g)
    subst y
    refine ⟨0,0,le_rfl,le_rfl,by omega,by simp,by simp,?_⟩
    intro z st a
    change some z = some _
    apply congrArg some
    apply Prod.ext
    · exact st
    funext i
    simp only [splice,add_zero]
    split
    · exact a i (by omega)
    rfl
  | succ n ih =>
    obtain ⟨w,d,s,e,r⟩ := advance g
    obtain ⟨b,h,a⟩ := ih r
    exact ⟨_,_,lift e r a⟩

end SesameDown.Window
#print axioms SesameDown.Window.window
