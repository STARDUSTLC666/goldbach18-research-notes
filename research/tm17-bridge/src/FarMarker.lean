import Tape68
/-! Moving a remote, leftmost mark in a relative tape.
A transition between two marked configurations in fewer steps than the
sum of the distances cannot have used the remote mark. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.Far
variable {k : ℕ} {M : Machine k} {x y : Config k} {a b t : ℕ}

def Clear (x : Config k) (a : ℕ) : Prop :=
  ∀ i : ℤ, i < -(a:ℤ) → x.2 i=false

structure Edge (x : Config k) (a : ℕ) : Prop where
  clear : Clear x a
  mark : x.2 (-(a:ℤ))=true

def elongate (x : Config k) (a n : ℕ) : Config k :=
  (x.1,fun i => if -(a:ℤ)<i then x.2 i else decide (i= -((a+n:ℕ):ℤ)))

def advance (x : Config k) (m : Move k) : Config k :=
  (m.2.2, fun i =>
    let j := i + (if m.2.1 then (1:ℤ) else -1)
    if j=0 then m.1 else x.2 j)

theorem expose (M : Machine k) (x : Config k) :
    step M x=(act M x.1 (x.2 0)).map (advance x) := rfl

theorem bound (h : run M x t=some y) (z : Clear x a) : Clear y (a+t) := by
  induction t generalizing y with
  | zero => rw [←Option.some.inj h];exact z
  | succ t ih =>
    change (run M x t).bind (step M)=some y at h
    obtain ⟨u,h1,h2⟩ := Option.bind_eq_some_iff.mp h
    rw [expose] at h2
    obtain ⟨⟨bit,dir,s⟩,_,rfl⟩ := Option.map_eq_some_iff.mp h2
    intro i hi
    cases dir <;> simp only [advance,Bool.false_eq_true,ite_true,ite_false] <;>
      rw [ite_eq_right (by omega)] <;> apply ih h1 <;> omega

def adjust (a : ℕ) (d : Bool) := if d then a+1 else a-1

theorem nextEdge (z : Edge x a) (pos : 0<a) (m : Move k) :
    Edge (advance x m) (adjust a m.2.1) := by
  rcases m with ⟨bit,dir,s⟩
  constructor
  · intro i hi
    cases dir <;> simp only [advance,adjust,Bool.false_eq_true,ite_false,ite_true] at * <;>
      rw [ite_eq_right (by omega)] <;> apply z.clear <;> omega
  · cases dir <;> simp only [advance,adjust,Bool.false_eq_true,ite_false,ite_true] <;>
      rw [ite_eq_right (by omega)]
    · rw [show -((a-1:ℕ):ℤ)+ -1= -(a:ℤ) by omega];exact z.mark
    · rw [show -((a+1:ℕ):ℤ)+1= -(a:ℤ) by omega];exact z.mark

theorem commute (x : Config k) (pos : 0<a) (m : Move k) (n : ℕ) :
    advance (elongate x a n) m=elongate (advance x m) (adjust a m.2.1) n := by
  apply Prod.ext
  · rfl
  funext i
  rcases m with ⟨bit,dir,s⟩
  cases dir <;> simp only [elongate,advance,adjust,Bool.false_eq_true,ite_false,ite_true] <;>
    split_ifs <;> try omega
  all_goals first | rfl | (rw [decide_eq_decide];omega)

/-- The distance-to-marker threshold depends on both endpoints. -/
theorem stretch (h : run M x t=some y) (start : Edge x a) (finish : Edge y b)
    (short : t<a+b) (n : ℕ) :
    run M (elongate x a n) t=some (elongate y b n) := by
  induction t generalizing a x with
  | zero =>
    have e : x=y := Option.some.inj h
    subst x
    have ab : a=b := by
      rcases lt_trichotomy a b with lt|eq|lt
      · have r := start.clear (-(b:ℤ)) (by omega)
        rw [finish.mark] at r;contradiction
      · exact eq
      · have r := finish.clear (-(a:ℤ)) (by omega)
        rw [start.mark] at r;contradiction
    rw [ab];rfl
  | succ t ih =>
    have pos : 0<a := by
      by_contra! hz
      have r := bound h start.clear (-(b:ℤ)) (by omega)
      rw [finish.mark] at r;contradiction
    rw [Nat.add_comm t 1,run_add] at h ⊢
    change (step M x).bind _ = _ at h
    change (step M (elongate x a n)).bind _ = _
    rw [expose] at h ⊢
    have read : (elongate x a n).2 0=x.2 0 := ite_eq_left (by omega)
    rw [read,show (elongate x a n).1=x.1 from rfl]
    cases hm : act M x.1 (x.2 0) with
    | none => rw [hm] at h;contradiction
    | some m =>
      rw [hm] at h
      change run M (advance (elongate x a n) m) t=_
      rw [commute x pos m n]
      exact ih (a:=adjust a m.2.1) h (nextEdge start pos m) (by unfold adjust;split <;> omega)

end TM17.Far
#print axioms TM17.Far.stretch
