import SeedLimit60
/-! Every right boundary must be visited, even when measured from
an arbitrary intermediate configuration. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Seed60
open Twin33 Seed54 Cross49 Rise56 Seed59 Unit50
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}


variable {r b : ℤ} {u' : Config k}

def Mobile (M : Machine k) (x : Config k) : Prop :=
  ∀ r : ℤ, 0 ≤ r → ∃ t w, Visit M x r t w

lemma Agree.read (h : Agree x y r) (pos : 0 < r) : Twin33.read M x=Twin33.read M y := by
  unfold Twin33.read
  rw [h.1,h.2 0 pos]

lemma Agree.after (h : Agree x y r) (w d : Bool) (s : Fin k) :
    Agree (move x w (dir d) s) (move y w (dir d) s) (r-dir d) := by
  refine ⟨rfl,?_⟩
  intro j hj
  simp only [move,h.2 _ (show j+dir d < r by omega)]

lemma Live.tail {w d : Bool} {s : Fin k} (l : Live M x)
    (e : Twin33.read M x=some (w,d,s)) : Live M (move x w (dir d) s) := by
  intro i
  obtain ⟨z,g⟩ := l (1+i)
  rw [run_add] at g
  change (step M x).bind _ = _ at g
  unfold step at g
  unfold Twin33.read act at e
  dsimp only at g
  rw [e] at g
  exact ⟨_,g⟩

theorem must_visit (l : Live M x) (h : Agree x y r) (bound : 0 ≤ r)
    (f : run M y n=some u') (stop : step M u'=none) : ∃ t w, Visit M x r t w := by
  induction n generalizing x y r with
  | zero =>
    cases Option.some.inj f
    rcases eq_or_lt_of_le bound with e|pos
    · subst r;exact ⟨_,_,.atCell _⟩
    obtain ⟨_,g⟩ := l 1
    have missing : Twin33.read M u'=none := Option.map_eq_none_iff.mp stop
    have dead : step M x=none := Option.map_eq_none_iff.mpr ((h.read pos).trans missing)
    change step M x=some _ at g
    rw [dead] at g
    contradiction
  | succ n ih =>
    rcases eq_or_lt_of_le bound with e|pos
    · subst r;exact ⟨_,_,.atCell _⟩
    obtain ⟨v,d,s,e,u⟩ := Twin33.peel f
    have w := (h.read (M:=M) pos).trans e
    have := dir_bound d
    obtain ⟨t,z,j⟩ := ih (l.tail w) (h.after v d s) (by omega) u
    exact ⟨t+1,z,.before pos w j⟩

lemma earlier (g : Visit M x r n y) (lo : 0 ≤ b) (hi : b ≤ r) :
    ∃ t w, Visit M x b t w := by
  induction g generalizing b with
  | atCell => rw [show b=0 by omega];exact ⟨_,_,.atCell _⟩
  | @before x y r v d s t pos e g ih =>
    rcases eq_or_lt_of_le lo with eq|l
    · subst b;exact ⟨_,_,.atCell _⟩
    have := dir_bound d
    obtain ⟨_,_,u⟩ := ih (b:=b-dir d) (by omega) (by omega)
    exact ⟨_,_,.before l e u⟩

lemma Mobile.tail {w d : Bool} {s : Fin k} (l : Mobile M x)
    (e : Twin33.read M x=some (w,d,s)) : Mobile M (move x w (dir d) s) := by
  intro r hr
  obtain ⟨n,z,g⟩ := l (r+2) (by omega)
  generalize eq : r+2=B at g
  cases g with
  | atCell => omega
  | before _ e' g =>
    cases e.symm.trans e'
    exact earlier g hr (by have := dir_bound d;omega)

theorem Mobile.future (l : Mobile M x) (g : run M x n=some y) : Mobile M y := by
  induction n generalizing x with
  | zero => cases Option.some.inj g;exact l
  | succ n ih =>
    obtain ⟨_,_,_,e,f⟩ := Twin33.peel g
    exact ih (l.tail e) f

theorem escape (v : Valid M o z) (s : Source o x) (g : run M x n=some y) :
    Mobile M y := by
  have m : Mobile M x := by
    intro r h
    obtain ⟨_,a,_,_,f,t⟩ := shadow v s r
    exact must_visit (live v s) a h f t
  exact m.future g

end Goldbach18.Seed60
#print axioms Goldbach18.Seed60.must_visit
#print axioms Goldbach18.Seed60.escape
