import CoreTrap16

/-!
# The two extra states of a direct right trial

We use the twenty equations of the accepted 17-state construction.
Suppose C=M and the free K exit goes right into D. D on the prime
delimiter places the marker w and moves right into X. A unary digit u
at X is copied in the trial encoding and handed off to B.

For a new row to read a cell strictly to the left of the newly written
marker, starting at X on a blank suffix, D and X must be two different
states outside the entire core. No assumption on the time to return.
-/
set_option autoImplicit false
namespace TM16.Pivot
open ZeroStart TM16.CoreSize
variable {σ : Type} {P : Rules σ} {q : Labels σ} {c : Code} {d x : σ}

structure Direct (P : Rules σ) (q : Labels σ) (c : Code) (d x : σ) : Prop where
  core : Core P q c
  fold : q.entry = q.m
  dispatch : ∃ bit, P q.k (!c.v) = some (bit,true,d)
  start : P d (!c.u) = some (c.w,true,x)
  digit : P x c.u = some (!c.w,true,q.b)

/-- The head ends strictly left of the marker at coordinate −1 after n
defined commands. The integer argument tracks the absolute head position. -/
def passed (P : Rules σ) : Nat → Int → Zipper σ → Prop
  | 0, h, _ => h < -1
  | n+1, h, z => ∃ w dir s, P z.state (front z.fore) = some (w,dir,s) ∧
      passed P n (h + if dir then 1 else -1) (swing z.back z.fore (w,dir,s))

def turns (P : Rules σ) (w : Bool) (x : σ) :=
  ∃ n l, passed P n 0 ⟨x,w::l,[]⟩

theorem after {n : Nat} {i : Int} {l r : Bits} {w dir : Bool} {s t : σ}
    (e : P s (front r) = some (w,dir,t)) (h : passed P (n+1) i ⟨s,l,r⟩) :
    passed P n (i + if dir then 1 else -1) (swing l r (w,dir,t)) := by
  obtain ⟨b,j,k,f,g⟩ := h
  rw [e] at f
  cases Option.some.inj f
  exact g

theorem escapes {s : σ} {w : Bool} (e : P s false = some (w,true,s))
    (n : Nat) (l : Bits) (i : Int) (hi : 0 ≤ i) :
    ¬passed P n i ⟨s,l,[]⟩ := by
  induction n generalizing l i with
  | zero => simp only [passed]; omega
  | succ n ih =>
    intro h
    exact ih (w::l) (i+1) (by omega) (after (dir := true) (w := w) (t := s) e h)

theorem bTrap (h : Direct P q c d x) (u : c.u = true) (l : Bits)
    (n : Nat) (r : Bits) (zero : front r = false) :
    ¬passed P n 0 ⟨q.b,c.w::l,r⟩ := by
  have a := h.core.beginTrial
  rw [u,h.fold] at a
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    intro hit
    cases n with
    | zero => exact (by decide : ¬ (0 : Int) < -1) hit
    | succ n =>
      have z : P q.b (front r) = some (false,false,q.m) := by rw [zero]; exact a
      have move : passed P n (-1) ⟨q.m,l,c.w::false::r.tail⟩ := after z hit
      cases n with
      | zero => exact (by decide : ¬ (-1 : Int) < -1) move
      | succ n =>
        exact ih n (by omega) (false::r.tail) rfl (after (dir := true) (w := c.w) (t := q.b) h.core.wrap move)

theorem unary (h : Direct P q c d x) (turn : turns P c.w x) : c.u = true := by
  obtain ⟨n,l,hit⟩ := turn
  cases hu : c.u
  · have b := h.core.erase
    have a := h.digit
    rw [hu] at b a
    cases n with
    | zero => exact False.elim ((by decide : ¬ (0 : Int) < -1) hit)
    | succ n =>
      exact False.elim (escapes b n ((!c.w)::c.w::l) 1 (by decide) (after (dir := true) (w := !c.w) (t := q.b) a hit))
  · rfl

theorem live (turn : turns P c.w x) : P x false ≠ none := by
  obtain ⟨n,l,hit⟩ := turn
  cases n with
  | zero => exact False.elim ((by decide : ¬ (0 : Int) < -1) hit)
  | succ n =>
    obtain ⟨b,j,k,f,_⟩ := hit
    exact (show P x false = some (b,j,k) from f) ▸ Option.some_ne_none _

theorem different (h : Direct P q c d x) (turn : turns P c.w x) : d ≠ x := by
  have hu := unary h turn
  have f := h.start
  intro eq
  rw [hu,eq] at f
  obtain ⟨n,l,hit⟩ := turn
  exact escapes f n _ _ le_rfl hit

theorem notB (h : Direct P q c d x) : d ≠ q.b := by
  have f := h.start
  intro eq
  rw [eq,h.core.beginTrial] at f
  simp at f

theorem onlyB (h : Core P q c) (s : Gate) (eq : port q s = q.b) : s = .b := by
  cases s
  · have h1 := aliases h 0 1 eq; simp [partner] at h1
  · rfl
  · have h1 := aliases h 2 1 eq; simp [partner] at h1
  · have h1 := aliases h 3 1 eq; simp [partner] at h1
  · have h1 := aliases h 4 1 eq; simp [partner] at h1
  · have h1 := aliases h 5 1 eq; simp [partner] at h1
  · have h1 := aliases h 6 1 eq; simp [partner] at h1
  · have h1 := aliases h 7 1 eq; simp [partner] at h1
  · have h1 := aliases h 8 1 eq; simp [partner] at h1
  · have h1 := aliases h 9 1 eq; simp [partner] at h1
  · have h1 := aliases h 10 1 eq; simp [partner] at h1

theorem toB (s : Gate) (e : spec c s c.u = some (!c.w,true,.b)) :
    s = .b ∨ s = .n ∧ c.u = !c.v := by
  cases s <;> simp [spec] at e ⊢
  case n => cases hu : c.u <;> cases hv : c.v <;> simp_all
  all_goals split at e <;> simp_all

def external (q : Labels σ) (s : σ) := ∀ tag0, s ≠ port q tag0

theorem xOut (h : Direct P q c d x) (turn : turns P c.w x) : external q x := by
  have hu := unary h turn
  have f := h.digit
  intro s eq
  rw [eq] at f
  have ff := forced h.core s c.u
  cases e : spec c s c.u with
  | none =>
    rcases openCells _ _ e with ⟨rfl,he⟩ | ⟨rfl,he⟩
    · change P q.entry c.u = _ at f
      rw [h.fold,he,h.core.wrap] at f
      simp at f
    · obtain ⟨v,hv⟩ := h.dispatch
      change P q.k c.u = _ at f
      rw [he,hv] at f
      exact notB h (congrArg (fun z => z.2.2) (Option.some.inj f))
  | some a =>
    obtain ⟨b,j,tag⟩ := a
    simp only [e,conforms] at ff
    obtain ⟨rfl,rfl,hk⟩ : b = !c.w ∧ j = true ∧ port q tag = q.b := by
      simpa using ff.symm.trans f
    rw [onlyB h.core tag hk] at e
    obtain ⟨n,l,hit⟩ := turn
    rcases toB _ e with rfl | ⟨rfl,he⟩
    · rw [eq] at hit
      exact bTrap h hu l n [] rfl hit
    · have hv : c.v = false := by cases hv : c.v <;> simp_all
      have clear := h.core.clear
      rw [hv] at clear
      rw [eq] at hit
      exact escapes clear n _ _ le_rfl hit

/-- Every command from the core returns to the core or enters D. -/
theorem edge (h : Direct P q c d x) (s : Gate) (t : Bool) :
    ∃ w j y, P (port q s) t = some (w,j,y) ∧ (y = d ∨ ∃ tag0, y = port q tag0) := by
  have ff := forced h.core s t
  cases e : spec c s t with
  | some a => exact ⟨a.1,a.2.1,_,by simpa [e,conforms] using ff,.inr ⟨a.2.2,rfl⟩⟩
  | none =>
    rcases openCells _ _ e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨c.w,true,q.b,by change P q.entry c.w = _;rw [h.fold,h.core.wrap],.inr ⟨.b,rfl⟩⟩
    · obtain ⟨v,hv⟩ := h.dispatch
      exact ⟨v,true,d,hv,.inl rfl⟩

theorem outside (h : Direct P q c d x) {s t : σ} {z b j : Bool}
    (act : P s z = some (b,j,t)) (a : external q t) (ne : d ≠ t) : external q s := by
  intro tag0 eq
  obtain ⟨v,u,y,hv,hy⟩ := edge h tag0 z
  rw [eq,hv] at act
  have ht : y = t := congrArg (fun z => z.2.2) (Option.some.inj act)
  subst y
  rcases hy with e | ⟨tag,e⟩
  · exact ne e.symm
  · exact a tag e

theorem dOut (h : Direct P q c d x) (turn : turns P c.w x) : external q d :=
  outside h h.start (xOut h turn) (different h turn)

end TM16.Pivot
#print axioms TM16.Pivot.unary
#print axioms TM16.Pivot.different
#print axioms TM16.Pivot.xOut
#print axioms TM16.Pivot.dOut
