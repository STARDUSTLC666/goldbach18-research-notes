import Mathlib.Tactic.IntervalCases
/-! Relabelling-invariant distance from the three signal tables.
Even the targets D0 and M0 of the Pair16 side can be arbitrary.
Credits and the exact numbering are in the accompanying README. -/
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 60000000
namespace R106.Gap
abbrev S := Fin 16
abbrev Map16 := S → S
abbrev Pins := List (S × S)
def quickWord : ℕ := 2534878819532756279011789370065302774444735910941706367876102263589
def pairWord : ℕ := 2745503402888260598897997972377469997277027314175132924264332040496
def get (w : ℕ) (s : S) (b : Bool) := (w >>> (7*(s.val*2+b.toNat)))%128
def dst (w : ℕ) : S := ⟨w%16,Nat.mod_lt _ (by decide)⟩
def qNext (k s : S) (b : Bool) := if s=15 ∧ b=true then k else dst (get quickWord s b)
def pNext (x y s : S) (b : Bool) :=
  if s=3 ∧ b=false then x else if s=12 ∧ b=false then y else dst (get pairWord s b)
def agree (s r : S) (b : Bool) := get quickWord s b / 16 == get pairWord r b / 16
def kept (f : Map16) (k x y s : S) (b : Bool) :=
  agree s (f s) b && (f (qNext k s b) == pNext x y (f s) b)
def fee (z : Bool) : ℕ := if z then 0 else 1
def price (f : Map16) (k x y s : S) :=
  fee (kept f k x y s false)+fee (kept f k x y s true)
def states : List S := List.finRange 16
def dist (f : Map16) (k x y : S) := (states.map (price f k x y)).sum
def Good (f : Map16) (p : Pins) := ∀ i ∈ p, f i.1=i.2
def valid (p : Pins) (s r : S) :=
  p.all fun a => (a.1 == s) == (a.2 == r)
def legal (p : Pins) (s r : S) (b : Bool) :=
  agree s r b &&
    (if (r=3 ∨ r=12) ∧ b=false then true
     else if s=15 ∧ b=true then
       p.all (fun a => !(a.1 == 0 && a.2 == dst (get pairWord r b)))
     else valid ((s,r)::p) (dst (get quickWord s b)) (dst (get pairWord r b)))
def cheap (p : Pins) (s r : S) := fee (legal p s r false) + fee (legal p s r true)
def floorRow (p : Pins) (s : S) :=
  if states.any (fun r => valid p s r && (cheap p s r == 0)) then 0
  else if states.any (fun r => valid p s r && (cheap p s r == 1)) then 1 else 2
def score (p : Pins) := (states.map (floorRow p)).sum

variable {k x y : S} {p : Pins} {f : Map16}

theorem compatible (u : Function.Injective f) (h : Good f p) (s : S) :
    valid p s (f s)=true := by
  rw [valid,List.all_eq_true]
  intro a l
  rw [←h a l,beq_iff_eq]
  simp [u.eq_iff]

theorem possible (u : Function.Injective f) (h : Good f p) (a : k≠0)
    (s : S) (b : Bool) (ok : kept f k x y s b=true) : legal p s (f s) b=true := by
  simp only [kept,Bool.and_eq_true,beq_iff_eq] at ok
  unfold legal
  rw [ok.1,Bool.true_and]
  split
  · rfl
  next skip =>
    have d : pNext x y (f s) b = dst (get pairWord (f s) b) := by
      unfold pNext
      split_ifs <;> tauto
    have target := ok.2.trans d
    split
    next step =>
      rw [qNext,ite_eq_left step] at target
      rw [List.all_eq_true]
      intro j l
      by_contra! fail
      have r : j.1=0 ∧ j.2=dst (get pairWord (f s) b) := by simpa using fail
      apply a
      apply u
      rw [target,←r.2,←h j l,r.1]
    next step =>
      rw [qNext,ite_eq_right step] at target
      rw [←target]
      apply compatible u
      intro j l
      rcases List.mem_cons.mp l with rfl|old
      · rfl
      · exact h _ old

theorem lower (u : Function.Injective f) (h : Good f p) (a : k≠0)
    (s : S) : floorRow p s≤price f k x y s := by
  have good := compatible u h s
  have low (b : Bool) : fee (legal p s (f s) b)≤fee (kept f k x y s b) := by
    cases z : kept f k x y s b
    · unfold fee;split <;> decide
    · rw [possible u h a s b z]
  refine Nat.le_trans ?_ (Nat.add_le_add (low false) (low true))
  change floorRow p s≤cheap p s (f s)
  have q : f s ∈ states := by simp [states]
  unfold floorRow
  split
  · omega
  next bad =>
    have pos : cheap p s (f s)≠0 := by
      intro e
      exact bad (List.any_eq_true.mpr ⟨_,q,by simp [good,e]⟩)
    split
    · omega
    next bad1 =>
      have ne : cheap p s (f s)≠1 := by
        intro e
        exact bad1 (List.any_eq_true.mpr ⟨_,q,by simp [good,e]⟩)
      omega

theorem underestimate (u : Function.Injective f) (h : Good f p) (a : k≠0) :
    score p≤dist f k x y := by
  unfold score dist
  generalize states = l
  induction l with
  | nil => exact le_rfl
  | cons s l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (lower u h a s) ih

def choose : Pins → S
  | [] => 0
  | [(_,r)] => if r=3 ∨ r=12 then 7 else if r=13 then 4 else 1
  | [_,_] => 6
  | [_,_,_] => 2
  | _ => 3

def tree (p : Pins) : ℕ → Bool
  | 0 => decide (4≤score p)
  | n+1 => decide (4≤score p) || states.all (fun r =>
      !(valid p (choose p) r) || tree ((choose p,r)::p) n)

theorem sound (u : Function.Injective f) (h : Good f p) (a : k≠0)
    (n : ℕ) (t : tree p n=true) : 4≤dist f k x y := by
  induction n generalizing p with
  | zero =>
    rw [tree,decide_eq_true_eq] at t
    exact le_trans t (underestimate u h a)
  | succ n ih =>
    rw [tree,Bool.or_eq_true,decide_eq_true_eq] at t
    rcases t with ok|b
    · exact le_trans ok (underestimate u h a)
    have c := List.all_eq_true.mp b (f (choose p)) (by simp [states])
    simp only [compatible u h,Bool.not_true,Bool.false_or] at c
    apply ih _ c
    intro j l
    rcases List.mem_cons.mp l with rfl|old
    · rfl
    · exact h _ old
end R106.Gap
