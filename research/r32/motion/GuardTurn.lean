import Guard
/-! Strengthen the timed paths to exclude all interior pair markers. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace New18.Guard
open Control
open Tick (blockCost key turn)
lemma into {s t : State} {a b : Bool} (h : action s a = (b,true,t)) (l r : Tape) :
    At (R s l (a::r)) (R t (b::l) r) 1 := by
  rw [←rstep h]
  exact ⟨rfl,by intros; omega⟩

lemma back {s t : State} {a b : Bool} (h : action s a = (b,false,t)) (l r : Tape) :
    At (L s (a::l) r) (L t l (b::r)) 1 := by
  rw [←lstep h]
  exact ⟨rfl,by intros; omega⟩

lemma west (s : State) (h : action s true = (true,false,s)) (n : ℕ) (l r : Tape) :
    At (L s (w n ++ l) r) (L s l (w n ++ r)) n := by
  have no : s ≠ .O := by rintro rfl;cases h
  induction n generalizing r with
  | zero => exact ⟨rfl,by intros;omega⟩
  | succ n ih =>
    conv => arg 3; rw [Nat.add_comm n 1]
    refine join (back h (w n ++ l) r) ?_ (.inl no)
    rw [←wback]
    exact ih _

lemma east (s : State) (h : action s true = (true,true,s)) (n : ℕ) (l r : Tape) :
    At (R s l (w n ++ r)) (R s (w n ++ l) r) n := by
  have no : s ≠ .O := by rintro rfl;cases h
  induction n generalizing l with
  | zero => exact ⟨rfl,by intros;omega⟩
  | succ n ih =>
    conv => arg 3; rw [Nat.add_comm n 1]
    refine join (into h l (w n ++ r)) ?_ (.inl no)
    rw [←wback]
    exact ih _

/-- A composite block returns to D one cell to the left of its leading zero. -/
lemma rewind (l r : Tape) (k b : ℕ) :
    At (finish l r k (b+1)) (L .D l (false::(w (k+b+1) ++ false::r))) (k+2) := by
  rw [show k+2=1+(k+1) by omega]
  refine join (back (s:=.D) (a:=true) (b:=true) (t:=.Q) rfl
    (w k ++ false::l) (w b ++ false::r)) ?_ (.inl (by intro e;cases e))
  refine join (west .Q rfl k (false::l) (true::(w b ++ false::r))) ?_ (.inl (by intro e;cases e))
  rw [wback,ones,show k+1+b=k+b+1 by omega]
  exact back (s:=.Q) (a:=false) (b:=false) (t:=.D) rfl _ _

/-- A prime first block sends control directly to the second block. -/
lemma second (p q : ℕ) :
    At (finish [false] (rtape q) (p+1) 0) (entry (ltape p) (z 2) q) 1 := by
  exact into (s:=.D) (a:=false) (b:=false) (t:=.O) rfl (ltape p) (rtape q)

/-- Even when only the right block is composite, control rewinds both. -/
lemma rewind_right (p k b : ℕ) :
    At (finish (ltape p) (z 2) k (b+1))
      (L .D [false] (false::(w (p+1) ++ false::rtape (k+b)))) (k+2+(p+2)) := by
  refine join (rewind (ltape p) (z 2) k b) ?_ (.inl (by intro e;cases e))
  exact rewind [false] (rtape (k+b)) p 0

/-- The E/J pair removes the temporary mark and returns to the leftmost O. -/
lemma closePair (p q : ℕ) :
    At (L .E [false] (true::(w (p+1) ++ false::rtape q))) (pair p q) 2 := by
  change At _ _ (1+1)
  refine join (into (s:=.E) (a:=false) (b:=false) (t:=.J) rfl []
    (true::(w (p+1) ++ false::rtape q))) ?_ (.inl (by intro e;cases e))
  rw [←at_pair]
  exact into (s:=.J) (a:=true) (b:=false) (t:=.O) rfl [false] _

lemma descend (p q : ℕ) :
    At (L .D [false] (false::(w (p+1+1) ++ false::rtape q))) (pair p (q+1)) (2*p+12) := by
  rw [show 2*p+12=1+(1+(p+1+1+(1+(1+(p+1+(1+(1+(1+2)))))))) by omega]
  refine join (into (s:=.D) (a:=false) (b:=false) (t:=.O) rfl []
    (false::(w (p+1+1) ++ false::rtape q))) ?_ (.inr (.inl rfl))
  refine join (into (s:=.O) (a:=false) (b:=false) (t:=.C) rfl [false]
    (w (p+1+1) ++ false::rtape q)) ?_ (.inl (by intro e;cases e))
  refine join (east .C rfl (p+1+1) (z 2) (false::rtape q)) ?_ (.inl (by intro e;cases e))
  refine join (back (s:=.C) (a:=false) (b:=true) (t:=.P) rfl (ltape (p+1)) (rtape q)) ?_ (.inl (by intro e;cases e))
  refine join (back (s:=.P) (a:=true) (b:=false) (t:=.R) rfl (ltape p) (true::rtape q)) ?_ (.inl (by intro e;cases e))
  refine join (west .R rfl (p+1) (z 2) (false::rtape (q+1))) ?_ (.inl (by intro e;cases e))
  refine join (into (s:=.R) (a:=false) (b:=true) (t:=.E) rfl [false]
    (w (p+1) ++ false::rtape (q+1))) ?_ (.inl (by intro e;cases e))
  refine join (back (s:=.E) (a:=true) (b:=true) (t:=.E) rfl [true,false]
    (w p ++ false::rtape (q+1))) ?_ (.inl (by intro e;cases e))
  refine join (back (s:=.E) (a:=true) (b:=true) (t:=.E) rfl [false]
    (w (p+1) ++ false::rtape (q+1))) ?_ (.inl (by intro e;cases e))
  exact closePair p (q+1)

/-- Both blocks are prime. P extends the right end by exactly three ones.
R fills the old separator and E/J remove the first one of the joined block. -/
lemma merge (p q : ℕ) :
    At (finish (ltape p) (z 2) (q+1+1) 0) (pair (p+(q+1)) 2) (p+(q+1)+12) := by
  rw [show p+(q+1)+12=1+(1+(1+(1+(1+(1+(q+1+(1+(1+(p+1+1+2))))))))) by omega]
  let l := w (q+1+1) ++ false::ltape p
  refine join (into (s:=.D) (a:=false) (b:=false) (t:=.O) rfl l (z 2)) ?_ (.inr (.inl rfl))
  refine join (into (s:=.O) (a:=false) (b:=false) (t:=.C) rfl (false::l) (z 1)) ?_ (.inl (by intro e;cases e))
  refine join (back (s:=.C) (a:=false) (b:=true) (t:=.P) rfl (false::false::l) []) ?_ (.inl (by intro e;cases e))
  refine join (back (s:=.P) (a:=false) (b:=true) (t:=.P) rfl (false::l) [true]) ?_ (.inl (by intro e;cases e))
  refine join (back (s:=.P) (a:=false) (b:=true) (t:=.P) rfl l [true,true]) ?_ (.inl (by intro e;cases e))
  refine join (back (s:=.P) (a:=true) (b:=false) (t:=.R) rfl
    (w (q+1) ++ false::ltape p) (rtape 2)) ?_ (.inl (by intro e;cases e))
  refine join (west .R rfl (q+1) (false::ltape p) (false::rtape 2)) ?_ (.inl (by intro e;cases e))
  refine join (into (s:=.R) (a:=false) (b:=true) (t:=.E) rfl (ltape p)
    (w (q+1) ++ false::rtape 2)) ?_ (.inl (by intro e;cases e))
  refine join (back (s:=.E) (a:=true) (b:=true) (t:=.E) rfl (true::ltape p)
    (w q ++ false::rtape 2)) ?_ (.inl (by intro e;cases e))
  refine join (west .E rfl (p+1+1) (z 2) (w (q+1) ++ false::rtape 2)) ?_ (.inl (by intro e;cases e))
  rw [ones,show p+1+1+(q+1)=p+(q+1)+1+1 by omega]
  exact closePair _ _

lemma down {p q : ℕ} (h : 2 ≤ p) :
    At (L .D [false] (false::(w (p+1) ++ false::rtape q))) (pair (p-1) (q+1)) (2*p+10) := by
  cases p with
  | zero => omega
  | succ n => rw [show 2*(n+1)+10=2*n+12 by omega];exact descend n q

lemma up {p q : ℕ} (h : 2 ≤ q) :
    At (finish (ltape p) (z 2) (q+1) 0) (pair (p+q) 2) (p+q+12) := by
  cases q with
  | zero => omega
  | succ n => exact merge p n


theorem turn_time {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    At (pair p q) (if p.Prime ∧ q.Prime then pair (p+q) 2 else pair (p-1) (q+1))
      (turn p q) := by
  rw [←at_pair p q]
  have a := block_time [false] (rtape q) p hp
  have b := block_time (ltape p) (z 2) q hq
  unfold turn
  by_cases lp : p.Prime
  · rw [ite_eq_left lp]
    refine join (a.1 lp) ?_ (.inl (by intro e;cases e))
    refine join (second p q) ?_ (second_away p q)
    by_cases rq : q.Prime
    · rw [ite_eq_left rq,ite_eq_left (And.intro lp rq)]
      exact join (b.1 rq) (up hq) (.inl (by intro e;cases e))
    rw [ite_eq_right rq,ite_eq_right (fun f => rq f.2)]
    obtain ⟨c,e,h⟩ := b.2 rq
    refine join h ?_ (.inl (by intro e;cases e))
    refine join (rewind_right p (key q) c) ?_ (.inl (by intro e;cases e))
    rw [e]
    exact down hp
  rw [ite_eq_right lp,ite_eq_right (fun f => lp f.1)]
  obtain ⟨c,e,h⟩ := a.2 lp
  refine join h ?_ (.inl (by intro e;cases e))
  refine join (rewind [false] (rtape q) (key p) c) ?_ (.inl (by intro e;cases e))
  rw [e]
  exact down hp
end New18.Guard
#print axioms New18.Guard.turn_time
