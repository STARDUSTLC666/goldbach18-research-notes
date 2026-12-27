import HeadScan
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 16000
namespace New18.Head
open Control Motion

lemma into {s t : State} {a b : Bool} (h : action s a = (b,true,t)) (l r : Tape) :
    Box (R s l (a::r)) (R t (b::l) r) 1 1 0 1 := right (right1 h l r)
lemma back {s t : State} {a b : Bool} (h : action s a = (b,false,t)) (l r : Tape) :
    Box (L s (a::l) r) (L t l (b::r)) 1 (-1) (-1) 0 := left (left1 h l r)
lemma west (s : State) (h : action s true = (true,false,s)) (n : ℕ) (l r : Tape) :
    Box (L s (w n ++ l) r) (L s l (w n ++ r)) n (-(n:ℤ)) (-(n:ℤ)) 0 := left (lefts h n l r)
lemma east (s : State) (h : action s true = (true,true,s)) (n : ℕ) (l r : Tape) :
    Box (R s l (w n ++ r)) (R s (w n ++ l) r) n n 0 n := right (rights h n l r)

/-- A composite block returns to D one cell to the left of its leading zero. -/
lemma rewind (l r : Tape) (k b : ℕ) :
    Box (finish l r k (b+1)) (L .D l (false::(w (k+b+1) ++ false::r))) (k+2) (-k-2:ℤ) (-k-2:ℤ) 0 := by
  rw [show k+2=1+(k+1) by omega]
  apply Trace.pad
  apply Trace.next (back (s:=.D) (a:=true) (b:=true) (t:=.Q) rfl
    (w k ++ false::l) (w b ++ false::r))
  apply Trace.next (west .Q rfl k (false::l) (true::(w b ++ false::r)))
  rw [wback,ones,show k+1+b=k+b+1 by omega]
  exact back (s:=.Q) (a:=false) (b:=false) (t:=.D) rfl _ _
  · omega
  intro i j h1 h2
  repeat' apply And.intro
  all_goals omega

/-- A prime first block sends control directly to the second block. -/
lemma second (p q : ℕ) :
    Box (finish [false] (rtape q) (p+1) 0) (entry (ltape p) (z 2) q) 1 1 0 1 := by
  exact into (s:=.D) (a:=false) (b:=false) (t:=.O) rfl (ltape p) (rtape q)

/-- Even when only the right block is composite, control rewinds both. -/
lemma rewind_right (p k b : ℕ) :
    Box (finish (ltape p) (z 2) k (b+1))
      (L .D [false] (false::(w (p+1) ++ false::rtape (k+b)))) (k+2+(p+2)) (-k-p-4:ℤ) (-k-p-4:ℤ) 0 := by
  apply Trace.pad
  apply Trace.next (rewind (ltape p) (z 2) k b)
  exact rewind [false] (rtape (k+b)) p 0
  · omega
  intro i j h1 h2
  repeat' apply And.intro
  all_goals omega

/-- The E/J pair removes the temporary mark and returns to the leftmost O. -/
lemma closePair (p q : ℕ) :
    Box (L .E [false] (true::(w (p+1) ++ false::rtape q))) (pair p q) 2 2 0 2 := by
  change Box _ _ (1+1) 2 0 2

  apply Trace.pad
  apply Trace.next (into (s:=.E) (a:=false) (b:=false) (t:=.J) rfl []
    (true::(w (p+1) ++ false::rtape q)))
  rw [←at_pair]
  exact into (s:=.J) (a:=true) (b:=false) (t:=.O) rfl [false] _
  · omega
  intro i j h1 h2
  repeat' apply And.intro
  all_goals omega

lemma descend (p q : ℕ) :
    Box (L .D [false] (false::(w (p+1+1) ++ false::rtape q))) (pair p (q+1)) (2*p+12) 2 0 (p+4:ℤ) := by
  rw [show 2*p+12=1+(1+(p+1+1+(1+(1+(p+1+(1+(1+(1+2)))))))) by omega]
  apply Trace.pad
  apply Trace.next (into (s:=.D) (a:=false) (b:=false) (t:=.O) rfl []
    (false::(w (p+1+1) ++ false::rtape q)))
  apply Trace.next (into (s:=.O) (a:=false) (b:=false) (t:=.C) rfl [false]
    (w (p+1+1) ++ false::rtape q))
  apply Trace.next (east .C rfl (p+1+1) (z 2) (false::rtape q))
  apply Trace.next (back (s:=.C) (a:=false) (b:=true) (t:=.P) rfl (ltape (p+1)) (rtape q))
  apply Trace.next (back (s:=.P) (a:=true) (b:=false) (t:=.R) rfl (ltape p) (true::rtape q))
  apply Trace.next (west .R rfl (p+1) (z 2) (false::rtape (q+1)))
  apply Trace.next (into (s:=.R) (a:=false) (b:=true) (t:=.E) rfl [false]
    (w (p+1) ++ false::rtape (q+1)))
  apply Trace.next (back (s:=.E) (a:=true) (b:=true) (t:=.E) rfl [true,false]
    (w p ++ false::rtape (q+1)))
  apply Trace.next (back (s:=.E) (a:=true) (b:=true) (t:=.E) rfl [false]
    (w (p+1) ++ false::rtape (q+1)))
  exact closePair p (q+1)
  · omega
  intro i j h1 h2
  repeat' apply And.intro
  all_goals omega

/-- Both blocks are prime. P extends the right end by exactly three ones.
R fills the old separator and E/J remove the first one of the joined block. -/
lemma merge (p q : ℕ) :
    Box (finish (ltape p) (z 2) (q+1+1) 0) (pair (p+(q+1)) 2) (p+(q+1)+12) (-p-q-3:ℤ) (-p-q-5:ℤ) 2 := by
  rw [show p+(q+1)+12=1+(1+(1+(1+(1+(1+(q+1+(1+(1+(p+1+1+2))))))))) by omega]
  let l := w (q+1+1) ++ false::ltape p
  apply Trace.pad
  apply Trace.next (into (s:=.D) (a:=false) (b:=false) (t:=.O) rfl l (z 2))
  apply Trace.next (into (s:=.O) (a:=false) (b:=false) (t:=.C) rfl (false::l) (z 1))
  apply Trace.next (back (s:=.C) (a:=false) (b:=true) (t:=.P) rfl (false::false::l) [])
  apply Trace.next (back (s:=.P) (a:=false) (b:=true) (t:=.P) rfl (false::l) [true])
  apply Trace.next (back (s:=.P) (a:=false) (b:=true) (t:=.P) rfl l [true,true])
  apply Trace.next (back (s:=.P) (a:=true) (b:=false) (t:=.R) rfl
    (w (q+1) ++ false::ltape p) (rtape 2))
  apply Trace.next (west .R rfl (q+1) (false::ltape p) (false::rtape 2))
  apply Trace.next (into (s:=.R) (a:=false) (b:=true) (t:=.E) rfl (ltape p)
    (w (q+1) ++ false::rtape 2))
  apply Trace.next (back (s:=.E) (a:=true) (b:=true) (t:=.E) rfl (true::ltape p)
    (w q ++ false::rtape 2))
  apply Trace.next (west .E rfl (p+1+1) (z 2) (w (q+1) ++ false::rtape 2))
  rw [ones,show p+1+1+(q+1)=p+(q+1)+1+1 by omega]
  exact closePair _ _
  · omega
  intro i j h1 h2
  repeat' apply And.intro
  all_goals omega

lemma down {p q : ℕ} (h : 2 ≤ p) :
    Box (L .D [false] (false::(w (p+1) ++ false::rtape q))) (pair (p-1) (q+1)) (2*p+10) 2 0 (p+3:ℤ) := by
  cases p with
  | zero => omega
  | succ n => rw [show 2*(n+1)+10=2*n+12 by omega];exact (descend n q).pad (by omega) (by intros;exact ⟨by omega,by omega⟩)

lemma up {p q : ℕ} (h : 2 ≤ q) :
    Box (finish (ltape p) (z 2) (q+1) 0) (pair (p+q) 2) (p+q+12) (-p-q-2:ℤ) (-p-q-4:ℤ) 2 := by
  cases q with
  | zero => omega
  | succ n => exact (merge p n).pad (by omega) (by intros;exact ⟨by omega,by omega⟩)

end New18.Head
#print axioms New18.Head.down
#print axioms New18.Head.up
