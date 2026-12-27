import Base
/-!
From a single-block divisibility test to the complete control flow on two blocks.
The auxiliary zero padding in the entry is immaterial under `norm`.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace New18
namespace Control

lemma norm_zeros (n : ℕ) : norm (z n) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change push false (norm (z n)) = []
    rw [ih]; rfl

lemma norm_ones (n : ℕ) (t : Tape) : norm (w n ++ t) = w n ++ norm t := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons true) ih

lemma ones (n k : ℕ) (t : Tape) : w n ++ (w k ++ t) = w (n+k) ++ t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show n+(k+1)=n+1+k by omega]
    exact (wback n (w k ++ t)).trans (by
      rw [show n+1+k=n+k+1 by omega,ws,List.cons_append]
      exact congrArg (List.cons true) ih)

lemma into {s t : State} {a b : Bool} (h : action s a = (b,true,t)) (l r : Tape) :
    Go (R s l (a::r)) (R t (b::l) r) := by
  rw [←rstep h]
  exact walk _

lemma back {s t : State} {a b : Bool} (h : action s a = (b,false,t)) (l r : Tape) :
    Go (L s (a::l) r) (L t l (b::r)) := by
  rw [←lstep h]
  exact walk _

lemma west (s : State) (h : action s true = (true,false,s)) (n : ℕ) (l r : Tape) :
    Go (L s (w n ++ l) r) (L s l (w n ++ r)) := by
  induction n generalizing r with
  | zero => exact stay _
  | succ n ih =>
    apply chain (back h (w n ++ l) r)
    rw [←wback]
    exact ih _

lemma east (s : State) (h : action s true = (true,true,s)) (n : ℕ) (l r : Tape) :
    Go (R s l (w n ++ r)) (R s (w n ++ l) r) := by
  induction n generalizing l with
  | zero => exact stay _
  | succ n ih =>
    apply chain (into h l (w n ++ r))
    rw [←wback]
    exact ih _

def rtape (q : ℕ) := w (q+1) ++ z 3
def ltape (p : ℕ) := w (p+1) ++ z 2

lemma at_pair (p q : ℕ) :
    entry [false] (rtape q) p = pair p q := by
  change Conf.mk .O [] true (norm (w p ++ false :: (w (q+1) ++ z 3))) = _
  rw [norm_ones]
  change Conf.mk .O [] true (w p ++ push false (norm (w (q+1) ++ z 3))) = _
  rw [norm_ones,norm_zeros,List.append_nil,ws]
  rfl

/-- A composite block returns to D one cell to the left of its leading zero. -/
lemma rewind (l r : Tape) (k b : ℕ) :
    Go (finish l r k (b+1)) (L .D l (false::(w (k+b+1) ++ false::r))) := by
  apply chain (back (s:=.D) (a:=true) (b:=true) (t:=.Q) rfl
    (w k ++ false::l) (w b ++ false::r))
  apply chain (west .Q rfl k (false::l) (true::(w b ++ false::r)))
  rw [wback,ones,show k+1+b=k+b+1 by omega]
  exact back (s:=.Q) (a:=false) (b:=false) (t:=.D) rfl _ _

/-- A prime first block sends control directly to the second block. -/
lemma second (p q : ℕ) :
    Go (finish [false] (rtape q) (p+1) 0) (entry (ltape p) (z 2) q) := by
  exact into (s:=.D) (a:=false) (b:=false) (t:=.O) rfl (ltape p) (rtape q)

/-- Even when only the right block is composite, control rewinds both. -/
lemma rewind_right (p k b : ℕ) :
    Go (finish (ltape p) (z 2) k (b+1))
      (L .D [false] (false::(w (p+1) ++ false::rtape (k+b)))) := by
  apply chain (rewind (ltape p) (z 2) k b)
  exact rewind [false] (rtape (k+b)) p 0

/-- The E/J pair removes the temporary mark and returns to the leftmost O. -/
lemma closePair (p q : ℕ) :
    Go (L .E [false] (true::(w (p+1) ++ false::rtape q))) (pair p q) := by
  apply chain (into (s:=.E) (a:=false) (b:=false) (t:=.J) rfl []
    (true::(w (p+1) ++ false::rtape q)))
  rw [←at_pair]
  exact into (s:=.J) (a:=true) (b:=false) (t:=.O) rfl [false] _

lemma descend (p q : ℕ) :
    Go (L .D [false] (false::(w (p+1+1) ++ false::rtape q))) (pair p (q+1)) := by
  apply chain (into (s:=.D) (a:=false) (b:=false) (t:=.O) rfl []
    (false::(w (p+1+1) ++ false::rtape q)))
  apply chain (into (s:=.O) (a:=false) (b:=false) (t:=.C) rfl [false]
    (w (p+1+1) ++ false::rtape q))
  apply chain (east .C rfl (p+1+1) (z 2) (false::rtape q))
  apply chain (back (s:=.C) (a:=false) (b:=true) (t:=.P) rfl (ltape (p+1)) (rtape q))
  apply chain (back (s:=.P) (a:=true) (b:=false) (t:=.R) rfl (ltape p) (true::rtape q))
  apply chain (west .R rfl (p+1) (z 2) (false::rtape (q+1)))
  apply chain (into (s:=.R) (a:=false) (b:=true) (t:=.E) rfl [false]
    (w (p+1) ++ false::rtape (q+1)))
  apply chain (back (s:=.E) (a:=true) (b:=true) (t:=.E) rfl [true,false]
    (w p ++ false::rtape (q+1)))
  apply chain (back (s:=.E) (a:=true) (b:=true) (t:=.E) rfl [false]
    (w (p+1) ++ false::rtape (q+1)))
  exact closePair p (q+1)

/-- Both blocks are prime. P extends the right end by exactly three ones.
R fills the old separator and E/J remove the first one of the joined block. -/
lemma merge (p q : ℕ) :
    Go (finish (ltape p) (z 2) (q+1+1) 0) (pair (p+(q+1)) 2) := by
  let l := w (q+1+1) ++ false::ltape p
  apply chain (into (s:=.D) (a:=false) (b:=false) (t:=.O) rfl l (z 2))
  apply chain (into (s:=.O) (a:=false) (b:=false) (t:=.C) rfl (false::l) (z 1))
  apply chain (back (s:=.C) (a:=false) (b:=true) (t:=.P) rfl (false::false::l) [])
  apply chain (back (s:=.P) (a:=false) (b:=true) (t:=.P) rfl (false::l) [true])
  apply chain (back (s:=.P) (a:=false) (b:=true) (t:=.P) rfl l [true,true])
  apply chain (back (s:=.P) (a:=true) (b:=false) (t:=.R) rfl
    (w (q+1) ++ false::ltape p) (rtape 2))
  apply chain (west .R rfl (q+1) (false::ltape p) (false::rtape 2))
  apply chain (into (s:=.R) (a:=false) (b:=true) (t:=.E) rfl (ltape p)
    (w (q+1) ++ false::rtape 2))
  apply chain (back (s:=.E) (a:=true) (b:=true) (t:=.E) rfl (true::ltape p)
    (w q ++ false::rtape 2))
  apply chain (west .E rfl (p+1+1) (z 2) (w (q+1) ++ false::rtape 2))
  rw [ones,show p+1+1+(q+1)=p+(q+1)+1+1 by omega]
  exact closePair _ _

lemma down {p q : ℕ} (h : 2 ≤ p) :
    Go (L .D [false] (false::(w (p+1) ++ false::rtape q))) (pair (p-1) (q+1)) := by
  cases p with
  | zero => omega
  | succ n => exact descend n q

lemma up {p q : ℕ} (h : 2 ≤ q) :
    Go (finish (ltape p) (z 2) (q+1) 0) (pair (p+q) 2) := by
  cases q with
  | zero => omega
  | succ n => exact merge p n

end Control
open Control

/-- Only the single-block theorem is needed to obtain both ordinary transitions. -/
theorem control (b : BlockLaw) : Ordinary := by
  constructor
  · intro p q hp hq bad
    rw [←at_pair p q]
    by_cases lp : p.Prime
    · apply onward ((b _ _ p hp).1 lp)
      apply chain (second p q)
      obtain ⟨k,c,eq,hit⟩ := (b (ltape p) (z 2) q hq).2 (fun rq => bad ⟨lp,rq⟩)
      apply chain (weaken hit)
      apply chain (rewind_right p k c)
      rw [eq]
      exact down hp
    obtain ⟨k,c,eq,hit⟩ := (b [false] (rtape q) p hp).2 lp
    apply onward hit
    apply chain (rewind [false] (rtape q) k c)
    rw [eq]
    exact down hp
  · intro p q hp hq
    rw [←at_pair p q]
    apply onward ((b _ _ p hp.two_le).1 hp)
    apply chain (second p q)
    apply chain (weaken ((b _ _ q hq.two_le).1 hq))
    exact up hq.two_le

end New18
#print axioms New18.control
