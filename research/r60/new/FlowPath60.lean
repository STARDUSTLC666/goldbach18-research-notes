import FlowLatch59
/- Refined from Flow54.Local. Retain O0 as well when the two cells
   at relative offsets -2,-3 read 0,1. This is needed to decode a pulse
   from a single passive square, without querying its neighbour. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace New18.Room.Flow60.Local
open Control Rotor34 Flow41
variable {p q n : ℕ}
variable {x y z' : Conf} {u v : ℕ}
def Away (x : Conf) := x.s ≠ .O ∨ (x.h=false ∧ cell x (-3)=false) ∨ cell x (-2)=true
def At (x y : Conf) (u : ℕ) :=
  run step x u = y ∧ ∀ i, 0 < i → i<u → Away (run step x i)
lemma join (a : At x y u) (b : At y z' v) (m : Away y) : At x z' (u+v) := by
  refine ⟨by rw [run_add,a.1,b.1],?_⟩
  intro i hi l
  rcases lt_trichotomy i u with s|s|s
  · exact a.2 i hi s
  · rwa [s,a.1]
  rw [show i=u+(i-u) by omega,run_add,a.1]
  exact b.2 _ (by omega) (by omega)
lemma second_away (p q : ℕ) : Away (entry (ltape p) (z 2) q) := by
  exact .inr (.inr (by rw [← show Flow41.rightBlock p q = entry (ltape p) (z 2) q from rfl,Flow41.right_cell];apply decide_eq_true;omega))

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
    (false::(w (p+1+1) ++ false::rtape q))) ?_ (.inr (.inl ⟨rfl,rfl⟩))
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
  refine join (into (s:=.D) (a:=false) (b:=false) (t:=.O) rfl l (z 2)) ?_ (.inr (.inr rfl))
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


lemma scanned (l r : Tape) (h : 2≤n) :
    ∃ t k, 0<t ∧ k+Contact36.cut n=n+1 ∧
      At (entry l r n) (finish l r k (Contact36.cut n)) t := by
  obtain ⟨t,k,u,f,b,⟨m,y,v,e,x⟩,_⟩ := Contact36.block_count l r h
  refine ⟨t,k,u,f,b.reach,?_⟩
  intro i a z
  obtain ⟨_,d⟩ := x.erase (by rw [e];decide)
  rw [show i=1+(i-1) by omega,run_add]
  exact Or.inl (d _ (by omega))

lemma open_scan (l r : Tape) (h : 2≤n) (g : Free n) :
    ∃ t, 0<t ∧ At (entry l r n) (finish l r (n+1) 0) t := by
  obtain ⟨t,k,u,f,a⟩ := scanned l r h
  rw [show Contact36.cut n=0 from g] at f a
  rw [show k=n+1 by omega] at a
  exact ⟨_,u,a⟩

lemma shut_scan (l r : Tape) (h : 2≤n) (g : ¬Free n) :
    ∃ t k b, 0<t ∧ k+b=n ∧ At (entry l r n) (finish l r k (b+1)) t := by
  obtain ⟨t,k,u,f,a⟩ := scanned l r h
  have w : ∃ b, Contact36.cut n=b+1 := ⟨_,(Nat.sub_add_cancel (Nat.pos_of_ne_zero g)).symm⟩
  obtain ⟨b,e⟩ := w
  rw [e] at f a
  exact ⟨_,_,_,u,by omega,a⟩

theorem next_pair (a : 2≤p) (b : 2≤q) :
    ∃ t, 0<t ∧ At (pair p q) (pair (next p q).1 (next p q).2) t := by
  rw [←at_pair]
  by_cases h : Free p
  · obtain ⟨i,u,x⟩ := open_scan [false] (rtape q) a h
    have w := join x (second p q) (Or.inl (by intro y;cases y))
    by_cases f : Free q
    · obtain ⟨j,_,y⟩ := open_scan (ltape p) (z 2) b f
      rw [next,ite_eq_left (show Flow40.tests p q from ⟨h,f⟩)]
      exact ⟨_,Nat.add_pos_left (by omega : 0< i+1) _,
        join w (join y (up b) (Or.inl (by intro e;cases e))) (second_away _ _)⟩
    obtain ⟨j,k,r,_,e,y⟩ := shut_scan (ltape p) (z 2) b f
    have d := rewind_right p k r
    rw [e] at d
    rw [next,ite_eq_right (show ¬Flow40.tests p q from fun v => f v.2)]
    exact ⟨_,Nat.add_pos_left (by omega : 0< i+1) _,
      join w (join y
        (join d (down a) (Or.inl (by intro v;cases v)))
        (Or.inl (by intro v;cases v))) (second_away _ _)⟩
  obtain ⟨i,k,r,u,e,x⟩ := shut_scan [false] (rtape q) a h
  have d := rewind [false] (rtape q) k r
  rw [e] at d
  rw [next,ite_eq_right (show ¬Flow40.tests p q from fun v => h v.1)]
  exact ⟨_,Nat.add_pos_left u _,
    join x (join d (down a) (Or.inl (by intro v;cases v)))
      (Or.inl (by intro v;cases v))⟩

end New18.Room.Flow60.Local
#print axioms New18.Room.Flow60.Local.next_pair
