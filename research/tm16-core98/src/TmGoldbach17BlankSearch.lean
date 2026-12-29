import Mathlib

/-
A 17-state blank-tape search for even Goldbach counterexamples

Construction and proof for dukedomlyx with OpenAI Codex.
The table below was developed for discussion 15484. The proof uses a
finite tape representation with a separate simulation theorem for the
head-relative integer coordinates of the problem.

Sources of ideas
* Descending trial division and two operands on one tape, following
  Teruhashisama, Cryptids/Goldbach19.lean in google-deepmind/cryptids,
  and skayla2007, GoldbachBounce.lean in goldbach-18-blank-cycle and
  GoldbachBlank.lean in goldbach-18-blank-halt (c5627fe6946b).
* Small machines, field encodings, and obstructions to restarting a row,
  especially Next17, Queue16, Ribbon14 and Cut in
  STARDUSTLC666/goldbach18-research-notes (rounds 85 to 89).
  The transition table and proofs here were worked out for this search.

Each entry gives the written bit, the direction and the next state.
C is state 0. O on 0 is the only missing instruction.

    number    state   read 0   read 1
        0       C       1LF     1LG
        1       A       0RK     1RA
        2       B       0LC     1RB
        3       D       0RB     1LP
        4       E       0LJ     0RP
        5       F       1RF     1LM
        6       G       0LH     0LG
        7       H       1LI     1LH
        8       I       0RA     0RL
        9       J       0RJ     0RP
       10       K       0RN     0RD
       11       L       0RF     1RL
       12       M       0RB     1LG
       13       N       1RN     1RB
       14       O       halt    1RB
       15       P       1LQ     1RP
       16       Q       0LE     0LO

After 177 steps from the blank tape, the first split is 6 + 2.
For a row of sum n, start at p = n - 2, q = 2. Decrease p by one
after a composite p, or by two after a prime p with composite q.
In the latter case p is odd, so the skipped even addend cannot
give a prime pair. At p = 3 the failed right trial reaches O on 0.

B scans to the right. After B reads 0, C distinguishes two cases by
the bit on the left. A 1 starts an ordinary trial. A 0 after two
successful trials enables the extension to the next even number.
This makes O available for the exhaustion test. The extension uses
a trial modulo two and the oddness of p to rebuild the entire row.

The cases 4 and 6 are discharged directly. Each successful row
reaches a distinct configuration, hence consumes at least one step.
The time bound follows without estimating the cost of trial division.
-/

/-!
A search certified row by row.  The clock counts defined transitions only.
No bound on the work inside a row is needed.  The machine reaches row k
after at least k transitions, and row k checks the even number 4 + 2*k.
-/
namespace ZeroStart

section Time
variable {α : Type} {f : α → Option α} {a b c : α} {t u : Nat}

def iter (f : α → Option α) (a : α) (t : Nat) : Option α :=
  Nat.rec (motive := fun _ => Option α) (some a) (fun _ v => v.bind f) t

theorem iter_add (f : α → Option α) (a : α) (t u : Nat) :
    iter f a (t + u) = (iter f a t).bind (fun x => iter f x u) := by
  induction u with
  | zero => rw [Nat.add_zero]; cases iter f a t <;> rfl
  | succ u ih =>
    rw [Nat.add_succ]
    change (iter f a (t + u)).bind f = _
    rw [ih]
    cases iter f a t <;> rfl

def Stops (f : α → Option α) (a : α) (t : Nat) :=
  ∃ b, iter f a t = some b ∧ f b = none

def Path (f : α → Option α) (a b : α) := ∃ t, iter f a t = some b

theorem followed (h : iter f a t = some b) (k : iter f b u = some c) :
    iter f a (t + u) = some c := by
  rw [iter_add, h]
  exact k

theorem Path.trans (h : Path f a b) (k : Path f b c) : Path f a c := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ := k
  exact ⟨_, followed ht hu⟩

theorem Path.refl (f : α → Option α) (a : α) : Path f a a := ⟨0, rfl⟩

theorem Path.step (h : f a = some b) : Path f a b := ⟨1, h⟩

theorem Path.time_pos (h : Path f a b) (h' : a ≠ b) :
    ∃ t, 0 < t ∧ iter f a t = some b := by
  obtain ⟨t, ht⟩ := h
  cases t with
  | zero => exact False.elim (h' (Option.some.inj ht))
  | succ t => exact ⟨_, Nat.succ_pos _, ht⟩

theorem stop_join (h : iter f a t = some b) (r : Stops f b u) : Stops f a (t+u) := by
  obtain ⟨c,hc,hc'⟩ := r
  exact ⟨c, followed h hc, hc'⟩

theorem stop_split (h : iter f a t = some b) (r : Stops f a u) :
    t ≤ u ∧ Stops f b (u-t) := by
  obtain ⟨c,hc,hc'⟩ := r
  have le : t ≤ u := by
    by_cases v : t ≤ u
    · exact v
    obtain ⟨d, hd⟩ : ∃ d, t = u+1+d := ⟨t-(u+1),by omega⟩
    rw [hd, iter_add] at h
    have hnone : iter f a (u+1) = none := by
      change (iter f a u).bind f = none
      rw [hc]
      exact hc'
    rw [hnone] at h
    contradiction
  refine ⟨le, c, ?_, hc'⟩
  have s : iter f a (t+(u-t)) = some c := by rwa [Nat.add_sub_of_le le]
  rw [iter_add, h] at s
  exact s

theorem by_rows (f : α → Option α) (start : α) (row : Nat → α)
    (bad : Nat → Prop) (a t₀ : Nat)
    (prior : ∀ j, bad j → a ≤ j)
    (cost : a ≤ t₀) (boot : iter f start t₀ = some (row a))
    (visit : ∀ j, a ≤ j →
       (bad j ∧ ∃ t, Stops f (row j) t) ∨
       (¬ bad j ∧ ∃ d, 0 < d ∧ iter f (row j) d = some (row (j+1)))) :
    ((∃ t, Stops f start t) ↔ ∃ k, bad k) ∧
      (∀ t, Stops f start t → ∃ k, bad k ∧ k ≤ t) := by
  have short : ∀ t j, a ≤ j → Stops f (row j) t → ∃ k, bad k ∧ k ≤ j+t := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro j hj hs
      rcases visit j hj with ⟨hb,_⟩ | ⟨_,d,hd,hp⟩
      · exact ⟨j,hb,by omega⟩
      obtain ⟨le,tail⟩ := stop_split hp hs
      obtain ⟨k,hk,hkt⟩ := ih (t-d) (by omega) (j+1) (by omega) tail
      exact ⟨k,hk,by omega⟩
  have bound (t : Nat) (hs : Stops f start t) : ∃ k, bad k ∧ k ≤ t := by
    obtain ⟨le,tail⟩ := stop_split boot hs
    obtain ⟨k,hk,hkt⟩ := short _ a (Nat.le_refl _) tail
    exact ⟨k,hk,by omega⟩
  refine ⟨⟨?_,?_⟩,bound⟩
  · rintro ⟨t,h⟩
    obtain ⟨k,hk,_⟩ := bound t h
    exact ⟨k,hk⟩
  rintro ⟨k,hk⟩
  have reach (d j : Nat) (hj : a ≤ j) (eq : j+d = k) : ∃ t, Stops f (row j) t := by
    induction d generalizing j with
    | zero =>
      rcases visit j hj with ⟨_,hs⟩ | ⟨h,_⟩
      · exact hs
      · exact False.elim (h (by rwa [show j=k by omega]))
    | succ d ih =>
      rcases visit j hj with ⟨_,hs⟩ | ⟨_,m,_,hm⟩
      · exact hs
      obtain ⟨t,ht⟩ := ih (j+1) (by omega) (by omega)
      exact ⟨_,stop_join hm ht⟩
  have ha := prior k hk
  obtain ⟨t,ht⟩ := reach (k-a) a (Nat.le_refl _) (by omega)
  exact ⟨_,stop_join boot ht⟩

end Time
end ZeroStart

namespace ZeroStart

abbrev Bits := List Bool
abbrev Instr (σ : Type) := Bool × Bool × σ
abbrev Rules (σ : Type) := σ → Bool → Option (Instr σ)
abbrev Program := Fin 17 → Option (Instr (Fin 17)) × Option (Instr (Fin 17))
abbrev Whole := Fin 17 × (Int → Bool)

def update (m : Program) (c : Whole) : Option Whole :=
  let pair := m c.1
  ((if c.2 0 then pair.2 else pair.1)).map fun (w,d,q) =>
    let shift : Int := if d then 1 else -1
    (q, fun i =>
      let j := i + shift
      if j = 0 then w else c.2 j)

def front (a : Bits) := a.headD false

structure Zipper (σ : Type) where
  state : σ
  back : Bits
  fore : Bits

section Sim
variable {σ : Type}

def swing (l r : Bits) (act : Instr σ) : Zipper σ :=
  if act.2.1 then ⟨act.2.2,act.1 :: l,r.tail⟩
  else ⟨act.2.2,l.tail,front l :: act.1 :: r.tail⟩

def tick (m : Rules σ) (c : Zipper σ) :=
  (m c.state (front c.fore)).map (swing c.back c.fore)

def cells (l r : Bits) : Int → Bool
  | .ofNat j => r.getD j false
  | .negSucc j => l.getD j false

theorem after_tail (a : Bits) (i : Nat) :
    a.tail.getD i false = a.getD (i+1) false := by
  cases a with
  | nil => simp
  | cons => rfl

theorem move_r (l r : Bits) (w : Bool) (i : Int) :
    cells (w::l) r.tail i = if i+1 = 0 then w else cells l r (i+1) := by
  cases i with
  | ofNat k =>
    rw [show Int.ofNat k = (k : Int) from rfl, ite_eq_right (by omega),
      show (k : Int) + 1 = Int.ofNat (k+1) from rfl]
    exact after_tail _ _
  | negSucc k =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [ite_eq_right (by omega), show Int.negSucc (k+1) + 1 = .negSucc k by omega]
      rfl

theorem move_l (l r : Bits) (w : Bool) (i : Int) :
    cells l.tail (front l :: w :: r.tail) i =
      if i+(-1) = 0 then w else cells l r (i+(-1)) := by
  cases i with
  | negSucc k =>
    rw [ite_eq_right (by omega), show Int.negSucc k + (-1) = .negSucc (k+1) by omega]
    exact after_tail _ _
  | ofNat k =>
    match k with
    | 0 =>
      rw [ite_eq_right (by decide)]
      exact List.headD_eq_getD
    | 1 => rfl
    | k+2 =>
      rw [show Int.ofNat (k+2) = ((k : Int)+2) from rfl, ite_eq_right (by omega),
        show (k : Int) + 2 + (-1) = (k : Int) + 1 by omega]
      exact after_tail _ _

def picture (enc : σ → Fin 17) (c : Zipper σ) : Whole :=
  (enc c.state, cells c.back c.fore)

def compile (enc : σ → Fin 17) (i : Instr σ) : Instr (Fin 17) :=
  (i.1,i.2.1,enc i.2.2)

def Implements (enc : σ → Fin 17) (m : Rules σ) (p : Program) :=
  ∀ s b, (if b then (p (enc s)).2 else (p (enc s)).1) = (m s b).map (compile enc)

variable {enc : σ → Fin 17} {m : Rules σ} {p : Program}

theorem tick_exact (h : Implements enc m p) (c : Zipper σ) :
    update p (picture enc c) = (tick m c).map (picture enc) := by
  rcases c with ⟨s,l,r⟩
  have center : cells l r 0 = front r := List.headD_eq_getD.symm
  simp only [picture, update, center, h s (front r), tick]
  cases m s (front r) with
  | none => rfl
  | some a =>
    rcases a with ⟨w,d,q⟩
    cases d
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_l l r w i).symm)))
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_r l r w i).symm)))

theorem run_exact (h : Implements enc m p) (c : Zipper σ) (n : Nat) :
    iter (update p) (picture enc c) n = (iter (tick m) c n).map (picture enc) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (iter _ _ n).bind _ = ((iter _ _ n).bind _).map _
    rw [ih]
    cases iter (tick m) c n with
    | none => rfl
    | some d => exact tick_exact h d

theorem stop_exact (h : Implements enc m p) (c : Zipper σ) (n : Nat) :
    Stops (update p) (picture enc c) n ↔ Stops (tick m) c n := by
  unfold Stops
  rw [run_exact h]
  cases iter (tick m) c n with
  | none => simp
  | some d =>
    simp [tick_exact h d]

def seed (s : σ) : Zipper σ := ⟨s,[],[]⟩

theorem seed_view (s : σ) (hs : enc s = 0) :
    picture enc (seed s) = (0,fun _ => false) := by
  refine Prod.ext hs (funext fun i => ?_)
  change cells [] [] i = false
  cases i <;> simp [cells]

end Sim
end ZeroStart

namespace ZeroStart

section
variable {σ : Type} {p : Rules σ} {i j : σ} {a b : Bool}

def Lpos (s : σ) (l r : Bits) : Zipper σ := ⟨s,l.tail,front l :: r⟩

def pad (v : Bool) (n : Nat) (r : Bits) : Bits := List.replicate n v ++ r

theorem pad_s (v : Bool) (n : Nat) (r : Bits) : pad v (n+1) r = v :: pad v n r := by
  simp [pad, List.replicate_succ]

theorem pad_append (v : Bool) (n : Nat) (r : Bits) : pad v n (v::r) = pad v (n+1) r := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pad_s,ih,←pad_s]

theorem pad_merge (v : Bool) (k m : Nat) (r : Bits) :
    pad v k (pad v m r) = pad v (k+m) r := by
  induction k with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih => rw [pad_s,ih,←pad_s,Nat.succ_add]

theorem right1 (h : p i a = some (b,true,j)) (l r : Bits) :
    Path (tick p) ⟨i,l,a::r⟩ ⟨j,b::l,r⟩ := by
  apply Path.step
  change (p i a).map _ = _
  rw [h]
  rfl

theorem left1 (h : p i a = some (b,false,j)) (l r : Bits) :
    Path (tick p) ⟨i,l,a::r⟩ (Lpos j l (b::r)) := by
  apply Path.step
  change (p i a).map _ = _
  rw [h]
  rfl

theorem across (h : p i a = some (b,true,i)) (n : Nat) (l r : Bits) :
    Path (tick p) ⟨i,l,pad a n r⟩ ⟨i,pad b n l,r⟩ := by
  induction n generalizing l with
  | zero => exact Path.refl _ _
  | succ n ih =>
    rw [pad_s]
    have v := ih (b::l)
    rw [pad_append] at v
    exact (right1 h _ _).trans v

theorem back (h : p i a = some (b,false,i)) (n : Nat) (l r : Bits) :
    Path (tick p) (Lpos i (pad a n l) r) (Lpos i l (pad b n r)) := by
  induction n generalizing r with
  | zero => exact Path.refl _ _
  | succ n ih =>
    rw [pad_s]
    have v := ih (b::r)
    rw [pad_append] at v
    exact (left1 h _ _).trans v
end

end ZeroStart

/-!
A binary implementation of the repeated remainder test. The six bits below
are independent. The two delimiters around a run need only be different
from the symbol used inside that run. No fixed polarity is assumed.
-/
namespace ZeroStart

structure Code where
  x : Bool
  z : Bool
  w : Bool
  r : Bool
  v : Bool
  u : Bool

structure Labels (σ : Type) where
  a : σ
  b : σ
  entry : σ
  f : σ
  g : σ
  h : σ
  i : σ
  k : σ
  l : σ
  m : σ
  n : σ

variable {σ : Type} {P : Rules σ} {q : Labels σ} {c : Code}

structure Core (P : Rules σ) (q : Labels σ) (c : Code) : Prop where
  count : P q.i c.x = some (c.z,true,q.l)
  leave : P q.i (!c.x) = some (!c.x,true,q.a)
  initialRun : P q.l c.r = some (!c.z,true,q.l)
  middle : P q.l (!c.r) = some (c.w,true,q.f)
  advance : P q.f c.v = some (!c.w,true,q.f)
  turn : P q.f (!c.v) = some (c.u,false,q.m)
  wrap : P q.m c.w = some (c.w,true,q.b)
  reenter : P q.m (!c.w) = some (!c.v,false,q.g)
  erase : P q.b c.u = some (!c.w,true,q.b)
  beginTrial : P q.b (!c.u) = some (!c.u,false,q.entry)
  first : P q.entry (!c.w) = some (!c.v,false,q.g)
  restoreR : P q.g (!c.w) = some (c.v,false,q.g)
  divide : P q.g c.w = some (!c.r,false,q.h)
  restoreL : P q.h (!c.z) = some (c.r,false,q.h)
  again : P q.h c.z = some (c.r,false,q.i)
  finishL : P q.a c.r = some (c.x,true,q.a)
  see : P q.a (!c.r) = some (c.z,true,q.k)
  enterNext : P q.k c.v = some (c.w,true,q.n)
  clear : P q.n c.v = some (!c.w,true,q.n)
  last : P q.n (!c.v) = some (!c.w,true,q.b)

def guard (c : Code) (t : Nat) (l : Bits) := pad c.x t ((!c.x)::l)
def trail (c : Code) (a : Nat) (r : Bits) := pad c.u a ((!c.u)::r)

def trial (q : Labels σ) (c : Code) (e t : Nat) (l r : Bits) : Zipper σ :=
  ⟨q.b,pad (!c.w) (e+1) (c.w :: c.z :: guard c t l), (!c.u)::r⟩

def ringPos (q : Labels σ) (c : Code) (a b s t : Nat) (l r : Bits) : Zipper σ :=
  Lpos q.i (guard c t l)
    (pad c.r s ((!c.r)::pad c.v b ((!c.v)::trail c a r)))

def swept (q : Labels σ) (c : Code) (a b s t : Nat) (l r : Bits) : Zipper σ :=
  Lpos q.g (pad (!c.w) b (c.w :: pad (!c.z) s (c.z :: guard c t l)))
    ((!c.v)::trail c a r)

theorem rebuild (h : Core P q c) (a b s t : Nat) (l r : Bits) :
    Path (tick P) (swept q c a b s t l r) (ringPos q c a b (s+1) t l r) := by
  unfold swept ringPos
  rw [pad_s c.r]
  apply (back h.restoreR b _ _).trans
  apply (left1 h.divide _ _).trans
  apply (back h.restoreL s _ _).trans
  exact left1 h.again _ _

theorem launch (h : Core P q c) (e t : Nat) (l r : Bits) :
    Path (tick P) (trial q c e t l r) (ringPos q c 0 e 1 t l r) := by
  unfold trial
  rw [pad_s]
  apply (left1 h.beginTrial _ _).trans
  apply (left1 h.first _ _).trans
  exact rebuild h 0 e 0 t l r

def forward (q : Labels σ) (c : Code) (a b s t : Nat) (l r : Bits) : Zipper σ :=
  ⟨q.f,c.w :: pad (!c.z) s (c.z :: guard c t l),pad c.v b ((!c.v)::trail c a r)⟩

theorem depart (h : Core P q c) (a b s t : Nat) (l r : Bits) :
    Path (tick P) (ringPos q c a b s (t+1) l r) (forward q c a b s t l r) := by
  unfold ringPos guard
  rw [pad_s c.x]
  apply (right1 h.count _ _).trans
  apply (across h.initialRun s _ _).trans
  exact right1 h.middle _ _

theorem rotateStep (h : Core P q c) (a b s t : Nat) (l r : Bits) :
    Path (tick P) (ringPos q c a (b+1) s (t+1) l r)
      (ringPos q c (a+1) b (s+1) t l r) := by
  apply (depart h _ _ _ _ _ _).trans
  unfold forward
  apply (across h.advance (b+1) _ _).trans
  rw [pad_s (!c.w)]
  apply (left1 h.turn _ _).trans
  apply (left1 h.reenter _ _).trans
  have v := rebuild h (a+1) b s t l r
  unfold swept trail at v
  rw [pad_s c.u] at v
  exact v

theorem rotateReset (h : Core P q c) (a s t : Nat) (l r : Bits) :
    Path (tick P) (ringPos q c a 0 s (t+1) l r)
      (ringPos q c 0 a (s+1) t l r) := by
  apply (depart h _ _ _ _ _ _).trans
  unfold forward
  apply (left1 h.turn _ _).trans
  apply (right1 h.wrap _ _).trans
  have scan := across h.erase (a+1) (c.w :: pad (!c.z) s (c.z :: guard c t l)) ((!c.u)::r)
  rw [pad_s c.u,pad_s (!c.w)] at scan
  apply scan.trans
  apply (left1 h.beginTrial _ _).trans
  apply (left1 h.first _ _).trans
  exact rebuild h 0 a s t l r

end ZeroStart

namespace ZeroStart
variable {σ : Type} {P : Rules σ} {q : Labels σ} {c : Code}

theorem orbit (h : Core P q c) (e j t : Nat) (l r : Bits) :
    Path (tick P) (ringPos q c 0 e 1 (t+j) l r)
      (ringPos q c (j % (e+1)) (e-j % (e+1)) (j+1) t l r) := by
  induction j generalizing t with
  | zero => simp; exact Path.refl _ _
  | succ j ih =>
    rw [show t+(j+1) = t+1+j by omega]
    apply (ih (t+1)).trans
    have sm := Nat.mod_lt j (show 0 < e+1 by omega)
    rw [← Nat.mod_add_mod j (e+1) 1]
    by_cases a : j % (e+1) = e
    · rw [a,Nat.sub_self,Nat.mod_self,Nat.sub_zero]
      exact rotateReset h _ _ _ _ _
    rw [Nat.mod_eq_of_lt (show j % (e+1)+1 < e+1 by omega),
        show e-j % (e+1)=e-(j % (e+1)+1)+1 by omega]
    exact rotateStep h _ _ _ _ _ _

theorem testRemainder (h : Core P q c) (e t : Nat) (l r : Bits) :
    Path (tick P) (trial q c e t l r)
      (ringPos q c (t % (e+1)) (e-t % (e+1)) (t+1) 0 l r) := by
  have path := orbit h e t 0 l r
  rw [Nat.zero_add] at path
  exact (launch h _ _ _ _).trans path

def atK (q : Labels σ) (c : Code) (a b s : Nat) (l r : Bits) : Zipper σ :=
  ⟨q.k,c.z :: guard c s l,pad c.v b ((!c.v)::trail c a r)⟩

theorem readResult (h : Core P q c) (a b s : Nat) (l r : Bits) :
    Path (tick P) (ringPos q c a b s 0 l r) (atK q c a b s l r) := by
  unfold ringPos
  apply (right1 h.leave _ _).trans
  apply (across h.finishL s _ _).trans
  exact right1 h.see _ _

theorem reduceBound (h : Core P q c) (a b s : Nat) (l r : Bits) :
    Path (tick P) (atK q c a (b+1) s l r) (trial q c (a+b) s l r) := by
  unfold atK
  rw [pad_s]
  apply (right1 h.enterNext _ _).trans
  apply (across h.clear b _ _).trans
  apply (right1 h.last _ _).trans
  have v := across h.erase a ((!c.w)::pad (!c.w) b (c.w::c.z::guard c s l)) ((!c.u)::r)
  rw [← pad_s, pad_merge,←Nat.add_assoc] at v
  exact v

theorem remainder_iff (e t : Nat) : t % (e+1) = e ↔ e+1 ∣ e+t+2 := by
  rw [Nat.dvd_iff_mod_eq_zero,show e+t+2=e+1+(t+1) by omega,Nat.add_mod_left,
    ←Nat.mod_add_mod t (e+1) 1]
  have small := Nat.mod_lt t (show 0 < e+1 by omega)
  constructor
  · intro h
    rw [h,Nat.mod_self]
  · intro h
    by_cases b : t % (e+1)+1 < e+1
    · rw [Nat.mod_eq_of_lt b] at h
      omega
    omega

def Hit (n d : Nat) := 1 ≤ d ∧ d < n ∧ d ∣ n ∧
  ∀ k : Nat, d < k → k < n → ¬ k ∣ n

theorem maxFactor (h : Core P q c) (n e t : Nat) (l r : Bits) (size : n=e+t+2)
    (skip : ∀ d, e+1 < d → d < n → ¬ d ∣ n) :
    ∃ a s, Hit n (a+1) ∧ s+a+1=n ∧ Path (tick P) (trial q c e t l r) (atK q c a 0 s l r) := by
  induction e generalizing t with
  | zero =>
    have path := testRemainder h 0 t l r
    rw [show t % (0+1)=0 from Nat.mod_one _] at path
    exact ⟨0,t+1,⟨by omega, by omega, Nat.one_dvd n,skip⟩,by omega,
      path.trans (readResult h 0 0 (t+1) _ _)⟩
  | succ e ih =>
    have path := testRemainder h (e+1) t l r
    by_cases yes : t % (e+1+1) = e+1
    · have dv := (remainder_iff _ _).mp yes
      rw [yes,Nat.sub_self] at path
      exact ⟨e+1,t+1,⟨by omega,by omega,size.symm ▸ dv,skip⟩, by omega,
        path.trans (readResult h _ _ _ _ _)⟩
    have ne : ∀ d, e+1 < d → d < n → ¬ d ∣ n := by
      intro d lo hi
      by_cases hd : d = e+1+1
      · rw [hd,size,←remainder_iff]
        exact yes
      exact skip d (by omega) hi
    have less := Nat.mod_lt t (show 0 < e+1+1 by omega)
    have down := reduceBound h (t % (e+1+1)) (e-t % (e+1+1)) (t+1) l r
    rw [show t % (e+1+1)+(e-t % (e+1+1))=e by omega] at down
    rw [show e+1-t % (e+1+1)=e-t % (e+1+1)+1 by omega] at path
    obtain ⟨a,s,hit,sz,go⟩ := ih (t+1) (by omega) ne
    exact ⟨a,s,hit,sz,path.trans ((readResult h _ _ _ _ _).trans (down.trans go))⟩

theorem fullTrial (h : Core P q c) (n e t : Nat) (l r : Bits) (size : n=e+t+2)
    (aboveHalf : n ≤ 2*(e+1)+1) :
    ∃ a s, Hit n (a+1) ∧ s+a+1=n ∧ Path (tick P) (trial q c e t l r) (atK q c a 0 s l r) := by
  apply maxFactor h _ _ _ _ _ size
  intro d lo hi hd
  have below := Nat.le_of_dvd (show 0 < n-d by omega) (Nat.dvd_sub hd (Nat.dvd_refl d))
  omega
end ZeroStart

namespace ZeroStart

theorem Hit.prime {n d : Nat} (h : Hit n d) : n.Prime ↔ d = 1 := by
  rcases h with ⟨hd,lt,dv,maximal⟩
  rw [Nat.prime_def_lt']
  constructor
  · intro hp
    by_cases he : 2 ≤ d
    · exact (hp.2 d he lt dv).elim
    omega
  · intro he
    exact ⟨by omega,fun k hk => maximal k (by omega)⟩

def HasPair (n : Nat) := ∃ p q : Nat, p.Prime ∧ q.Prime ∧ p + q = n
def BadEven (n : Nat) :=
  4 ≤ n ∧ Even n ∧ ∀ p q : Nat, p.Prime → q.Prime → p + q ≠ n

theorem rowIndex (k : Nat) : BadEven (4+2*k) ↔ ¬ HasPair (4+2*k) := by
  constructor
  · rintro ⟨_,_,f⟩ ⟨p,q,hp,hq,eq⟩
    exact f p q hp hq eq
  · intro h
    exact ⟨by omega, ⟨k+2, by omega⟩,
      fun p q hp hq eq => h ⟨p,q,hp,hq,eq⟩⟩

def Certified (m : Program) :=
  let ok := Stops (update m) (0,fun _ => false)
  ((∃ t, ok t) ↔ ∃ n, BadEven n) ∧
    (∀ t, ok t → ∃ n, BadEven n ∧ n ≤ 2*t+4)

end ZeroStart

namespace ZeroStart

theorem odd_or_two' {p : Nat} (hp : p.Prime) : p = 2 ∨ p % 2 = 1 := by
  by_cases e : p = 2
  · exact Or.inl e
  right
  have pos := hp.two_le
  have no := (Nat.prime_def_lt'.mp hp).2 2 (by decide) (by omega)
  rw [Nat.dvd_iff_mod_eq_zero] at no
  omega

theorem thirds {n p q : Nat} (big : 6 ≤ n) (ev : Even n) (hp : p.Prime) (hq : q.Prime)
    (eq : p+q=n) : 3 ≤ p ∧ 3 ≤ q ∧ p % 2 = 1 ∧ q % 2 = 1 := by
  obtain ⟨m,hm⟩ := ev
  have ep := hp.two_le
  have eq' := hq.two_le
  have op := odd_or_two' hp
  have oq := odd_or_two' hq
  omega

end ZeroStart

/-!
The left-hand part of a remainder test may be partially traversed already.
The extra cells change the size of the input only after the first decrease
of the modulus. This distinction matters for a shifted tape delimiter.
-/
namespace ZeroStart.Preload
variable {σ : Type} {P : Rules σ} {q : Labels σ} {c : Code}

def start (q : Labels σ) (c : Code) (e t j : Nat) (l r : Bits) : Zipper σ :=
  ⟨q.b, pad (!c.w) (e+1) (c.w :: pad (!c.z) j (c.z :: guard c t l)), (!c.u)::r⟩

theorem first (h : Core P q c) (e t j : Nat) (l r : Bits) :
    Path (tick P) (start q c e t j l r)
      (atK q c (t % (e+1)) (e-t % (e+1)) (j+1+t) l r) := by
  have a : Path (tick P) (start q c e t j l r) (ringPos q c 0 e (j+1) t l r) := by
    unfold start
    rw [pad_s]
    apply (left1 h.beginTrial _ _).trans
    apply (left1 h.first _ _).trans
    exact rebuild h 0 e j t l r
  have general : Path (tick P) (ringPos q c 0 e (j+1) t l r)
      (ringPos q c (t % (e+1)) (e-t % (e+1)) (j+1+t) 0 l r) := by
    suffices all : ∀ (i k : Nat), Path (tick P) (ringPos q c 0 e (j+1) (k+i) l r)
        (ringPos q c (i % (e+1)) (e-i % (e+1)) (j+1+i) k l r) by
      simpa only [Nat.zero_add] using all t 0
    intro i
    induction i with
    | zero => intro k; simp; exact Path.refl _ _
    | succ i ih =>
      intro k
      rw [show k+(i+1)=k+1+i by omega]
      apply (ih (k+1)).trans
      have sm := Nat.mod_lt i (show 0 < e+1 by omega)
      rw [← Nat.mod_add_mod i (e+1) 1]
      by_cases same : i % (e+1) = e
      · rw [same,Nat.sub_self,Nat.mod_self,Nat.sub_zero]
        exact rotateReset h _ _ _ _ _
      rw [Nat.mod_eq_of_lt (show i % (e+1)+1 < e+1 by omega),
          show e-(i % (e+1)+1) = (e-i % (e+1))-1 by omega]
      have step := rotateStep h (i % (e+1)) (e-i % (e+1)-1) (j+1+i) k l r
      rw [show e-i % (e+1)-1+1=e-i % (e+1) by omega] at step
      exact step
  exact a.trans (general.trans (readResult h _ _ _ _ _))

end ZeroStart.Preload

/-!
A finite trace may use any number of extra blank cells, including at
both ends.  The *number* of represented cells is not a time measure.
This file transports finite computations to the statement's tape
without keeping a separate supply of padding in the row invariant.
-/
namespace ZeroStart

/-- Pointwise equality after extending the two words by zero. -/
def SameBits (a b : Bits) : Prop := ∀ i, a.getD i false = b.getD i false

namespace SameBits
theorem refl (a : Bits) : SameBits a a := fun _ => rfl

theorem symm {a b : Bits} (h : SameBits a b) : SameBits b a := fun i => (h i).symm

theorem trans {a b c : Bits} (h : SameBits a b) (u : SameBits b c) :
    SameBits a c := fun i => (h i).trans (u i)

theorem cons {a b : Bits} (h : SameBits a b) (v : Bool) : SameBits (v::a) (v::b) := by
  intro i
  cases i with
  | zero => rfl
  | succ j => exact h j

theorem prepend {a b : Bits} (h : SameBits a b) (s : Bits) :
    SameBits (s++a) (s++b) := by
  induction s with
  | nil => exact h
  | cons v s ih => exact cons ih v

theorem zeros (n : Nat) : SameBits (List.replicate n false) [] := by
  induction n with
  | zero => exact refl _
  | succ n ih =>
    rw [List.replicate_succ]
    apply (cons ih false).trans
    intro i
    cases i <;> rfl

theorem extend (a : Bits) (n : Nat) : SameBits (a ++ List.replicate n false) a := by
  simpa using (zeros n).prepend a

end SameBits

section
variable {σ : Type} {enc : σ → Fin 17} {c d : Zipper σ} {m : Rules σ} {p : Program}

theorem same_picture (enc : σ → Fin 17) {s t : Zipper σ} (q : s.state = t.state)
    (a : SameBits s.back t.back) (b : SameBits s.fore t.fore) :
    picture enc s = picture enc t := by
  refine Prod.ext (congrArg enc q) (funext fun i => ?_)
  cases i with
  | ofNat k => exact b k
  | negSucc k => exact a k

theorem padded_picture (enc : σ → Fin 17) (s : Zipper σ) (l r : Nat) :
    picture enc ⟨s.state,s.back ++ List.replicate l false,s.fore ++ List.replicate r false⟩ =
        picture enc s :=
  same_picture enc rfl (SameBits.extend _ l) (SameBits.extend _ r)

theorem Path.whole (h : Path (tick m) c d) (ok : Implements enc m p) :
    Path (update p) (picture enc c) (picture enc d) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t,?_⟩
  rw [run_exact ok,ht]
  rfl

/-- The finite representation of a row can be changed at both ends. -/
theorem diagram (ok : Implements enc m p) (a b : Whole) (l : picture enc c = a)
    (r : picture enc d = b) (h : Path (tick m) c d) : Path (update p) a b := by
  rw [←l,←r]
  exact h.whole ok

theorem init_diagram {s : σ} {t : Nat} {a : Whole} (ok : Implements enc m p)
    (first : enc s = 0) (r : picture enc d = a)
    (h : iter (tick m) (seed s) t = some d) :
    iter (update p) (0,fun _ => false) t = some a := by
  rw [←seed_view s first,run_exact ok,h,←r]
  rfl
end

/-- A version of the final induction directly in infinite coordinates. -/
theorem wholeRows (p : Program) (row : Nat → Whole) (i time : Nat)
    (cover : ∀ j, j < i → HasPair (4+2*j)) (cost : i ≤ time)
    (boot : iter (update p) (0,fun _ => false) time = some (row i))
    (run : ∀ k, i ≤ k →
      (¬ HasPair (4+2*k) ∧ ∃ t, Stops (update p) (row k) t) ∨
      (HasPair (4+2*k) ∧ row k ≠ row (k+1) ∧ Path (update p) (row k) (row (k+1)))) :
    Certified p := by
  have lb : ∀ j, ¬ HasPair (4+2*j) → i ≤ j := by
    intro j h
    by_cases b : j < i
    · exact False.elim (h (cover j b))
    omega
  have hr := by_rows (update p) (0,fun _ => false) row (fun k => ¬ HasPair (4+2*k))
    i time lb cost boot (by
      intro j hj
      rcases run j hj with no | ⟨pair,ne,travel⟩
      · exact Or.inl no
      · exact Or.inr ⟨fun e => e pair, travel.time_pos ne⟩)
  have sound (t : Nat) (ht : Stops (update p) (0,fun _ => false) t) :
      ∃ n, BadEven n ∧ n ≤ 2*t+4 := by
    obtain ⟨j,bad,le⟩ := hr.2 t ht
    exact ⟨4+2*j, (rowIndex j).mpr bad, by omega⟩
  refine ⟨⟨?_,?_⟩,sound⟩
  · rintro ⟨t,h⟩
    obtain ⟨n,bad,_⟩ := sound t h
    exact ⟨n,bad⟩
  rintro ⟨n,bad⟩
  obtain ⟨u, hu⟩ := bad.2.1
  change n = u+u at hu
  have h4 := bad.1
  have eq : 4+2*(u-2)=n := by omega
  exact hr.1.mpr ⟨u-2,(rowIndex _).mp (eq.symm ▸ bad)⟩
end ZeroStart

namespace ZeroStart.Ascent
inductive S where
  | A | B | C | D | E | F | G | H | I | J | K | L | M | N | O | P | Q
  deriving DecidableEq
end ZeroStart.Ascent

/-!
On input p,q the left operand is tried first. The successful exit
of the left trial starts the right trial. The two operands overlap
at their guards. A negative trial moves a zero left to the start of
the field. Crossing the middle rewinds a second time.

B has two uses. Its ordinary scan always ends with a 1 on the left.
If both operands are prime, D instead sends B to a new blank with
a 0 on the left. C reads that bit and selects the extension routine.
This leaves O available to test exhaustion.
-/
namespace ZeroStart.Glory
open Ascent (S)
open Ascent.S

def code : Code := ⟨true,false,false,true,false,true⟩
def marks : Labels S := ⟨A,B,C,F,G,H,I,K,L,M,N⟩

def prog : Rules S
  | A, false => some (false,true,K)
  | A, true => some (true,true,A)
  | B, false => some (false,false,C)
  | B, true => some (true,true,B)
  | C, false => some (true,false,F)
  | C, true => some (true,false,G)
  | D, false => some (false,true,B)
  | D, true => some (true,false,P)
  | E, false => some (false,false,J)
  | E, true => some (false,true,P)
  | F, false => some (true,true,F)
  | F, true => some (true,false,M)
  | G, false => some (false,false,H)
  | G, true => some (false,false,G)
  | H, false => some (true,false,I)
  | H, true => some (true,false,H)
  | I, false => some (false,true,A)
  | I, true => some (false,true,L)
  | J, false => some (false,true,J)
  | J, true => some (false,true,P)
  | K, false => some (false,true,N)
  | K, true => some (false,true,D)
  | L, false => some (false,true,F)
  | L, true => some (true,true,L)
  | M, false => some (false,true,B)
  | M, true => some (true,false,G)
  | N, false => some (true,true,N)
  | N, true => some (true,true,B)
  | O, false => none
  | O, true => some (true,true,B)
  | P, false => some (true,false,Q)
  | P, true => some (true,true,P)
  | Q, false => some (false,false,E)
  | Q, true => some (false,false,O)

theorem core : Core prog marks code := by constructor <;> rfl

def block (n : Nat) (tail : Bits) := pad true n (false::tail)
def point (p q : Nat) (l r : Bits) :=
  trial marks code (p-2) 0 (false::l) (block (q-1) r)
def other (p q : Nat) (l r : Bits) :=
  trial marks code (q-2) 0 (block (p-1) (false::l)) r
def flag (s a : Nat) (l r : Bits) := atK marks code a 0 s l r
def yes (p q : Nat) (l r : Bits) := flag (q-1) 0 (block (p-1) (false::l)) r

theorem positive (s k : Nat) (l r : Bits) :
    Path (tick prog) (flag s 0 (false::l) (block (k+1) r)) (other (s+1) (k+2) l r) := by
  change Path (tick prog) ⟨K,false::block s (false::l),true::false::block (k+1) r⟩ _
  unfold block
  rw [pad_s true k]
  apply (right1 (show prog K true = some (false,true,D) from rfl) _ _).trans
  apply (right1 (show prog D false = some (false,true,B) from rfl) _ _).trans
  apply (right1 (show prog B true = some (true,true,B) from rfl) _ _).trans
  apply (across (show prog B true = some (true,true,B) from rfl) k _ _).trans
  unfold other trial
  change Path (tick prog) _ ⟨B,pad true (k+1) (false::false::false::block s (false::l)),false::r⟩
  rw [pad_append]
  exact Path.refl _ _

def slider (s : Nat) (l r : Bits) : Zipper S :=
  ⟨Q,pad true s l,false::r⟩

theorem slide (s : Nat) (l r : Bits) :
    Path (tick prog) (slider s l r) (slider 0 l (pad true s r)) := by
  induction s generalizing r with
  | zero => exact Path.refl _ _
  | succ s ih =>
    unfold slider
    rw [pad_s true s l,←pad_append true s r]
    apply (left1 (show prog Q false = some (false,false,E) from rfl) _ _).trans
    apply (right1 (show prog E true = some (false,true,P) from rfl) _ _).trans
    apply (left1 (show prog P false = some (true,false,Q) from rfl) _ _).trans
    exact ih _

theorem negative (s a : Nat) (l r : Bits) :
    Path (tick prog) (flag s (a+1) l r)
      (slider 0 (false::l) (block (s+a+2) r)) := by
  change Path (tick prog) ⟨K,false::block s l,true::block (a+1) r⟩ _
  unfold block
  rw [pad_s true a]
  apply (right1 (show prog K true = some (false,true,D) from rfl) _ _).trans
  apply (left1 (show prog D true = some (true,false,P) from rfl) _ _).trans
  apply (left1 (show prog P false = some (true,false,Q) from rfl) _ _).trans
  apply (slide s (false::l) (true::true::pad true a (false::r))).trans
  rw [←pad_s true a,←pad_s true (a+1),pad_merge,show s+(a+1+1)=s+a+2 by omega]
  exact Path.refl _ _

end ZeroStart.Glory

namespace ZeroStart.Glory
open Ascent (S)
open Ascent.S

def settle (k q : Nat) (l r : Bits) : Zipper S :=
  Lpos O (pad true k (false::false::false::false::l)) (false::block (q+1) r)

theorem load (k q : Nat) (l r : Bits) :
    Path (tick prog) (slider 0 (false::false::l) (block (k+2) (block q r))) (settle k q l r) := by
  change Path (tick prog) ⟨Q,false::false::l,false::block (k+2) (block q r)⟩ _
  unfold block
  rw [pad_s true (k+1)]
  apply (left1 (show prog Q false = some (false,false,E) from rfl) _ _).trans
  apply (left1 (show prog E false = some (false,false,J) from rfl) _ _).trans
  apply (right1 (show prog J false = some (false,true,J) from rfl) _ _).trans
  apply (right1 (show prog J false = some (false,true,J) from rfl) _ _).trans
  apply (right1 (show prog J false = some (false,true,J) from rfl) _ _).trans
  apply (right1 (show prog J true = some (false,true,P) from rfl) _ _).trans
  apply (across (show prog P true = some (true,true,P) from rfl) (k+1) _ _).trans
  rw [pad_s true k]
  apply (left1 (show prog P false = some (true,false,Q) from rfl) _ _).trans
  unfold settle block
  rw [pad_s true q]
  exact left1 (show prog Q true = some (false,false,O) from rfl) _ _

theorem cross (k q : Nat) (l r : Bits) :
    Path (tick prog) (slider 0 (false::block (k+2) (false::l)) (block q r))
      (settle k q l r) := by
  change Path (tick prog) ⟨Q,false::block (k+2) (false::l),false::block q r⟩ _
  have path := slide (k+1) (false::false::l) (true::false::block q r)
  change Path (tick prog) ⟨Q,block (k+1) (false::l),false::true::false::block q r⟩
    (slider 0 (false::false::l) (pad true (k+1) (true::false::block q r))) at path
  rw [pad_append] at path
  have move := path.trans (load _ _ _ _)
  unfold block at move ⊢
  rw [pad_s true (k+1)]
  apply (left1 (show prog Q false = some (false,false,E) from rfl) _ _).trans
  apply (left1 (show prog E false = some (false,false,J) from rfl) _ _).trans
  apply (right1 (show prog J true = some (false,true,P) from rfl) _ _).trans
  exact (left1 (show prog P false = some (true,false,Q) from rfl) _ _).trans move

theorem next (k q : Nat) (l r : Bits) :
    Path (tick prog) (settle (k+1) q l r) (point (k+2) (q+2) l r) := by
  unfold settle point trial
  change Path (tick prog) _ ⟨B,pad true (k+1) (false::false::false::false::l),false::block (q+1) r⟩
  rw [pad_s true k]
  exact right1 (show prog O true = some (true,true,B) from rfl) _ _

theorem stop (q : Nat) (l r : Bits) : ∃ t, Stops (tick prog) (settle 0 q l r) t := by
  exact ⟨0,settle 0 q l r,rfl,rfl⟩

theorem leftBack (s a k q : Nat) (l r : Bits) (sz : s+a+2=k+3) :
    Path (tick prog) (flag s (a+1) (false::l) (block q r)) (point (k+2) (q+2) l r) := by
  apply (negative s a _ _).trans
  rw [sz]
  exact (load (k+1) q _ _).trans (next k q _ _)

theorem rightBack (s a k q : Nat) (l r : Bits) (sz : s+a+2=q) :
    Path (tick prog) (flag s (a+1) (block (k+2) (false::l)) r) (settle k q l r) := by
  apply (negative s a _ _).trans
  rw [sz]
  exact cross k q _ _
end ZeroStart.Glory

namespace ZeroStart.Glory
open Ascent.S

def buffer (t j : Nat) (l r : Bits) :=
  Preload.start marks code 1 t j (false::l) (false::r)

theorem join (t j : Nat) (l r : Bits) :
    Path (tick prog) (yes (t+2) (j+1) l (false::false::r)) (buffer t (j+1) l r) := by
  change Path (tick prog) ⟨K,false::block j (block (t+1) (false::l)),
    true::false::false::false::r⟩ _
  unfold block
  rw [pad_s true t]
  apply (right1 (show prog K true = some (false,true,D) from rfl) _ _).trans
  apply (right1 (show prog D false = some (false,true,B) from rfl) _ _).trans
  apply (left1 (show prog B false = some (false,false,C) from rfl) _ _).trans
  apply (left1 (show prog C false = some (true,false,F) from rfl) _ _).trans
  apply (right1 (show prog F false = some (true,true,F) from rfl) _ _).trans
  apply (left1 (show prog F true = some (true,false,M) from rfl) _ _).trans
  apply (left1 (show prog M true = some (true,false,G) from rfl) _ _).trans
  apply (left1 (show prog G false = some (false,false,H) from rfl) _ _).trans
  apply (back (show prog H true = some (true,false,H) from rfl) j _ _).trans
  apply (left1 (show prog H false = some (true,false,I) from rfl) _ _).trans
  apply (right1 (show prog I true = some (false,true,L) from rfl) _ _).trans
  apply (right1 (show prog L true = some (true,true,L) from rfl) _ _).trans
  apply (across (show prog L true = some (true,true,L) from rfl) j _ _).trans
  rw [pad_append]
  apply (right1 (show prog L false = some (false,true,F) from rfl) _ _).trans
  apply (left1 (show prog F true = some (true,false,M) from rfl) _ _).trans
  apply (right1 (show prog M false = some (false,true,B) from rfl) _ _).trans
  apply (right1 (show prog B true = some (true,true,B) from rfl) _ _).trans
  exact right1 (show prog B true = some (true,true,B) from rfl) _ _

theorem route (t j : Nat) (l r : Bits) (odd : t % 2=1) :
    Path (tick prog) (buffer t j l r) (point (t+2+j) 2 l r) := by
  have path := Preload.first core 1 t j (false::l) (false::r)
  rw [odd,show 1-1=0 by omega] at path
  have b := leftBack (j+1+t) 0 (t+j) 0 l r (by omega)
  rw [show t+j+2=t+2+j by omega] at b
  exact path.trans b

theorem rise (p q : Nat) (l r : Bits) (lp : p.Prime) (big : 3 ≤ p) (right : 1 ≤ q) :
    Path (tick prog) (yes p q l (false::false::r)) (point (p+q) 2 l r) := by
  have a := odd_or_two' lp
  obtain ⟨t,rfl⟩ : ∃ t,p=t+2 := ⟨p-2,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j,q=j+1 := ⟨q-1,by omega⟩
  exact (join t j l r).trans (route t (j+1) l r (by omega))

def started : Zipper Ascent.S := ⟨B,pad true 5 (pad false 4 []),[false,true]⟩

set_option maxRecDepth 8192 in
theorem boot : iter (tick prog) (seed C) 177 = some started := by
  rfl

end ZeroStart.Glory

/-! On exhaustion the head reaches O reading zero, the only missing
instruction. The covered interval maintains all possible pairs. -/
namespace ZeroStart.Glory
open Ascent (S)
def Covered (n p : Nat) : Prop :=
  ∀ i j : Nat, i.Prime → j.Prime → i+j=n → i ≤ p

theorem lower {n p q : Nat} (ok : Covered n p)
    (sum : p+q=n) (no : ¬(p.Prime ∧ q.Prime)) : Covered n (p-1) := by
  intro i j a b total
  have := ok i j a b total
  by_cases eq : i=p
  · exact False.elim (no ⟨eq ▸ a,(show j=q by omega) ▸ b⟩)
  omega

theorem jump {n p : Nat} (ok : Covered n (p-1)) (hp : p.Prime) (lo : 5 ≤ p) :
    Covered n (p-2) := by
  intro i j a b total
  have := ok i j a b total
  have ip := odd_or_two' a
  have pp := odd_or_two' hp
  omega

def Outcome (n : Nat) (l r : Bits) (x : Zipper S) :=
  (¬ HasPair n ∧ Path (tick prog) x (settle 0 (n-3) l (pad false 2 r))) ∨
  (HasPair n ∧ Path (tick prog) x (point n 2 l r))

theorem Outcome.pull {n : Nat} {l r : Bits} {x y : Zipper S}
    (h : Outcome n l r y) (path : Path (tick prog) x y) : Outcome n l r x := by
  rcases h with ⟨no,st⟩|⟨pair,hd⟩
  · exact Or.inl ⟨no,path.trans st⟩
  exact Or.inr ⟨pair,path.trans hd⟩

theorem descend (n p q : Nat) (l r : Bits) (big : 8 ≤ n) (even : Even n)
    (lo : 3 ≤ p) (hi : 2 ≤ q) (sz : p+q=n) (unseen : Covered n p) :
    Outcome n l r (point p q l (pad false 2 r)) := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    let tail := pad false 2 r
    obtain ⟨a,s,hit,left,start⟩ := fullTrial core p (p-2) 0
      (false::l) (block (q-1) tail) (by omega) (by omega)
    change Path (tick prog) (point p q l (pad false 2 r)) (flag s a (false::l) (block (q-1) tail)) at start
    apply Outcome.pull _ start
    cases a with
    | succ a =>
      have np : ¬p.Prime := mt hit.prime.mp (by omega)
      have enough : 4 ≤ p := by
        by_contra h
        exact np ((show p=3 by omega) ▸ (by decide : Nat.Prime 3))
      have back := leftBack s a (p-3) (q-1) l tail (by omega)
      rw [show p-3+2=p-1 by omega,show q-1+2=q+1 by omega] at back
      exact Outcome.pull (ih (p-1) (by omega) (q+1) (by omega) (by omega) (by omega)
        (lower unseen sz (fun t => np t.1))) back
    | zero =>
      have lp := hit.prime.mpr rfl
      have test := positive s (q-2) l tail
      rw [show q-2+1=q-1 by omega,show s+1=p by omega,show q-2+2=q by omega] at test
      apply Outcome.pull _ test
      obtain ⟨b,z,hb,right,run⟩ := fullTrial core q (q-2) 0
        (block (p-1) (false::l)) tail (by omega) (by omega)
      change Path (tick prog) (other p q l tail) (flag z b (block (p-1) (false::l)) tail) at run
      apply Outcome.pull _ run
      cases b with
      | zero =>
        have rp := hb.prime.mpr rfl
        rw [show z=q-1 by omega]
        right
        refine ⟨⟨_,_,lp,rp,sz⟩,?_⟩
        rw [←sz]
        exact rise _ _ _ _ lp lo (by omega)
      | succ b =>
        have np : ¬q.Prime := mt hb.prime.mp (by omega)
        have reduced := lower unseen sz (fun t => np t.2)
        have back := rightBack z b (p-3) q l tail right
        rw [show p-3+2=p-1 by omega] at back
        apply Outcome.pull _ back
        by_cases last : p = 3
        · rw [last,show q=n-3 by omega]
          left
          refine ⟨?_,Path.refl _ _⟩
          rintro ⟨i,j,ip,jp,e⟩
          have low := (thirds (by omega) even ip jp e).1
          have high := reduced _ _ ip jp e
          omega
        have parity := odd_or_two' lp
        have atLeast : 5 ≤ p := by omega
        rw [show p-3=(p-4)+1 by omega]
        apply Outcome.pull _ (next (p-4) q _ _)
        rw [show p-4+2=p-2 by omega]
        exact ih (p-2) (by omega) (q+2) (by omega) (by omega) (by omega)
          (jump reduced lp atLeast)

theorem row (n : Nat) (l r : Bits) (big : 8 ≤ n) (even : Even n) :
    Outcome n l r (point (n-2) 2 l (pad false 2 r)) := by
  refine descend n (n-2) 2 l r big even (by omega) (by omega) (by omega) ?_
  intro i j ip jp e
  have := (thirds (by omega) even ip jp e).2.1
  omega

end ZeroStart.Glory

namespace ZeroStart.Glory
open Ascent (S)
open Ascent.S
def number : S → Fin 17
  | A => 1 | B => 2 | C => 0 | D => 3 | E => 4 | F => 5 | G => 6
  | H => 7 | I => 8 | J => 9 | K => 10 | L => 11 | M => 12
  | N => 13 | O => 14 | P => 15 | Q => 16

def label (i : Fin 17) : S :=
  match i.val with
  | 0 => C | 1 => A | 2 => B | 3 => D | 4 => E | 5 => F | 6 => G
  | 7 => H | 8 => I | 9 => J | 10 => K | 11 => L | 12 => M
  | 13 => N | 14 => O | 15 => P | _ => Q

def machine : Program := fun i =>
  ((prog (label i) false).map (compile number),(prog (label i) true).map (compile number))

theorem implements : Implements number prog machine := by
  intro s b
  cases s <;> cases b <;> rfl

def beginAt (n : Nat) := picture number (point (n-2) 2 [] [])
def failure (n : Nat) := picture number (settle 0 (n-3) [] (pad false 2 []))
def blank : Whole := (0,fun _ => false)

theorem margin (n : Nat) :
    picture number (point (n-2) 2 [] (pad false 2 [])) = beginAt n := by
  have h := padded_picture number (point (n-2) 2 [] []) 0 2
  rw [show List.replicate 0 false = [] from rfl,List.append_nil] at h
  exact h

theorem openRow : iter (update machine) blank 177 = some (beginAt 8) := by
  apply init_diagram implements (show number C = 0 from rfl) _ boot
  exact (padded_picture number started 0 1).symm

theorem visit (n : Nat) (big : 8 ≤ n) (even : Even n) :
    (¬HasPair n ∧ Path (update machine) (beginAt n) (failure n)) ∨
    (HasPair n ∧ Path (update machine) (beginAt n) (beginAt (n+2))) := by
  rw [←margin n]
  rcases row n [] [] big even with ⟨bad,path⟩|⟨pair,h⟩
  · exact Or.inl ⟨bad,path.whole implements⟩
  exact Or.inr ⟨pair,h.whole implements⟩

theorem halted (n : Nat) : update machine (failure n) = none := by rfl

theorem boundary (n : Nat) (l : Bits) :
    (pad true n (false::l)).getD n false = false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pad_s]; exact ih

theorem inside (n : Nat) (l : Bits) :
    (pad true (n+2) l).getD n false = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n+1+2=n+2+1 by omega,pad_s]
    exact ih

theorem distinct (n : Nat) (big : 8 ≤ n) : beginAt n ≠ beginAt (n+2) := by
  intro eq
  have h := congrArg (fun x : Whole => x.2 (Int.negSucc (n-3))) eq
  change (pad true (n-2-2+1) [false,false,false,false]).getD (n-3) false =
    (pad true (n+2-2-2+1) [false,false,false,false]).getD (n-3) false at h
  rw [show n-2-2+1=n-3 by omega,show n+2-2-2+1=(n-3)+2 by omega,boundary,inside] at h
  contradiction

theorem certified : Certified machine := by
  refine wholeRows machine (fun k => beginAt (4+2*k)) 2 177 ?_ (by decide) openRow ?_
  · intro j hj
    have t : j=0 ∨ j=1 := by omega
    rcases t with rfl|rfl
    · exact ⟨2,2,by decide,by decide,rfl⟩
    · exact ⟨3,3,by decide,by decide,rfl⟩
  intro k lk
  have ev : Even (4+2*k) := ⟨k+2,by omega⟩
  rcases visit (4+2*k) (by omega) ev with ⟨no,t,path⟩|⟨ok,travel⟩
  · exact Or.inl ⟨no,t,_,path,halted _⟩
  rw [show 4+2*(k+1)=4+2*k+2 by omega]
  exact Or.inr ⟨ok,distinct _ (by omega),travel⟩

end ZeroStart.Glory

theorem Conjectures.Goldbach.TmGoldbach17BlankSearch : (by
  exact (
    let Config := Fin 17 × (ℤ → Bool)
    let Move := Bool × Bool × Fin 17
    let Row := Option Move × Option Move
    let bad := fun (n : ℕ) =>
      4 ≤ n ∧ Even n ∧
        ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n
    ∃ M : Fin 17 → Row,
      let step := fun (c : Config) =>
        let row := M c.1
        ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
          let displacement : ℤ := if right then 1 else -1
          (q, fun i =>
            let j := i + displacement
            if j = 0 then bit else c.2 j)
      let initial : Config := (0, fun _ => false)
      let run := fun (t : ℕ) =>
        Nat.rec (motive := fun _ => Option Config) (some initial)
          (fun _ previous => previous.bind step) t
      let haltAt := fun (t : ℕ) =>
        ∃ c : Config, run t = some c ∧ step c = none
      ((∃ t : ℕ, haltAt t) ↔ (∃ n : ℕ, bad n)) ∧
      (∀ t : ℕ, haltAt t → ∃ n : ℕ, bad n ∧ n ≤ 2 * t + 4)
  )) := by
  exact ⟨ZeroStart.Glory.machine, ZeroStart.Glory.certified⟩
