import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Group.Nat.Even

/- The fixed table and proof are adapted from the submitter's previously
   published research, skayla2007/goldbach-18-blank-halt, revision
   c5627fe6946be89b01ee2d66e1cf713eb698d798, with OpenAI Codex.
   Earlier references include the 19-state construction in Cryptids and
   the submitter's blank-tape cycle machine. See the cited repository's
   THIRD_PARTY_NOTICES.md for authorship and sources. -/

namespace GB18FixedTape

inductive State
  | A | B | C | D | E | F | G | H | I | J | K | L | M | N | O | P | Q | R
  deriving Repr, DecidableEq
abbrev Tape := List Bool

theorem rep_add (k m : Nat) (b : Bool) :
    List.replicate (k+m) b = List.replicate k b ++ List.replicate m b := by
  induction k with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add]
    exact congrArg (List.cons b) ih

def ones (k : Nat) (r : Tape) := List.replicate k true ++ r
def zeros (k : Nat) (r : Tape) := List.replicate k false ++ r
theorem join (a b : Nat) (r : Tape) :
    ones a (ones b r) = ones (a+b) r := by simp only [ones, rep_add, List.append_assoc]
theorem one (k : Nat) (r : Tape) :
    ones (k+1) r = true :: ones k r := by simp [ones, List.replicate_succ]
theorem zeroEnd (k : Nat) (r : Tape) :
    zeros k (false :: r) = zeros (k+1) r := by simp [zeros, rep_add]

theorem divides (e t : Nat) : e+1 ∣ e+t+2 ↔ t % (e+1) = e := by
  rw [Nat.dvd_iff_mod_eq_zero, show e+t+2 = e+1+(t+1) by omega,
    Nat.add_mod_left, ← Nat.mod_add_mod t (e+1) 1]
  have h := Nat.mod_lt t (show 0 < e+1 by omega)
  by_cases edge : t % (e+1) = e
  · rw [edge, Nat.mod_self]; exact iff_of_true rfl rfl
  rw [Nat.mod_eq_of_lt (show t % (e+1)+1 < e+1 by omega)]
  exact iff_of_false (Nat.succ_ne_zero _) edge

def IsPrime (n : Nat) := 2 ≤ n ∧ ∀ d, 2 ≤ d → d < n → ¬ d ∣ n
def HasPair (n : Nat) := ∃ a b, IsPrime a ∧ IsPrime b ∧ a+b = n
def Goldbach := ∀ k : Nat, HasPair (2*k+4)

end GB18FixedTape

namespace GB18FixedTape.IntegerTape
open GB18FixedTape (State Tape)

inductive Direction where
  | left | right

structure Action where
  write : Bool
  move : Direction
  nextState : State

structure Machine where
  state : State
  head : Int
  cell : Int → Bool

def move (a : Action) (h : Int) : Int :=
  match a.move with
  | .left => h-1
  | .right => h+1

def perform (m : Machine) (a : Action) : Machine :=
  ⟨a.nextState, move a m.head, fun i => if i = m.head then a.write else m.cell i⟩

def read (l : Tape) : Nat → Bool
  | 0 => l.headD false
  | n+1 => read l.tail n

@[simp] theorem read_nil (n : Nat) : read [] n = false := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def symbol (l r : Tape) : Int → Bool
  | .ofNat n => read r n
  | .negSucc n => read l n

theorem left_cells (l r : Tape) (w : Bool) (z : Int) :
    symbol l.tail (l.headD false :: w :: r.tail) (z+1) =
      if z = 0 then w else symbol l r z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      rfl
  | negSucc n =>
    rw [ite_eq_right (by omega)]
    cases n with
    | zero => rfl
    | succ n =>
      rw [show Int.negSucc (n+1)+1 = Int.negSucc n by omega]
      rfl

theorem right_cells (l r : Tape) (w : Bool) (z : Int) :
    symbol (w :: l) r.tail (z-1) =
      if z = 0 then w else symbol l r z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [show Int.ofNat (n+1) - 1 = Int.ofNat n by
        change (n : Int) + 1 - 1 = (n : Int)
        omega]
      rfl
  | negSucc n =>
    rw [ite_eq_right (by omega), show Int.negSucc n - 1 = Int.negSucc (n+1) by omega]
    rfl

end GB18FixedTape.IntegerTape

namespace GB18FixedTape.Blank
inductive State
  | A | B | C | D | E | F | G | H | I | J | K | L | M | N | O | P | Q | R
  deriving Repr, DecidableEq
open GB18FixedTape.Blank.State
structure Config where
  state : State
  left : Tape
  right : Tape
  deriving Repr, DecidableEq

def leftRest : Tape → Tape
  | [] => [false,false]
  | _::xs => xs

def step (c : Config) : Option Config :=
  let tail := match c.right with | [] => [false] | _::z => z
  let goL := fun w s => some (Config.mk s (leftRest c.left)
    (c.left.headD false :: w :: tail))
  let goR := fun w s => some (Config.mk s (w :: c.left) c.right.tail)
  match c.state, c.right.headD false with
  | A, false => goR true K  | A, true => goR true A
  | B, false => goL false E  | B, true => goR false B
  | C, false => goL true B  | C, true => goR false C
  | D, false => goR true O  | D, true => goL true O
  | E, false => goL false G  | E, true => none
  | F, false => goL true M  | F, true => goR false F
  | G, false => goL true G  | G, true => goL false H
  | H, false => goL true H  | H, true => goL true I
  | I, false => goR false A  | I, true => goR true L
  | J, false => goR false J  | J, true => goR true R
  | K, false => goR false D  | K, true => goR true N
  | L, false => goR true F  | L, true => goR false L
  | M, false => goL false G  | M, true => goR true B
  | N, false => goR false B  | N, true => goR false N
  | O, false => goL true Q  | O, true => goR true M
  | P, false => goL false J  | P, true => goL true P
  | Q, false => goL false P  | Q, true => goL true Q
  | R, false => goL true P  | R, true => goR true C

def run (c : Config) : Nat → Option Config
  | 0 => some c
  | n+1 => (step c).bind (fun d => run d n)

def Goes (x y : Config) := ∃ t, run x t = some y

theorem run_add (c : Config) (a b : Nat) :
    run c (a+b) = (run c a).bind (fun d => run d b) := by
  induction a generalizing c with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add, run, run]
    cases step c with
    | none => rfl
    | some d => exact ih d

theorem chain {x y z : Config} {m n t : Nat}
    (h : run x m = some y) (g : run y n = some z) (time : m+n = t) :
    run x t = some z := by
  rw [← time, run_add, h]
  exact g

theorem Goes.trans {x y z : Config} (h : Goes x y) (g : Goes y z) : Goes x z := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := g
  exact ⟨_,chain ht hu rfl⟩

def lookL (s : State) (l r : Tape) : Config := ⟨s,leftRest l,l.headD false :: r⟩

theorem sweepR {s : State} {a b : Bool}
    (h : ∀ l r, step ⟨s,l,a::r⟩ = some ⟨s,b::l,r⟩)
    (k : Nat) (l r : Tape) :
    run ⟨s,l,List.replicate k a ++ r⟩ k = some ⟨s,List.replicate k b ++ l,r⟩ := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, run, h]
    simpa [rep_add] using ih (b::l)

theorem sweepL {s : State} {a b : Bool}
    (h : ∀ l r, step ⟨s,l,a::r⟩ = some (lookL s l (b::r)))
    (k : Nat) (l r : Tape) :
    run (lookL s (List.replicate k a ++ l) r) k =
      some (lookL s l (List.replicate k b ++ r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, run]
    change (step ⟨s,_,a::r⟩).bind _ = _
    rw [h]
    simpa [rep_add,leftRest] using ih (b::r)

def pair (p q : Nat) : Config :=
  ⟨B,zeros (p-1) [true,true,false,false,false],false::ones q [false]⟩

def seed : Config := ⟨A,[],[]⟩
def Halts (c : Config) := ∃ n, run c n = none
theorem boot : run seed 58 = some (pair 3 3) := by decide +kernel

def trial (e t : Nat) (l r : Tape) : Config :=
  ⟨B,zeros (e+1) (ones (t+2) (false::l)),false::r⟩

def pass (a b s t : Nat) (l r : Tape) : Config :=
  lookL I (ones t (false::l)) (ones s (false::ones b (false::ones a (false::r))))

theorem startPass (e t : Nat) (l r : Tape) :
    Goes (trial e t l r) (pass 0 e 1 t l r) := by
  have h := sweepL (s:=G) (a:=false) (b:=true) (fun _ _ => rfl)
    e (ones (t+2) (false::l)) (false::false::r)
  exact ⟨_,chain (m:=2) (by rfl) (chain h (n:=2) (by rfl) rfl) rfl⟩

theorem backToI (a b s t : Nat) (l r : Tape) :
    Goes ⟨M,zeros b (true :: zeros s (ones (t+1) (false::l))),
          false :: ones a (false::r)⟩ (pass a b (s+1) t l r) := by
  have g := sweepL (s:=G) (a:=false) (b:=true) (fun _ _ => rfl)
    b (true::zeros s (ones (t+1) (false::l))) (false::ones a (false::r))
  have h := sweepL (s:=H) (a:=false) (b:=true) (fun _ _ => rfl)
    s (ones (t+1) (false::l)) (false::ones b (false::ones a (false::r)))
  exact ⟨_,chain (m:=1) (by rfl) (chain g (chain (m:=1) (by rfl)
    (chain h (n:=1) (by rfl) rfl) rfl) rfl) rfl⟩

theorem shiftMark (a b s t : Nat) (l r : Tape) :
    Goes (pass a (b+1) s (t+1) l r) (pass (a+1) b (s+1) t l r) := by
  have u := sweepR (s:=L) (a:=true) (b:=false) (fun _ _ => rfl)
    s (ones (t+1) (false::l)) (false::ones (b+1) (false::ones a (false::r)))
  have v := sweepR (s:=F) (a:=true) (b:=false) (fun _ _ => rfl)
    (b+1) (true::zeros s (ones (t+1) (false::l))) (false::ones a (false::r))
  apply Goes.trans _ (backToI (a+1) b s t l r)
  exact ⟨_,chain (m:=1) (by rfl) (chain u (chain (m:=1) (by rfl)
    (chain v (n:=1) (by rfl) rfl) rfl) rfl) rfl⟩

theorem wrapMark (a s t : Nat) (l r : Tape) :
    Goes (pass a 0 s (t+1) l r) (pass 0 a (s+1) t l r) := by
  have u := sweepR (s:=L) (a:=true) (b:=false) (fun _ _ => rfl)
    s (ones (t+1) (false::l)) (false::false::ones a (false::r))
  have v := sweepR (s:=B) (a:=true) (b:=false) (fun _ _ => rfl)
    a (false::true::zeros s (ones (t+1) (false::l))) (false::r)
  change run _ a = some ⟨B,zeros a (false::true::zeros s (ones (t+1) (false::l))),_⟩ at v
  rw [zeroEnd] at v
  have next : Goes ⟨E,zeros a (true :: zeros s (ones (t+1) (false::l))),
      false :: ones 0 (false::r)⟩ (pass 0 a (s+1) t l r) := by
    obtain ⟨n,h⟩ := backToI 0 a s t l r
    cases n with
    | zero => have no := congrArg (Option.map Config.state) h; change some M = some I at no; contradiction
    | succ k => exact ⟨k+1,h⟩
  apply Goes.trans _ next
  exact ⟨_,chain (m:=1) (by rfl) (chain u (chain (m:=4) (by rfl)
    (chain v (n:=1) (by rfl) rfl) rfl) rfl) rfl⟩

theorem manyPass (e i t : Nat) (l r : Tape) :
    Goes (pass 0 e 1 (t+i) l r)
      (pass (i % (e+1)) (e-i % (e+1)) (i+1) t l r) := by
  induction i generalizing t with
  | zero => simp [Goes]; exact ⟨0,rfl⟩
  | succ i ih =>
    rw [show t+(i+1) = (t+1)+i by omega]
    apply (ih (t+1)).trans
    have hi := Nat.mod_lt i (show 0 < e+1 by omega)
    rw [← Nat.mod_add_mod i (e+1) 1]
    by_cases edge : i % (e+1) = e
    · rw [edge, Nat.sub_self, Nat.mod_self, Nat.sub_zero]
      exact wrapMark _ _ _ _ _
    rw [Nat.mod_eq_of_lt (show i % (e+1)+1 < e+1 by omega),
      show e-i % (e+1) = e-(i % (e+1)+1)+1 by omega]
    exact shiftMark _ _ _ _ _ _

theorem finishPass (e t : Nat) (l r : Tape) :
    Goes (trial e t l r) (pass (t % (e+1)) (e-t % (e+1)) (t+1) 0 l r) := by
  have h := manyPass e t 0 l r
  rw [Nat.zero_add] at h
  exact (startPass e t l r).trans h

theorem exitPass (a s : Nat) (l r : Tape) :
    Goes (pass a 0 s 0 l r) ⟨D, false :: ones (s+1) (false::l), ones a (false::r)⟩ := by
  have h := sweepR (s:=A) (a:=true) (b:=true) (fun _ _ => rfl)
    s (false::l) (false::false::ones a (false::r))
  exact ⟨_,chain (m:=1) (by rfl) (chain h (n:=2) (by rfl) rfl) rfl⟩

theorem nextTrial (a b s : Nat) (l r : Tape) :
    Goes (pass a (b+1) s 0 l r) (trial (a+b) s l r) := by
  have h := sweepR (s:=A) (a:=true) (b:=true) (fun _ _ => rfl)
    s (false::l) (false::ones (b+1) (false::ones a (false::r)))
  have g := sweepR (s:=N) (a:=true) (b:=false) (fun _ _ => rfl)
    b (ones (s+2) (false::l)) (false::ones a (false::r))
  have f := sweepR (s:=B) (a:=true) (b:=false) (fun _ _ => rfl)
    a (zeros (b+1) (ones (s+2) (false::l))) (false::r)
  change run _ a = some ⟨B,zeros a (zeros (b+1) (ones (s+2) (false::l))),_⟩ at f
  have combine (x y : Nat) (v : Tape) : zeros x (zeros y v) = zeros (x+y) v := by
    simp only [zeros, rep_add, List.append_assoc]
  rw [combine] at f
  exact ⟨_,chain (m:=1) (by rfl) (chain h (chain (m:=2) (by rfl)
    (chain g (chain (m:=1) (by rfl) f rfl) rfl) rfl) rfl) rfl⟩

theorem trials (e t n : Nat) (eq : e+t+2 = n)
    (tested : ∀ d, e+1 < d → d < n → ¬ d ∣ n) (l r : Tape) :
    ∃ u a, u+a = n ∧ (a=0 ↔ IsPrime n) ∧
      Goes (trial e t l r) ⟨D,false::ones u (false::l),ones a (false::r)⟩ := by
  induction e generalizing t with
  | zero =>
    have h := finishPass 0 t l r
    rw [show t % (0+1) = 0 from Nat.mod_one t] at h
    exact ⟨t+2,0,by omega,iff_of_true rfl ⟨by omega,fun d ge lt => tested d (by omega) lt⟩,
      h.trans (exitPass 0 (t+1) l r)⟩
  | succ e ih =>
    have h := finishPass (e+1) t l r
    by_cases edge : t % (e+1+1) = e+1
    · rw [edge, Nat.sub_self] at h
      have no : ¬ IsPrime n := by
        intro hp
        apply hp.2 (e+1+1) (by omega) (by omega)
        rw [← eq]
        exact (divides _ _).mpr edge
      exact ⟨t+2,e+1,by omega,iff_of_false (by omega) no,h.trans (exitPass _ _ _ _)⟩
    have next : ∀ d, e+1 < d → d < n → ¬ d ∣ n := by
      intro d gt lt
      by_cases hd : d = e+1+1
      · rw [hd, ← eq, divides]; exact edge
      exact tested d (by omega) lt
    have rem := Nat.mod_lt t (show 0 < e+1+1 by omega)
    have move := nextTrial (t % (e+1+1)) (e-t % (e+1+1)) (t+1) l r
    rw [show t % (e+1+1)+(e-t % (e+1+1)) = e by omega] at move
    rw [show e+1-t % (e+1+1) = (e-t % (e+1+1))+1 by omega] at h
    obtain ⟨u,a,sz,p,g⟩ := ih (t+1) (by omega) next
    exact ⟨u,a,sz,p,h.trans (move.trans g)⟩

theorem rewind (u a : Nat) (l r : Tape) :
    Goes ⟨D,false::ones u (false::l),ones (a+1) r⟩
      (lookL P l (false :: ones (u+1+(a+1)) r)) := by
  have g := sweepL (s:=Q) (a:=true) (b:=true) (fun _ _ => rfl)
    u (false::l) (true::ones (a+1) r)
  rw [show u+1+(a+1)=u+(a+2) by omega, ← join u (a+2) r]
  exact ⟨_,chain (m:=2) (by rfl) (chain g (n:=1) (by rfl) rfl) rfl⟩

def Result (c : Config) (n : Nat) (l r : Tape) :=
    (IsPrime n ∧ Goes c ⟨D,false::ones n (false::l),false::r⟩) ∨
    (¬ IsPrime n ∧ Goes c (lookL P l (false::ones (n+1) (false::r))))

theorem check (e t n : Nat) (eq : e+t+2 = n) (ht : t ≤ 1) (l r : Tape) :
    Result (trial e t l r) n l r := by
  have skipped : ∀ d, e+1 < d → d < n → ¬ d ∣ n := by
    intro d gt lt hd
    have h : d ∣ n-d := Nat.dvd_sub hd (Nat.dvd_refl d)
    have := Nat.le_of_dvd (by omega) h
    omega
  obtain ⟨u,a,sz,prime,path⟩ := trials e t n eq skipped l r
  cases a with
  | zero =>
    rw [show u=n by omega] at path
    exact Or.inl ⟨prime.mp rfl,path⟩
  | succ a =>
    have g := rewind u a l (false::r)
    rw [show u+1+(a+1)=n+1 by omega] at g
    exact Or.inr ⟨fun hp => Nat.succ_ne_zero _ (prime.mpr hp),path.trans g⟩

def home (p q : Nat) : Config :=
  ⟨J,[false],false :: false :: ones p (false::ones q [false])⟩

theorem advance (p q : Nat) (hp : 1 ≤ p) :
    Goes (home (p+2) q) (pair p (q+1)) := by
  obtain ⟨i,rfl⟩ : ∃ i, p=i+1 := ⟨p-1,by omega⟩
  have h := sweepR (s:=C) (a:=true) (b:=false) (fun _ _ => rfl)
    (i+1) [true,true,false,false,false] (false::ones q [false])
  exact ⟨_,chain (m:=4) (by rfl) (chain h (n:=1) (by rfl) rfl) rfl⟩

theorem leftBad (p q : Nat) (hp : 2 ≤ p) :
    Goes (lookL P [false,false] (false::ones (p+1) (false::ones q [false])))
      (pair (p-1) (q+1)) := by
  have h := advance (p-1) q (by omega)
  rw [show p-1+2=p+1 by omega] at h
  exact Goes.trans (y:=home (p+1) q) ⟨2,rfl⟩ h

theorem rightEntry (p e : Nat) :
    Goes ⟨D,false::ones p [false,false,false],false::ones (e+3) [false]⟩
        (trial e 1 (ones p [false,false,false]) []) := by
  have g := sweepR (s:=B) (a:=true) (b:=false) (fun _ _ => rfl)
    (e+1) (true::true::true::false::ones p [false,false,false]) [false]
  exact ⟨_,chain (m:=3) (by rfl) g rfl⟩

theorem homeRight (p q : Nat) :
    Goes (lookL P (ones p [false,false,false]) (false::ones q [false]))
         (home p q) := by
  have g := sweepL (s:=P) (a:=true) (b:=true) (fun _ _ => rfl)
    p [false,false,false] (false::ones q [false])
  exact ⟨_,chain g (n:=1) (by rfl) rfl⟩

theorem rightBad (p q : Nat) (hp : 3 ≤ p) :
    Goes (lookL P (ones p [false,false,false]) (false::ones (q+1) [false]))
         (pair (p-2) (q+2)) := by
  have h := advance (p-2) (q+1) (by omega)
  rw [show p-2+2=p by omega] at h
  exact (homeRight p (q+1)).trans h

theorem reset (p q : Nat) (hp : 2 ≤ p) :
    Goes ⟨D,false::ones q (false::ones p [false,false,false]),[false]⟩
         (pair (p+q-1) 3) := by
  have g := sweepL (s:=P) (a:=true) (b:=true) (fun _ _ => rfl)
    q (false::ones p [false,false,false]) [false,true,true,false]
  have f := sweepL (s:=P) (a:=true) (b:=true) (fun _ _ => rfl)
    p [false,false,false] (true::ones q [false,true,true,false])
  have ret : Goes (lookL P [false,false,false]
      (ones p (true::ones q [false,true,true,false]))) (pair (p+q-1) 3) := by
    have a := advance (p+q-1) 2 (by omega)
    rw [show p+q-1+2=p+(q+1) by omega] at a
    change Goes _ (pair (p+q-1) (2+1))
    have y : Goes (lookL P [false,false,false]
        (ones (p+(q+1)) [false,true,true,false])) (home (p+(q+1)) 2) := ⟨1,rfl⟩
    rw [← join p (q+1)] at y
    exact y.trans a
  obtain ⟨i,rfl⟩ : ∃ i, p=i+1 := ⟨p-1,by omega⟩
  exact Goes.trans (y:=_) ⟨_,chain (m:=4) (by rfl) (chain g
    (chain (m:=3) (by rfl) f rfl) rfl) rfl⟩ ret

theorem boundary (q : Nat) : run (pair 1 q) 2 = none := by rfl

theorem testPair (p q : Nat) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (IsPrime p ∧ IsPrime q ∧ Goes (pair p q) (pair (p+q-1) 3)) ∨
    (¬ (IsPrime p ∧ IsPrime q) ∧
      ∃ a, 1 ≤ a ∧ a ≠ 2 ∧ a < p ∧ (a+1=p ∨ (IsPrime p ∧ a+2=p)) ∧
        Goes (pair p q) (pair a (p+q-a))) := by
  have left : Result (pair p q) p [false,false] (ones q [false]) := by
    obtain ⟨i,rfl⟩ : ∃ i, p=i+2 := ⟨p-2,by omega⟩
    exact check i 0 (i+2) rfl (by omega) _ _
  have right : Result ⟨D,false::ones p [false,false,false],false::ones q [false]⟩
      q (ones p [false,false,false]) [] := by
    obtain ⟨j,rfl⟩ : ∃ j, q=j+3 := ⟨q-3,by omega⟩
    have start := rightEntry p j
    rcases check j 1 (j+3) rfl (by omega) (ones p [false,false,false]) [] with h | h
    · exact Or.inl ⟨h.1,start.trans h.2⟩
    · exact Or.inr ⟨h.1,start.trans h.2⟩
  rcases left with ⟨l,path⟩ | ⟨no,path⟩
  · rcases right with ⟨r,endR⟩ | ⟨no,endR⟩
    · exact Or.inl ⟨l,r,path.trans (endR.trans (reset p q (by omega)))⟩
    · have ne : p ≠ 4 := by
        intro eq
        exact l.2 2 (by omega) (by omega) (by rw [eq]; decide)
      refine Or.inr ⟨fun yes => no yes.2,p-2,by omega,by omega,by omega,
        Or.inr ⟨l,by omega⟩,?_⟩
      rw [show p+q-(p-2)=q+2 by omega]
      exact path.trans (endR.trans (rightBad p q hp))
  · have ne : p ≠ 3 := by
      rintro rfl
      exact no ⟨by omega,fun d h h' => by rw [show d=2 by omega]; decide⟩
    refine Or.inr ⟨fun yes => no yes.1,p-1,by omega,by omega,by omega,Or.inl (by omega),?_⟩
    rw [show p+q-(p-1)=q+1 by omega]
    exact path.trans (leftBad p q (by omega))

def Available (p q : Nat) :=
  ∃ a b, IsPrime a ∧ IsPrime b ∧ a+b = p+q ∧ a ≤ p

theorem oddPrime (a : Nat) (h : IsPrime a) (ha : 3 ≤ a) : a % 2 = 1 := by
  apply Decidable.byContradiction
  intro hh
  exact h.2 2 (by omega) (by omega) ((Nat.dvd_iff_mod_eq_zero).mpr (by omega))

theorem search (p q : Nat) (hp : 1 ≤ p) (ne : p ≠ 2) (hq : 3 ≤ q)
    (even : (p+q) % 2 = 0) :
    (Available p q ∧ Goes (pair p q) (pair (p+q-1) 3)) ∨
    (¬ Available p q ∧ Halts (pair p q)) := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    by_cases last : p = 1
    · subst p
      refine Or.inr ⟨?_,2,boundary q⟩
      rintro ⟨a,b,⟨ha,_⟩,_,_,le⟩
      omega
    rcases testPair p q (by omega) hq with ⟨l,r,g⟩ | ⟨no,a,ha,n2,lt,d,g⟩
    · exact Or.inl ⟨⟨_,_,l,r,rfl,Nat.le_refl _⟩,g⟩
    rcases ih a lt (p+q-a) ha n2 (by omega) (by omega) with h | h
    · obtain ⟨⟨u,v,hu,hv,e,le⟩,path⟩ := h
      rw [show a+(p+q-a)=p+q by omega] at path
      exact Or.inl ⟨⟨u,v,hu,hv,by omega,by omega⟩, g.trans path⟩
    · obtain ⟨na,k,hk⟩ := h
      obtain ⟨j,hj⟩ := g
      refine Or.inr ⟨?_, j+k, by rw [run_add, hj]; exact hk⟩
      rintro ⟨u,v,hu,hv,e,le⟩
      have diff : u ≠ p := by
        intro he
        have he' : v = q := by omega
        exact no ⟨he ▸ hu, he' ▸ hv⟩
      apply na
      refine ⟨u,v,hu,hv,by omega,?_⟩
      rcases d with d | ⟨prime,d⟩
      · omega

      apply Decidable.byContradiction
      intro gt
      have ho := oddPrime _ prime (by omega)
      have vo := oddPrime v hv (by omega)
      omega

def stage (n : Nat) := pair (n-3) 3

theorem stageStep (n : Nat) (big : 6 ≤ n) (evenSum : n % 2 = 0) :
    (HasPair n ∧ ∃ t, 0 < t ∧ run (stage n) t = some (stage (n+2))) ∨
    (¬ HasPair n ∧ Halts (stage n)) := by
  unfold stage
  rw [show n+2-3=n-1 by omega]
  rcases search (n-3) 3 (by omega) (by omega) (by omega) (by omega) with h | h
  · obtain ⟨⟨a,b,ha,hb,e,_⟩,t,ht⟩ := h
    rw [show n-3+3 = n by omega] at ht
    refine Or.inl ⟨⟨a,b,ha,hb,by omega⟩,t,?_,ht⟩
    cases t with
    | zero =>
      have len := congrArg (fun c => c.map (fun d => d.left.length)) ht
      simp [pair,run,zeros] at len
      omega
    | succ => omega
  · refine Or.inr ⟨?_, h.2⟩
    rintro ⟨a,b,ha,hb,e⟩
    by_cases le : a ≤ n-3
    · exact h.1 ⟨a,b,ha,hb,by omega,le⟩
    · exact h.1 ⟨b,a,hb,ha,by omega,by omega⟩

theorem preserve {c d : Config} {t : Nat} (path : run c t = some d) :
    Halts c ↔ Halts d := by
  constructor
  · rintro ⟨n,hn⟩
    have le : t ≤ n := by
      by_cases lt : t ≤ n
      · exact lt
      rw [show t = n+(t-n) by omega, run_add, hn] at path
      contradiction
    rw [show n = t+(n-t) by omega, run_add, path] at hn
    exact ⟨n-t, hn⟩
  · rintro ⟨n,hn⟩
    refine ⟨t+n, ?_⟩
    rw [run_add, path]
    exact hn

theorem lane (n : Nat) (big : 6 ≤ n) (evenSum : n % 2 = 0) :
    Halts (stage n) ↔ ∃ k, ¬ HasPair (n+2*k) := by
  constructor
  · rintro ⟨t,halt⟩
    induction t using Nat.strongRecOn generalizing n with
    | ind t ih =>
      rcases stageStep n big evenSum with ⟨_,s,pos,path⟩ | ⟨bad,_⟩
      · have le : s ≤ t := by
          by_cases h : s ≤ t
          · exact h
          rw [show s = t+(s-t) by omega, run_add, halt] at path
          contradiction
        rw [show t = s+(t-s) by omega, run_add, path] at halt
        obtain ⟨j,bad⟩ := ih (t-s) (by omega) (n+2) (by omega) (by omega) halt
        refine ⟨j+1,?_⟩
        rw [show n+2*(j+1) = n+2+2*j by omega]
        exact bad
      · exact ⟨0,bad⟩
  · rintro ⟨k,bad⟩
    induction k generalizing n with
    | zero =>
      rcases stageStep n big evenSum with good | no
      · exact False.elim (bad good.1)
      · exact no.2
    | succ k ih =>
      rcases stageStep n big evenSum with ⟨_,s,_,path⟩ | ⟨_,done⟩
      · apply (preserve path).mpr
        apply ih (n+2) (by omega) (by omega)
        rw [show n+2+2*k = n+2*(k+1) by omega]
        exact bad
      · exact done

end GB18FixedTape.Blank

namespace GB18FixedTape.Blank.Physical
open GB18FixedTape.IntegerTape (Action Machine perform move symbol left_cells right_cells)
abbrev Label := GB18FixedTape.State
def project : Blank.State → Label
  | .A => .A
  | .B => .B
  | .C => .C
  | .D => .D
  | .E => .E
  | .F => .F
  | .G => .G
  | .H => .H
  | .I => .I
  | .J => .J
  | .K => .K
  | .L => .L
  | .M => .M
  | .N => .N
  | .O => .O
  | .P => .P
  | .Q => .Q
  | .R => .R

def rule : Label → Bool → Option Action
  | .A, false => some ⟨true, .right, .K⟩
  | .A, true => some ⟨true, .right, .A⟩
  | .B, false => some ⟨false, .left, .E⟩
  | .B, true => some ⟨false, .right, .B⟩
  | .C, false => some ⟨true, .left, .B⟩
  | .C, true => some ⟨false, .right, .C⟩
  | .D, false => some ⟨true, .right, .O⟩
  | .D, true => some ⟨true, .left, .O⟩
  | .E, false => some ⟨false, .left, .G⟩
  | .E, true => none
  | .F, false => some ⟨true, .left, .M⟩
  | .F, true => some ⟨false, .right, .F⟩
  | .G, false => some ⟨true, .left, .G⟩
  | .G, true => some ⟨false, .left, .H⟩
  | .H, false => some ⟨true, .left, .H⟩
  | .H, true => some ⟨true, .left, .I⟩
  | .I, false => some ⟨false, .right, .A⟩
  | .I, true => some ⟨true, .right, .L⟩
  | .J, false => some ⟨false, .right, .J⟩
  | .J, true => some ⟨true, .right, .R⟩
  | .K, false => some ⟨false, .right, .D⟩
  | .K, true => some ⟨true, .right, .N⟩
  | .L, false => some ⟨true, .right, .F⟩
  | .L, true => some ⟨false, .right, .L⟩
  | .M, false => some ⟨false, .left, .G⟩
  | .M, true => some ⟨true, .right, .B⟩
  | .N, false => some ⟨false, .right, .B⟩
  | .N, true => some ⟨false, .right, .N⟩
  | .O, false => some ⟨true, .left, .Q⟩
  | .O, true => some ⟨true, .right, .M⟩
  | .P, false => some ⟨false, .left, .J⟩
  | .P, true => some ⟨true, .left, .P⟩
  | .Q, false => some ⟨false, .left, .P⟩
  | .Q, true => some ⟨true, .left, .Q⟩
  | .R, false => some ⟨true, .left, .P⟩
  | .R, true => some ⟨true, .right, .C⟩

def step (m : Machine) : Option Machine :=
  (rule m.state (m.cell m.head)).map (perform m)
def run (m : Machine) : Nat → Option Machine
  | 0 => some m
  | t+1 => (step m).bind (fun d => run d t)
def seed : Machine := ⟨.A,0,fun _ => false⟩

def embed (h : Int) (c : Blank.Config) : Machine :=
  ⟨project c.state,h,fun i => symbol c.left c.right (i-h)⟩

def rest : Tape → Tape
  | [] => [false]
  | _::t => t

theorem padded (l r : Tape) (w : Bool) (z : Int) :
    symbol (leftRest l) (l.headD false :: w :: rest r) (z+1) =
      if z = 0 then w else symbol l r z := by
  rw [← left_cells l r w]
  generalize z+1 = x
  cases x with
  | negSucc n =>
    cases l with
    | cons => rfl
    | nil => match n with | 0 => rfl | 1 => rfl | _+2 => rfl
  | ofNat n =>
    cases r with
    | cons => rfl
    | nil =>
      match n with
      | 0 => rfl
      | 1 => rfl
      | n+2 => cases n <;> rfl

theorem left (l r : Tape) (s t : Blank.State) (w : Bool) (h : Int) :
    perform (embed h ⟨s,l,r⟩) ⟨w,.left,project t⟩ =
      embed (h-1) ⟨t,leftRest l,l.headD false :: w :: rest r⟩ := by
  simp only [perform,embed,move,Machine.mk.injEq,true_and]
  funext i
  rw [show i-(h-1) = i-h+1 by omega,padded]
  simp only [Int.sub_eq_zero]
  rfl
theorem right (l r : Tape) (s t : Blank.State) (w : Bool) (h : Int) :
    perform (embed h ⟨s,l,r⟩) ⟨w,.right,project t⟩ =
      embed (h+1) ⟨t,w :: l,r.tail⟩ := by
  simp only [perform,embed,move,Machine.mk.injEq,true_and]
  funext i
  rw [show i-(h+1) = i-h-1 by omega,right_cells]
  simp only [Int.sub_eq_zero]
  rfl

theorem simulation (h : Int) (c : Blank.Config) :
    (∃ d j, Blank.step c = some d ∧ step (embed h c) = some (embed j d)) ∨
    (Blank.step c = none ∧ step (embed h c) = none) := by
  obtain ⟨s,l,r⟩ := c
  rw [step]
  have head : (embed h ⟨s,l,r⟩).cell (embed h ⟨s,l,r⟩).head = r.headD false := by
    change symbol l r (h-h) = _
    rw [Int.sub_self]
    rfl
  rw [head]
  unfold Blank.step
  dsimp only
  cases s <;> cases r.headD false
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .A .K true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .A .A true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .B .E false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .B .B false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .C .B true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .C .C false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .D .O true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .D .O true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .E .G false h)⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .F .M true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .F .F false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .G .G true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .G .H false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .H .H true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .H .I true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .I .A false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .I .L true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .J .J false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .J .R true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .K .D false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .K .N true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .L .F true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .L .L false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .M .G false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .M .B true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .N .B false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .N .N false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .O .Q true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .O .M true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .P .J false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .P .P true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .Q .P false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .Q .Q true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .R .P true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .R .C true h)⟩

theorem liftRun (t : Nat) (c : Blank.Config) (h : Int) :
    (∃ d j, Blank.run c t = some d ∧ run (embed h c) t = some (embed j d)) ∨
    (Blank.run c t = none ∧ run (embed h c) t = none) := by
  induction t generalizing c h with
  | zero => exact Or.inl ⟨_,_,rfl,rfl⟩
  | succ t ih =>
    rcases simulation h c with ⟨x,y,e,z⟩ | ⟨e,z⟩
    · rw [run,Blank.run,z,e]
      exact ih x y
    · rw [run,Blank.run,z,e]
      exact Or.inr ⟨rfl,rfl⟩

theorem blank : embed 0 Blank.seed = seed := by
  simp only [embed,Blank.seed,seed,Machine.mk.injEq]
  refine ⟨rfl,True.intro,?_⟩
  funext i
  rw [Int.sub_zero]
  cases i <;> simp [symbol]

theorem same_halt (t : Nat) : run seed t = none ↔ Blank.run Blank.seed t = none := by
  have e := liftRun t Blank.seed 0
  rw [blank] at e
  rcases e with ⟨d,j,c,p⟩ | ⟨c,p⟩ <;> simp [c,p]

def Halts := ∃ t, run seed t = none

def Stop (m : Machine) := m.state = .E ∧ m.cell m.head = true

theorem stop (m : Machine) : step m = none ↔ Stop m := by
  unfold Stop step
  cases m.state <;> cases m.cell m.head <;> simp [rule]

theorem run_add (c : Machine) (a b : Nat) :
    run c (a+b) = (run c a).bind (fun d => run d b) := by
  induction a generalizing c with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add,run,run]
    cases step c with
    | none => rfl
    | some d => exact ih d

theorem stop_iff_halts : (∃ t m, run seed t = some m ∧ Stop m) ↔ Halts := by
  constructor
  · rintro ⟨t,m,ht,st⟩
    refine ⟨t+1,?_⟩
    rw [run_add,ht]
    change run m 1 = none
    rw [run,(stop m).mpr st]
    rfl
  · rintro ⟨t,ht⟩
    induction t with
    | zero => contradiction
    | succ t ih =>
      rw [run_add] at ht
      cases g : run seed t with
      | none => exact ih g
      | some m =>
        rw [g] at ht
        refine ⟨t,m,g,(stop m).mp ?_⟩
        change run m 1 = none at ht
        rw [run] at ht
        cases e : step m with
        | none => rfl
        | some d => rw [e] at ht; contradiction

end GB18FixedTape.Blank.Physical

namespace GB18FixedTape.Blank

theorem two : IsPrime 2 := ⟨by omega,fun _ _ _ => by omega⟩
theorem four : HasPair 4 := ⟨2,2,two,two,rfl⟩

end GB18FixedTape.Blank

namespace GB18Fixed
open GB18FixedTape
open GB18FixedTape.IntegerTape (Machine)
open GB18FixedTape.Blank.Physical (rule run)

def initial : Machine := ⟨.A, 0, fun _ => false⟩

def StopsAt (t : Nat) : Prop :=
  ∃ m, run initial t = some m ∧ m.state = .E ∧ m.cell m.head = true

def Halts : Prop := ∃ t, StopsAt t

theorem halt_event : Halts ↔ Blank.Halts Blank.seed := by
  change (∃ t m, run Blank.Physical.seed t = some m ∧ Blank.Physical.Stop m) ↔ _
  rw [Blank.Physical.stop_iff_halts]
  exact exists_congr Blank.Physical.same_halt

open GB18FixedTape.Blank (four)

theorem halts_iff_counterexample :
    Halts ↔ ∃ n : Nat, 4 ≤ n ∧ n % 2 = 0 ∧
      ¬ ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧ p+q = n := by
  rw [halt_event,Blank.preserve Blank.boot]
  change Blank.Halts (Blank.stage 6) ↔ _
  rw [Blank.lane 6 (by decide) (by decide)]
  constructor
  · rintro ⟨k,bad⟩
    exact ⟨6+2*k,by omega,by omega,bad⟩
  · rintro ⟨n,ge,ev,bad⟩
    by_cases eq : n=4
    · subst n
      exact (bad four).elim
    refine ⟨(n-6)/2,?_⟩
    rw [show 6+2*((n-6)/2)=n by omega]
    exact bad

end GB18Fixed

namespace GB18Fixed.Relative
open GB18FixedTape
open GB18FixedTape.IntegerTape (Machine Action move perform)
open GB18FixedTape.Blank.Physical (rule)

abbrev Cfg := Fin 18 × (Int → Bool)
abbrev Move := Bool × Bool × Fin 18
abbrev Row := Option Move × Option Move
abbrev Program := Fin 18 → Row

def step (M : Program) (c : Cfg) : Option Cfg :=
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : Int := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)

def run (M : Program) (c : Cfg) (t : Nat) : Option Cfg :=
  Nat.rec (motive := fun _ => Option Cfg) (some c)
    (fun _ previous => previous.bind (step M)) t

def blank : Cfg := (0,fun _ => false)
def code : GB18FixedTape.State → Fin 18
  | .A => 0
  | .B => 1
  | .C => 2
  | .D => 3
  | .E => 4
  | .F => 5
  | .G => 6
  | .H => 7
  | .I => 8
  | .J => 9
  | .K => 10
  | .L => 11
  | .M => 12
  | .N => 13
  | .O => 14
  | .P => 15
  | .Q => 16
  | .R => 17

def table (i : Fin 18) : Row :=
  match i.val with
  | 0 => (some (true, true, 10), some (true, true, 0))
  | 1 => (some (false, false, 4), some (false, true, 1))
  | 2 => (some (true, false, 1), some (false, true, 2))
  | 3 => (some (true, true, 14), some (true, false, 14))
  | 4 => (some (false, false, 6), none)
  | 5 => (some (true, false, 12), some (false, true, 5))
  | 6 => (some (true, false, 6), some (false, false, 7))
  | 7 => (some (true, false, 7), some (true, false, 8))
  | 8 => (some (false, true, 0), some (true, true, 11))
  | 9 => (some (false, true, 9), some (true, true, 17))
  | 10 => (some (false, true, 3), some (true, true, 13))
  | 11 => (some (true, true, 5), some (false, true, 11))
  | 12 => (some (false, false, 6), some (true, true, 1))
  | 13 => (some (false, true, 1), some (false, true, 13))
  | 14 => (some (true, false, 16), some (true, true, 12))
  | 15 => (some (false, false, 9), some (true, false, 15))
  | 16 => (some (false, false, 15), some (true, false, 16))
  | _ => (some (true, false, 15), some (true, true, 2))

def encode (a : Action) : Move :=
  (a.write, (match a.move with | .left => false | .right => true), code a.nextState)

def view (c : Machine) : Cfg :=
  (code c.state,fun i => c.cell (c.head+i))

theorem cells (s : State) (b : Bool) :
    (if b then (table (code s)).2 else (table (code s)).1) =
      (rule s b).map encode := by
  cases s <;> cases b <;> rfl

theorem cancel (x y : Int) : x+y = x ↔ y = 0 :=
  ⟨fun e => Int.add_left_cancel (e.trans (Int.add_zero x).symm),
   fun e => by rw [e,Int.add_zero]⟩

theorem view_step (c : Machine) :
    step table (view c) = (Blank.Physical.step c).map view := by
  unfold step view Blank.Physical.step
  dsimp only
  simp only [Int.add_zero, cells]
  cases rule c.state (c.cell c.head) with
  | none => rfl
  | some a =>
    obtain ⟨w,d,s⟩ := a
    cases d <;> simp only [encode,Option.map,Bool.false_eq_true,ite_false,ite_true,
      perform,move,Option.some.injEq,Prod.mk.injEq,true_and] <;>
      funext i
    · simp only [Int.sub_eq_add_neg,Int.add_assoc,Int.add_comm (-1) i,cancel]
    · simp only [Int.add_assoc,Int.add_comm 1 i,cancel]

theorem view_run (m : Machine) (t : Nat) :
    run table (view m) t = (Blank.Physical.run m t).map view := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run table (view m) t).bind (step table) = _
    rw [ih,Blank.Physical.run_add]
    cases Blank.Physical.run m t with
    | none => rfl
    | some c =>
      change step table (view c) = (Blank.Physical.run c 1).map view
      rw [view_step,Blank.Physical.run]
      cases Blank.Physical.step c <;> rfl

def Halts := ∃ (t : Nat) (d : Cfg), run table blank t = some d ∧ step table d = none

theorem same : Halts ↔ GB18Fixed.Halts := by
  constructor
  · rintro ⟨t,d,g,h⟩
    change run table (view initial) t = _ at g
    rw [view_run] at g
    cases e : Blank.Physical.run initial t with
    | none => rw [e] at g; contradiction
    | some m =>
      rw [e] at g
      cases Option.some.inj g
      rw [view_step] at h
      exact ⟨t,m,e,(Blank.Physical.stop m).mp (by
        cases a : Blank.Physical.step m with
        | none => rfl
        | some x => rw [a] at h; contradiction)⟩
  · rintro ⟨t,m,h,s⟩
    refine ⟨t,view m,?_,?_⟩
    · change run table (view initial) t = _
      rw [view_run,h]; rfl
    · rw [view_step,(Blank.Physical.stop m).mpr s]; rfl

theorem halts_iff_counterexample :
    Halts ↔ ∃ n : Nat, 4 ≤ n ∧ n % 2=0 ∧ ¬ HasPair n :=
  same.trans GB18Fixed.halts_iff_counterexample

theorem prime (a : Nat) : IsPrime a ↔ Nat.Prime a := Nat.prime_def_lt'.symm

theorem even {n : Nat} : Even n ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨k,h⟩
    change n = k+k at h
    omega
  · intro h
    exact ⟨n/2, show n = n/2+n/2 by omega⟩

theorem explicit_eighteen :
    (∃ (t : Nat) (d : Fin 18 × (Int → Bool)),
      run table (0,fun _ => false) t = some d ∧ step table d = none) ↔
      ∃ n : ℕ, 4 ≤ n ∧ Even n ∧
        ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n := by
  change Halts ↔ _
  rw [halts_iff_counterexample]
  constructor
  · rintro ⟨n,ge,ev,bad⟩
    exact ⟨n,ge,even.mpr ev,fun p q h j e =>
      bad ⟨p,q,(prime p).mpr h,(prime q).mpr j,e⟩⟩
  · rintro ⟨n,ge,ev,bad⟩
    refine ⟨n,ge,even.mp ev,?_⟩
    rintro ⟨p,q,h,j,e⟩
    exact bad p q ((prime p).mp h) ((prime q).mp j) e

end GB18Fixed.Relative

theorem Conjectures.Goldbach.TmGoldbach18BlankHalt : (by
  exact (
    let Config := Fin 18 × (ℤ → Bool)
    let Move := Bool × Bool × Fin 18
    let Row := Option Move × Option Move
    let M : Fin 18 → Row := fun i =>
      match i.val with
      | 0 => (some (true, true, 10), some (true, true, 0))
      | 1 => (some (false, false, 4), some (false, true, 1))
      | 2 => (some (true, false, 1), some (false, true, 2))
      | 3 => (some (true, true, 14), some (true, false, 14))
      | 4 => (some (false, false, 6), none)
      | 5 => (some (true, false, 12), some (false, true, 5))
      | 6 => (some (true, false, 6), some (false, false, 7))
      | 7 => (some (true, false, 7), some (true, false, 8))
      | 8 => (some (false, true, 0), some (true, true, 11))
      | 9 => (some (false, true, 9), some (true, true, 17))
      | 10 => (some (false, true, 3), some (true, true, 13))
      | 11 => (some (true, true, 5), some (false, true, 11))
      | 12 => (some (false, false, 6), some (true, true, 1))
      | 13 => (some (false, true, 1), some (false, true, 13))
      | 14 => (some (true, false, 16), some (true, true, 12))
      | 15 => (some (false, false, 9), some (true, false, 15))
      | 16 => (some (false, false, 15), some (true, false, 16))
      | _ => (some (true, false, 15), some (true, true, 2))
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
    (∃ (t : ℕ) (c : Config), run t = some c ∧ step c = none) ↔
      (∃ n : ℕ, 4 ≤ n ∧ Even n ∧
        ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n)
  )) := by
  exact GB18Fixed.Relative.explicit_eighteen
