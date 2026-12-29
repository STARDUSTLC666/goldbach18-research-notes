import QueueBase
/-! The arithmetic test examines every ordered pair. Starting at q=2
covers odd and even targets. The two-sided guard permits any continuation
on the right, with an exact duration independent of that continuation. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace TM17.Queue
variable {n p q : ℕ}

def start (l r : Bits) := R (k:=16) 8 (false::l) r
def frame (n : ℕ) (r : Bits) :=
  false::true::false::zero (n-4) (true::false::one 3 (false::r))

theorem load (hn : 4≤n) (l r : Bits) :
    Go table n (start l (frame n r)) (point (n-2) 2 l r) := by
  obtain ⟨i,rfl⟩ : ∃ i,n=i+4 := ⟨n-4,by omega⟩
  let x := true::true::false::false::l
  let y := true::false::one 3 (false::r)
  have first : Go table 3 (start l (frame (i+4) r)) (R 13 x (zero i y)) := by
    cases i <;> rfl
  have scan := Go.sweepR (show act table 13 false=some (false,true,13) from rfl)
    i x y
  have last : Go table 1 (R 13 (zero i x) y) (point (i+4-2) 2 l r) := rfl
  exact ((first.plus scan).plus last).time (by omega)

/-- Successful blocks are retained on the left in reverse order. -/
def certificate (p q : ℕ) (l : Bits) := one (q+1) (false::back p l)

theorem accept (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go table (probe p q + Split.testTime q + 1) (point p q l r)
      (start (certificate p q l) r) := by
  have t := (test hq.two_le (back p l) r).2
  rw [(test hq.two_le l r).1.zero.mpr hq] at t
  have next : Go table 1 (gate q 0 (back p l) r) (start (certificate p q l) r) := by
    cases r <;> rfl
  exact ((leftPrime hp hq.two_le l r).plus t).plus next

theorem decline (hp : 2≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) :
    ∃ t, ∀ l r, Go table t (point p q l r) (point (p-1) (q+1) l r) := by
  by_cases a : p.Prime
  · exact ⟨rightCost p q, rightComposite a hq (fun b => bad ⟨a,b⟩)⟩
  exact ⟨leftCost p,leftComposite hp a q⟩

def Has (n : ℕ) : Prop := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n
def Maximal (n p q : ℕ) :=
  p.Prime ∧ q.Prime ∧ p+q=n ∧ ∀ a b : ℕ, a.Prime → b.Prime → a+b=n → a≤p

theorem found (hp : 2≤p) (hq : 2≤q) (yes : Has (p+q))
    (top : ∀ a b : ℕ, a.Prime → b.Prime → a+b=p+q → a≤p) :
    ∃ a b t, Maximal (p+q) a b ∧
      ∀ l r, Go table t (point p q l r) (start (certificate a b l) r) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases ok : p.Prime ∧ q.Prime
    · exact ⟨p,q,_,⟨ok.1,ok.2,rfl,top⟩,accept ok.1 ok.2⟩
    have smaller (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (e : a+b=p+q) : a≤p-1 := by
      have := top a b ha hb e
      by_contra! bigger
      exact ok ⟨(show a=p by omega) ▸ ha,(show b=q by omega) ▸ hb⟩
    have lo : 2≤p-1 := by
      obtain ⟨a,b,ha,hb,e⟩ := yes
      exact ha.two_le.trans (smaller a b ha hb e)
    have eq : p-1+(q+1)=p+q := by omega
    obtain ⟨a,b,t,m,g⟩ := ih (p-1) (by omega) (q:=q+1) lo (by omega)
      (by rw [eq];exact yes) (by rw [eq];exact smaller)
    rw [eq] at m
    obtain ⟨i,h⟩ := decline hp hq ok
    exact ⟨a,b,i+t,m,fun l r => (h l r).plus (g l r)⟩

theorem exhausted (hp : 1≤p) (hq : 2≤q) (no : ¬Has (p+q)) :
    ∃ t, ∀ l r, Go table t (point p q l r) (point 1 (p+q-1) l r) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases d : p=1
    · subst p
      rw [show 1+q-1=q by omega]
      exact ⟨0,fun _ _ => Go.refl _ _⟩
    have eq : p-1+(q+1)=p+q := by omega
    obtain ⟨t,h⟩ := decline (show 2≤p by omega) hq
      (fun k => no ⟨p,q,k.1,k.2,rfl⟩)
    obtain ⟨i,g⟩ := ih (p-1) (by omega) (q:=q+1) (by omega) (by omega)
      (by rw [eq];exact no)
    rw [eq] at g
    exact ⟨t+i,fun l r => (h l r).plus (g l r)⟩

theorem rowYes (hn : 4≤n) (yes : Has n) :
    ∃ a b t, Maximal n a b ∧ n≤t ∧ ∀ l r, Go table t (start l (frame n r))
      (start (certificate a b l) r) := by
  have eq : n-2+2=n := by omega
  obtain ⟨a,b,t,m,g⟩ := found (p:=n-2) (q:=2) (by omega) (by decide)
    (by rw [eq];exact yes) (by intro a b _ hb e;have := hb.two_le;omega)
  rw [eq] at m
  exact ⟨a,b,n+t,m,by omega,fun l r => (load hn l r).plus (g l r)⟩

theorem rowNo (hn : 4≤n) (no : ¬Has n) :
    ∃ t, n≤t ∧ ∀ l r, Go table t (start l (frame n r)) (point 1 (n-1) l r) := by
  have eq : n-2+2=n := by omega
  obtain ⟨t,g⟩ := exhausted (p:=n-2) (q:=2) (by omega) (by decide) (by rw [eq];exact no)
  rw [eq] at g
  exact ⟨n+t,by omega,fun l r => (load hn l r).plus (g l r)⟩

def terminal (n : ℕ) (l r : Bits) :=
  L (k:=16) 4 (true::true::false::false::l) (false::one n (false::r))

theorem stop (hn : 1≤n) (l r : Bits) :
    Go table 1 (point 1 (n-1) l r) (terminal n l r) := by
  cases n with
  | zero => omega
  | succ => rfl

theorem undefined (n : ℕ) (l r : Bits) :
    step table (view (terminal n l r))=none := rfl

end TM17.Queue
#print axioms TM17.Queue.load
#print axioms TM17.Queue.rowYes
#print axioms TM17.Queue.rowNo
#print axioms TM17.Queue.undefined

