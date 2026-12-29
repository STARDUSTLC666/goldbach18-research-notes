import DuoSeed
import Mathlib.Data.Nat.Prime.Infinite
/-! The maximal first prime is selected by a descending search.
Every two-mark launch eventually cycles. A missing representation
and the short right input have distinct descriptions. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 6000
namespace TM17.Duo
variable {n p : ℕ}

def Hit (n p : ℕ) := p.Prime ∧ (n-p).Prime
def Gold (n : ℕ) := ∃ p q, p+q=n ∧ p.Prime ∧ q.Prime

def Pick (n p i : ℕ) :=
  1≤i ∧ i≤p ∧ (i=1 ∨ Hit n i) ∧ (∀ j, i<j → j≤p → ¬Hit n j)

def here (n p : ℕ) (r : Bits) := point p (n-p) [] r
def base (n : ℕ) (r : Bits) := point (n-2) 2 [] r
def link (n : ℕ) (r : Bits) := point (n+1) 1 [] r

theorem scan (hp : 1≤p) (bound : p+2≤n) (r : Bits) :
    ∃ i, Pick n p i ∧ Run table (here n p r) (here n i r) := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases hit : p+1=1 ∨ Hit n (p+1)
    · exact ⟨p+1,⟨hp,le_rfl,hit,by intros;omega⟩,Run.refl _⟩
    have bad : ¬Hit n (p+1) := fun e => hit (.inr e)
    have small : 1≤p := by
      by_contra! h
      exact hit (.inl (by omega))
    obtain ⟨i,⟨lo,hi,good,no⟩,path⟩ := ih small (by omega)
    have g := reject (p:=p+1) (q:=n-(p+1)) (by omega) (by omega) bad [] r
    rw [show n-(p+1)+1=n-p by omega] at g
    refine ⟨i,⟨lo,by omega,good,?_⟩,(Run.ofGo g).trans path⟩
    intro j low high
    by_cases same : j=p+1
    · rw [same]; exact bad
    exact no j low (by omega)

theorem search (hn : 6≤n) (r : Bits) :
    ∃ i, Pick n (n-2) i ∧ (Gold n ↔ 1<i) ∧
      Run table (base n r) (here n i r) := by
  obtain ⟨i,h,g⟩ := scan (p:=n-2) (n:=n) (by omega) (by omega) r
  unfold here at g
  rw [show n-(n-2)=2 by omega] at g
  refine ⟨i,h,?_,g⟩
  obtain ⟨lo,hi,good,no⟩ := h
  constructor
  · rintro ⟨a,b,e,ha,hb⟩
    have x := ha.two_le
    have y := hb.two_le
    by_contra! small
    exact no a (by omega) (by omega) ⟨ha, by rwa [show n-a=b by omega]⟩
  intro ok
  have win := good.resolve_left (by omega)
  exact ⟨i,n-i,by omega,win⟩

def EntersCycle (a : Tape 17) := ∃ l r, Run table a (entry 1 l r)

theorem before {a b : Tape 17} (g : Run table a b) (h : EntersCycle b) :
    EntersCycle a := by
  obtain ⟨l,r,t⟩ := h
  exact ⟨l,r,g.trans t⟩

theorem endRow (hn : 6≤n) (bad : ¬Gold n) (r : Bits) :
    EntersCycle (base n r) := by
  obtain ⟨i,h,eq,g⟩ := search hn r
  have lo := h.1
  have no := mt eq.mpr bad
  rw [show i=1 by omega] at g
  exact ⟨[true],field (n-1) r,g⟩

theorem nextRow (hn : 6≤n) (even : 2∣n) (g : Gold n) (r : Bits) :
    Run1 table (base n (more r)) (link n r) := by
  obtain ⟨i,h,eq,t⟩ := search hn (more r)
  have good := eq.mp g
  have win := h.2.2.1.resolve_left (by omega)
  have hi := h.2.1
  have e : i+(n-i)=n := by omega
  have s := rise win.1 win.2 (by rw [e];exact even) [] r
  rw [e] at s
  exact t.trans_run1 s

theorem passLink (hn : 6≤n) (bad : ¬(n+1).Prime) (r : Bits) :
    Run table (link n r) (base (n+2) r) := by
  have s := failLeft (by omega : 2≤n+1) bad 1 [] r
  rw [show n+1-1=n by omega] at s
  unfold base
  rw [show n+2-2=n by omega]
  exact Run.ofGo s

theorem shortLink (ok : (n+1).Prime) (r : Bits) : EntersCycle (link n r) :=
  ⟨stack (n+1) [],r,Run.ofGo (toRight ok (by decide : 1≤1) [] r)⟩

theorem window (d : ℕ) (hn : 6≤n) (even : 2∣n) (limit : (n+2*d+1).Prime) :
    EntersCycle (base n (zero (2*d+2) [])) := by
  induction d generalizing n with
  | zero =>
    by_cases g : Gold n
    · have ok : (n+1).Prime := by rwa [Nat.mul_zero,Nat.add_zero] at limit
      exact before (nextRow hn even g []).run (shortLink ok [])
    exact endRow hn g _
  | succ d ih =>
    by_cases g : Gold n
    · let r := zero (2*d+2) []
      have path := (nextRow hn even g r).run
      rw [show 2*(d+1)+2=2*d+2+2 by omega]
      apply before path
      by_cases ok : (n+1).Prime
      · exact shortLink ok r
      apply before (passLink hn ok r)
      exact ih (by omega) (by omega) (by rwa [show n+2+2*d+1=n+2*(d+1)+1 by omega])
    exact endRow hn g _

theorem periodic (hn : 6≤n) (even : 2∣n) :
    ∃ t l r, run table (seed n) t = some (view (entry 1 l r)) ∧
      ∀ j : ℕ, run table (seed n) (t+2*j) = some (view (entry 1 l r)) := by
  obtain ⟨m,lower,pr⟩ := Nat.exists_infinite_primes (n+1)
  have odd := (Nat.prime_def_lt'.mp pr).2 2 (by omega) (by omega)
  let d := (m-(n+1))/2
  have eq : n+2*d+1=m := by unfold d;omega
  obtain ⟨l,r,u,g⟩ := window d hn even (by rwa [eq])
  have t := start hn (2*d+2)
  have path : run table (seed n) (2*n+10+u)=some (view (entry 1 l r)) := by
    rw [run_add,t]
    exact iterate_sound g
  refine ⟨2*n+10+u,l,r,path,?_⟩
  intro j
  induction j with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using path
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,run_add,ih]
    exact iterate_sound (loopOne l r)

end TM17.Duo
#print axioms TM17.Duo.search
#print axioms TM17.Duo.nextRow
#print axioms TM17.Duo.periodic
