import Skip17
/-! Common postconditions for safe limited trials.  Different successful
divisors of a composite need not give the same gate.  They give identical
configurations after the rewind. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace TM17.Next.Range
open Split (mark testTime)
variable {n p q d a : ℕ}

def dest (n : ℕ) (l r : Bits) : Tape 17 :=
  if n.Prime then gate n 0 l r else L 15 (false::l) (one (n+1) (false::r))

def elapsed (n d a : ℕ) :=
  time n d + if n.Prime then 0 else rewindTime n a

theorem route (v : Safe n d) :
    ∃ a, Hit n d a ∧ (a=0 ↔ n.Prime) ∧
      ∀ l r, Go machine (elapsed n d a) (input n d l r) (dest n l r) := by
  obtain ⟨a,h,ok,g⟩ := window v
  refine ⟨a,h,ok,fun l r => ?_⟩
  by_cases pr : n.Prime
  · rw [elapsed,dest,ite_eq_left pr,ite_eq_left pr,Nat.add_zero]
    rw [ok.mpr pr] at g
    exact g l r
  rw [elapsed,dest,ite_eq_right pr,ite_eq_right pr]
  have lt := h.le
  have nz : a≠0 := fun z => pr (ok.mp z)
  have bound := v.small
  exact (g l r).plus (rewind (by omega) (by omega) l r)

theorem oldRoute (hn : 2≤n) (l r : Bits) :
    Go machine (elapsed n (n-1) (mark n)) (trial (n-2) 0 l r) (dest n l r) := by
  obtain ⟨h,g⟩ := test hn l r
  rw [elapsed,full_time hn,dest]
  by_cases pr : n.Prime
  · rw [ite_eq_left pr,ite_eq_left pr,Nat.add_zero]
    rwa [h.zero.mpr pr] at g
  rw [ite_eq_right pr,ite_eq_right pr]
  obtain ⟨lo,hi⟩ := positive hn pr
  exact g.plus (rewind lo hi _ _)

/-- Even with the potentially longer rewind, the square-root branch strictly
improves on the original time to identical continuations for n≥3. -/
theorem shortcut (hn : 3≤n) :
    ∃ a, Hit n n.sqrt a ∧ (a=0 ↔ n.Prime) ∧
      elapsed n n.sqrt a < elapsed n (n-1) (mark n) ∧
      ∀ l r, Go machine (elapsed n n.sqrt a) (input n n.sqrt l r) (dest n l r) ∧
        Go machine (elapsed n (n-1) (mark n)) (trial (n-2) 0 l r) (dest n l r) := by
  obtain ⟨a,h,ok,g⟩ := route (square (n:=n) (by omega))
  refine ⟨a,h,ok,?_,fun l r => ⟨g l r,oldRoute (by omega) l r⟩⟩
  rw [elapsed,elapsed,full_time (by omega)]
  have := margin hn
  unfold rewindTime
  split <;> omega

/-- Concrete right-hand and left-hand inputs. The second input assumes the
left trial has already certified p. -/
def firstInput (p q d : ℕ) (l r : Bits) :=
  input p d (false::l) (one (q+1) (false::false::r))

def secondInput (p q d : ℕ) (l r : Bits) :=
  input q d (one (p+1) (false::false::l)) (false::r)

theorem firstBad (v : Safe p d) (bad : ¬p.Prime) (q : ℕ) :
    ∃ a, Hit p d a ∧ ∀ l r,
      Go machine (elapsed p d a+(p+6)) (firstInput p q d l r) (point (p-1) (q+1) l r) := by
  obtain ⟨a,h,_,g⟩ := route v
  refine ⟨a,h,fun l r => ?_⟩
  unfold dest at g
  simp only [ite_eq_right bad] at g
  exact (g _ _).plus (retract v.toLegal.two q l r)

theorem secondBad (hp : 2≤p) (v : Safe q d) (bad : ¬q.Prime) :
    ∃ a, Hit q d a ∧ ∀ l r,
      Go machine (elapsed q d a+(p+4)+(p+6)) (secondInput p q d l r) (point (p-1) (q+1) l r) := by
  obtain ⟨a,h,_,g⟩ := route v
  refine ⟨a,h,fun l r => ?_⟩
  unfold dest at g
  simp only [ite_eq_right bad] at g
  exact ((g _ _).plus (cross p q l r)).plus (retract hp q l r)

theorem secondGood (p : ℕ) (v : Safe q d) (hq : q.Prime) (big : 3≤q) (he : 2∣p+q) :
    ∃ t, 0<t ∧ ∀ l r,
      Go machine t (secondInput p q d l (more r)) (point (p+q-1) 3 l r) := by
  obtain ⟨a,_,ok,g⟩ := window v
  rw [ok.mpr hq] at g
  obtain ⟨x,_,xle,xdv,mx,_⟩ := restore p big he []
  refine ⟨time q d+5+restoreTime p q x,by omega,fun l r => ?_⟩
  obtain ⟨b,_,ub,dv,mb,fin⟩ := restore p big he l
  have eq : x=b := by
    have hh (y w : ℕ) (vy : y≤q-2) (vyd : y+1 ∣ p+q)
        (mw : ∀ d, w+1<d → d≤q-1 → ¬d ∣ p+q) : y≤w := by
      by_contra! high
      exact mw _ (by omega) (by omega) vyd
    have nz := hh b x ub dv mx
    exact le_antisymm (hh x b xle xdv mb) nz
  rw [eq]
  exact ((g _ _).plus (reload p big l r)).plus (fin r)

theorem firstGood (v : Safe p d) (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Go machine (time p d+(q+6)) (firstInput p q d l r) (secondInput p q (q-1) l r) := by
  obtain ⟨a,_,ok,g⟩ := window v
  rw [ok.mpr hp] at g
  rw [secondInput,full_input hq]
  exact (g _ _).plus (rightEntry p hq _ _)

def result (p q : ℕ) (l r : Bits) : Tape 17 :=
  if p.Prime ∧ q.Prime then point (p+q-1) 3 l r else point (p-1) (q+1) l (more r)

/-- The _actual_ Next17 transition table runs from the shortened left input
through both branches. In the prime case the table itself still enters the
right trial at q−1. Both outputs have the ordinary Next17 format. -/
theorem pairRule (v : Safe p d) (hq : 3≤q) (he : 2∣p+q) :
    ∃ t, 0<t ∧ ∀ l r, Go machine t (firstInput p q d l (more r)) (result p q l r) := by
  by_cases pr : p.Prime
  · by_cases qr : q.Prime
    · obtain ⟨t,_,f⟩ := secondGood p (full qr.two_le) qr hq he
      refine ⟨time p d+(q+6)+t,by omega,fun l r => ?_⟩
      rw [result,ite_eq_left (And.intro pr qr)]
      exact (firstGood v pr qr.two_le _ _).plus (f l r)
    obtain ⟨a,_,g⟩ := secondBad pr.two_le (full (n:=q) (by omega)) qr
    refine ⟨time p d+(q+6)+(elapsed q (q-1) a+(p+4)+(p+6)),by omega,fun l r => ?_⟩
    rw [result,ite_eq_right (fun f => qr f.2)]
    exact (firstGood v pr (by omega) _ _).plus (g l (more r))
  obtain ⟨a,_,g⟩ := firstBad v pr q
  refine ⟨elapsed p d a+(p+6),by omega,fun l r => ?_⟩
  rw [result,ite_eq_right (fun f => pr f.1)]
  exact g l (more r)

end TM17.Next.Range
#print axioms TM17.Next.Range.shortcut
#print axioms TM17.Next.Range.firstBad
#print axioms TM17.Next.Range.secondBad
#print axioms TM17.Next.Range.pairRule
