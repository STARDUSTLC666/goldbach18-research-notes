import DenseTight

/-!
One 17-state controller with E1 undefined.  O0 now starts a new
record, and the earlier recovery sweep makes the first pair of the
new row.  An arbitrary continuation is preserved until the next O0.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.Dense.Queue
open Split (lineTime Available)

def action : Split.Hole := some (false,true,9)
def machine := Split.table action

def gate (l r : Bits) : Tape 17 := R 14 (false::l) (false::r)

def block (n : ℕ) (r : Bits) : Bits :=
  one n (false::true::true::false::false::r)

def record (n k : ℕ) (r : Bits) : Bits :=
  match k with
  | 0 => r
  | i+1 => block n (record (n+2) i r)

variable {p q n k t : ℕ}

theorem blockSize (n : ℕ) (r : Bits) : (block n r).length=n+5+r.length := by
  have e (a : ℕ) (l : Bits) : (one a l).length=a+l.length := by
    induction a with
    | zero => rw [one,rep_zero,Nat.zero_add]
    | succ a ih => rw [one,rep_succ,List.length_cons,ih];omega
  rw [block,e]
  simp only [List.length_cons]
  omega

theorem load (hn : 4≤n) (l r : Bits) :
    Go machine (n+2) (gate l (block n r)) (pairZ (n-2) 2 l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+4 := ⟨n-4,by omega⟩
  let x := true::true::false::false::l
  let y := false::true::true::false::false::r
  have start : Go machine 3 (gate l (block (k+4) r)) (R 2 x (one (k+2) y)) := rfl
  have scan := Go.sweepR (show act machine 2 true=some (false,true,2) from rfl)
    (k+2) x y
  have last : Go machine 1 (R 2 (zero (k+2) x) y)
      (pairZ (k+4-2) 2 l r) := rfl
  exact ((start.plus scan).plus last).time (by omega)

def terminal (q : ℕ) (l r : Bits) :=
  L (k:=17) 4 (true::true::false::false::l) (false::one (q+1) (false::false::r))

theorem halt (q : ℕ) (l r : Bits) : step machine (view (terminal q l r))=none := rfl

theorem scan (hp : 1≤p) (hq : 2≤q) :
    (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=p+q ∧ ∀ l r,
      Go machine (lineTime p q) (pairZ p q l r) (signalZ a b l r)) ∨
    (¬Available p q ∧ ∀ l r,
      Go machine (lineTime p q) (pairZ p q l r) (terminal (p+q-1) l r)) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    match p with
    | 0 => omega
    | 1 =>
      refine .inr ⟨?_,?_⟩
      · rintro ⟨a,b,ha,_,s,bd⟩
        have := ha.two_le
        omega
      intro l r
      rw [show 1+q-1=q by omega]
      rfl
    | k+2 =>
      rw [lineTime]
      by_cases good : (k+2).Prime ∧ q.Prime
      · rw [ite_eq_left good]
        exact .inl ⟨k+2,q,good.1,good.2,rfl,doubleZ action good.1 good.2⟩
      rw [ite_eq_right good]
      have drop (l r : Bits) : Go machine (Split.dropTime (k+2) q)
          (pairZ (k+2) q l r) (pairZ (k+1) (q+1) l r) := by
        unfold Split.dropTime
        by_cases first : (k+2).Prime
        · rw [ite_eq_left first]
          exact rightZ action first hq (fun h => good ⟨first,h⟩) l r
        rw [ite_eq_right first]
        exact leftZ action (by omega : 2≤k+2) first q l r
      rcases ih (k+1) (by omega) (q:=q+1) (by omega) (by omega) with
        ⟨a,b,ha,hb,s,f⟩ | ⟨absent,g⟩
      · exact .inl ⟨a,b,ha,hb,by omega,fun l r => (drop l r).plus (f l r)⟩
      refine .inr ⟨?_,?_⟩
      · rintro ⟨a,b,ha,hb,s,bd⟩
        have ne : q≠b := by
          intro eq
          exact good ⟨by rwa [show k+2=a by omega],by rwa [eq]⟩
        exact absent ⟨a,b,ha,hb,by omega,by omega⟩
      intro l r
      rw [show k+2+q-1=k+1+(q+1)-1 by omega]
      exact (drop l r).plus (g l r)

def cost (n : ℕ) := n+2+lineTime (n-2) 2

theorem accepted (hn : 4≤n) (h : Has n) (l : Bits) :
    ∃ m, ∀ r, Go machine (cost n) (gate l (block n r)) (gate m r) := by
  rcases scan (show 1≤n-2 by omega) (le_refl 2) with ⟨a,b,_,_,_,g⟩ | ⟨absent,_⟩
  · exact ⟨one (b+1) (false::firstWord a l),fun r => (load hn l r).plus (g l r)⟩
  obtain ⟨a,b,ha,hb,e⟩ := h
  exact (absent ⟨a,b,ha,hb,by omega,hb.two_le⟩).elim

theorem rejected (hn : 4≤n) (h : ¬Has n) (l r : Bits) :
    Go machine (cost n) (gate l (block n r)) (terminal (n-1) l r) := by
  rcases scan (show 1≤n-2 by omega) (le_refl 2) with ⟨a,b,ha,hb,s,_⟩ | ⟨_,g⟩
  · exact (h ⟨a,b,ha,hb,by omega⟩).elim
  rw [show n-1=n-2+2-1 by omega]
  exact (load hn l r).plus (g l r)

end TM17.Dense.Queue
#print axioms TM17.Dense.Queue.blockSize
#print axioms TM17.Dense.Queue.load
#print axioms TM17.Dense.Queue.scan
#print axioms TM17.Dense.Queue.accepted
#print axioms TM17.Dense.Queue.rejected
