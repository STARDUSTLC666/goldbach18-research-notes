import SpoolDoor
/-! Two marks create the first row without a prime test. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
namespace TM17.Spool
variable {n : ℕ}

def blankLeft (d : ℕ) (l r : Bits) :=
  L (k:=17) 0 (zero d (true::false::l)) r

theorem loadLeft (d : ℕ) (l r : Bits) :
    Go table (d+2+(d+1)) (blankLeft d l r)
      (R 7 (one (d+1) (false::l)) r) := by
  have h := Go.sweepL (show act table 0 false=some (true,false,0) from rfl)
    d (true::false::l) r
  have a : Go table 2 (L 0 (true::false::l) (one d r))
      (R 7 (false::l) (one (d+1) r)) := rfl
  exact (h.plus a).plus (Go.sweepR (show act table 7 true=some (true,true,7) from rfl)
    (d+1) (false::l) r)

def seedTape (d : ℕ) (l r : Bits) :=
  blankLeft d l (false::true::false::false::false::false::false::r)

theorem startup (d : ℕ) (l r : Bits) :
    Go table (2*d+15) (seedTape d l r) (pair (d+1) 2 l r) := by
  let v := false::true::false::false::false::false::false::r
  have second : Go table 3 (R 7 (one (d+1) (false::l)) v)
      (lip (d+2) l (false::false::false::r)) := rfl
  have g := ((loadLeft d l v).plus second).plus (appendTwo (by omega) l r)
  exact g.time (by omega)

def seed (n : ℕ) : Config 17 := (0,fun i => decide (i=3-(n:ℤ) ∨ i=2))

theorem initial (hn : 4≤n) :
    view (seedTape (n-3) [false] [])=seed n := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [seed,decide_eq_true_eq]
  have e : n-3=n-4+1 := by omega
  rw [e]
  cases i with
  | negSucc i =>
    change (rep false (n-4) (rep true 1 (zero 2 [])))[i]?.getD false=true ↔ _
    simp [read_rep]
    omega
  | ofNat i =>
    rw [show Int.ofNat i=(i:ℤ) from rfl]
    cases i with
    | zero => exact iff_of_false (show ¬(false=true) by decide) (by omega)
    | succ j =>
      change (rep false 1 (rep true 1 (zero 5 [])))[j]?.getD false=true ↔ _
      simp [read_rep]
      omega

def row (n : ℕ) (l : Bits) := view (pair (n-2) 2 l [])
theorem boot (hn : 4≤n) :
    run table (seed n) (2*n+9)=some (row n [false]) := by
  have g := startup (n-3) [false] []
  rw [show n-3+1=n-2 by omega] at g
  rw [←initial hn]
  exact iterate_sound (g.time (by omega))

end TM17.Spool
#print axioms TM17.Spool.loadLeft
#print axioms TM17.Spool.boot
