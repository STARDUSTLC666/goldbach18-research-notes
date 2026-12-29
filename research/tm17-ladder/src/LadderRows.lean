import LadderJoin
/-! From each even row, either ascend by two or start a smaller
even row with a new left prefix. The selector adapts AscentRows.
The padding lemma transfers the finite transition to the physical
infinite tape with a blank exterior. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace TM17.Ladder

def pick : ℕ → ℕ
  | 0 => 0
  | n+1 => if (n+1).Prime then n+1 else pick n

def decline : ℕ → ℕ
  | 0 => 0
  | n+1 => if (n+1).Prime then 0 else downTime (n+1)+decline n

def attempt (n : ℕ) (l r : Bits) := pair (pick (n-2)) (n-pick (n-2)) l r

abbrev Good (n : ℕ) : Prop := (n-pick (n-2)).Prime
def rowTime (n : ℕ) := decline (n-2)+upTime (pick (n-2)) (n-pick (n-2))

def blockTime (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => blockTime n k+rowTime (n+2*k)

variable {n k : ℕ}

theorem maximal {p : ℕ} (hp : 2≤p) :
    2≤pick p ∧ pick p≤p ∧ (pick p).Prime ∧
    ∀ d, pick p<d → d≤p → ¬d.Prime := by
  match p with
  | 0 => omega
  | k+1 =>
    rw [pick]
    split
    · exact ⟨hp,le_rfl,by assumption,by intros;omega⟩
    · rename_i bad
      have ne : k+1≠2 := fun h => bad (h.symm ▸ (by decide : Nat.Prime 2))
      obtain ⟨a,b,c,d⟩ := maximal (by omega : 2≤k)
      refine ⟨a,by omega,c,?_⟩
      intro i gt le
      by_cases e : i=k+1
      · rw [e];exact bad
      exact d i gt (by omega)
termination_by p

theorem descend {p : ℕ} (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go board (decline p) (pair p q l r) (pair (pick p) (p+q-pick p) l r) := by
  match p with
  | 0 => omega
  | k+1 =>
    rw [pick,decline]
    by_cases ok : (k+1).Prime
    · rw [ite_eq_left ok,ite_eq_left ok,show k+1+q-(k+1)=q by omega]
      rfl
    · rw [ite_eq_right ok,ite_eq_right ok]
      have ne : k+1≠2 := fun h => ok (h.symm ▸ (by decide : Nat.Prime 2))
      have st := leftComposite (by omega : 3≤k+1) ok q l r
      have en := descend (by omega : 2≤k) (q+1) l r
      rw [show k+(q+1)=k+1+q by omega] at en
      exact st.plus en
termination_by p

theorem arrives (hn : 4≤n) (l r : Bits) :
    Go board (decline (n-2)) (row n l r) (attempt n l r) := by
  have g := descend (by omega : 2≤n-2) 2 l r
  rw [show n-2+2=n by omega] at g
  exact g

theorem data (hn : 4≤n) (he : 2 ∣ n) (bad : ¬Good n) :
    let p := pick (n-2)
    let q := n-p
    p.Prime ∧ 5≤q ∧ ¬2 ∣ q ∧ ¬q.Prime ∧ p+q=n := by
  obtain ⟨a,b,c,d⟩ := maximal (by omega : 2≤n-2)
  have ne : n≠4 := by intro e;rw [e] at bad;exact bad (by decide)
  have hi : 3≤pick (n-2) := by
    by_contra! h
    exact d 3 h (by omega) (by decide)
  have opp : ¬2 ∣ pick (n-2) := (Nat.prime_def_lt'.mp c).2 2 (by decide) hi
  have three : n-pick (n-2)≠3 := by
    intro h
    unfold Good at bad
    rw [h] at bad
    exact bad (by decide)
  dsimp only
  exact ⟨c,by omega,by omega,bad,by omega⟩

theorem stepRow (hn : 4≤n) (he : 2 ∣ n) (h : Good n) (l r : Bits) :
    Go board (rowTime n) (row n l (false::false::r)) (row (n+2) l r) := by
  obtain ⟨_,b,c,_⟩ := maximal (by omega : 2≤n-2)
  have e : pick (n-2)+(n-pick (n-2))=n := by omega
  have g := cross c h (by rw [e];exact he) l r
  rw [e] at g
  exact (arrives hn _ _).plus g

def lossTime (n : ℕ) := decline (n-2)+dropTime (pick (n-2)) (n-pick (n-2))
def restart (n : ℕ) := n-pick (n-2)-1

theorem lostRow (hn : 4≤n) (he : 2 ∣ n) (h : ¬Good n) (l r : Bits) :
    Go board (lossTime n) (row n l (false::r)) (row (restart n) (west (pick (n-2)) l) r) := by
  obtain ⟨pr,m,o,b,_⟩ := data hn he h
  exact (arrives hn _ _).plus (drop pr m o b l r)

theorem pad (n k : ℕ) (l : Bits) :
    view (row n l (zero k []))=view (row n l []) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      change (one 3 (zero 1 (zero k [])))[j]?.getD false =
        (one 3 (zero 1 []))[j]?.getD false
      apply Bool.eq_iff_iff.mpr
      simp [zero,one,read_rep]

def flies (t : ℕ) (x y : Tape 17) : Prop := run board (view x) t=some (view y)

theorem flies.plus {t u : ℕ} {x y z : Tape 17} (g : flies t x y) (f : flies u y z) :
    flies (t+u) x z := by
  unfold flies at *
  rw [run_add,g,Option.bind_some]
  exact f

theorem flies.go {t : ℕ} {x y : Tape 17} (g : Go board t x y) :
    flies t x y := iterate_sound g

theorem win (hn : 4≤n) (he : 2 ∣ n) (h : Good n) (l : Bits) :
    flies (rowTime n) (row n l []) (row (n+2) l []) := by
  unfold flies
  rw [←pad n 2 l]
  exact iterate_sound (stepRow hn he h l [])

theorem lose (hn : 4≤n) (he : 2 ∣ n) (h : ¬Good n) (l : Bits) :
    flies (lossTime n) (row n l []) (row (restart n) (west (pick (n-2)) l) []) := by
  unfold flies
  rw [←pad n 1 l]
  exact iterate_sound (lostRow hn he h l [])

theorem rows (hn : 4≤n) (he : 2 ∣ n) (good : ∀ i, i<k → Good (n+2*i)) (l : Bits) :
    flies (blockTime n k) (row n l []) (row (n+2*k) l []) := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero];rfl
  | succ k ih =>
    rw [blockTime,show n+2*(k+1)=n+2*k+2 by omega]
    have h := ih (fun i hi => good i (by omega))
    exact h.plus (win (by omega) (by omega) (good k (by omega)) l)

theorem blankRows (good : ∀ i, i<k → Good (4+2*i)) :
    run board (blank 0) (80+blockTime 4 k)=some (view (row (4+2*k) [] [])) := by
  rw [←view_vacant]
  exact (flies.go boot).plus (rows (by decide) (by decide) good [])

end TM17.Ladder
#print axioms TM17.Ladder.maximal
#print axioms TM17.Ladder.win
#print axioms TM17.Ladder.lose
#print axioms TM17.Ladder.blankRows
