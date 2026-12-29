import OverlapPair
/-! Uniform certification of a row, an arithmetic sufficient
condition and the composition of consecutive rows. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace TM17.Overlap

variable {p q f n k a b : ℕ}

def can : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | f+1,p,q =>
    if p.Prime then
      if q.Prime then true
      else decide (5≤p) && can f (p-3) (q+3)
    else decide (3≤p) && can f (p-1) (q+1)

def cost : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | f+1,p,q =>
    if p.Prime then
      if q.Prime then upTime p q
      else rightTime p q+cost f (p-3) (q+3)
    else leftTime p+cost f (p-1) (q+1)

theorem valid (h : can f p q=true) (hp : 2≤p) (hq : 2≤q) (he : 2∣p+q) (l r : Bits) :
    Go board (cost f p q) (pair p q l (false::false::r)) (pair (p+q-1) 3 l r) := by
  induction f generalizing p q with
  | zero => contradiction
  | succ f ih =>
    rw [can] at h
    rw [cost]
    by_cases pr : p.Prime
    · rw [ite_eq_left pr] at h ⊢
      by_cases ok : q.Prime
      · rw [ite_eq_left ok]
        exact cross pr ok he l r
      rw [ite_eq_right ok] at h ⊢
      obtain ⟨sz,next⟩ := Bool.and_eq_true_iff.mp h
      have big := of_decide_eq_true sz
      have path := ih next (by omega) (by omega) (by omega)
      rw [show p-3+(q+3)=p+q by omega] at path
      exact (rightComposite big pr hq ok l _).plus path
    rw [ite_eq_right pr] at h ⊢
    obtain ⟨sz,next⟩ := Bool.and_eq_true_iff.mp h
    have big := of_decide_eq_true sz
    have path := ih next (by omega) (by omega) (by omega)
    rw [show p-1+(q+1)=p+q by omega] at path
    exact (leftComposite big pr hq l _).plus path

def Safe (n : ℕ) : Prop :=
  ∃ a b : ℕ, 3≤a ∧ 3≤b ∧ a.Prime ∧ b.Prime ∧ a+b=n ∧ (b=3 ∨ ¬(a+2).Prime)

theorem safeSearch (ha : 3≤a) (_hb : 3≤b) (pa : a.Prime) (pb : b.Prime)
    (guard : b=3 ∨ ¬(a+2).Prime) (eq : a+b=p+q) (le : a≤p)
    (hq : 3≤q) (enough : p≤f) : can f p q=true := by
  induction f generalizing p q with
  | zero => omega
  | succ f ih =>
    rw [can]
    by_cases pr : p.Prime
    · rw [ite_eq_left pr]
      by_cases ok : q.Prime
      · rw [ite_eq_left ok]
      rw [ite_eq_right ok]
      have ne : a≠p := fun e => ok ((show b=q by omega) ▸ pb)
      have odd : ¬2∣a := (Nat.prime_def_lt'.mp pa).2 2 (by decide) ha
      have odd' : ¬2∣p := (Nat.prime_def_lt'.mp pr).2 2 (by decide) (by omega)
      have diff : p≠a+2 := by
        intro d
        rcases guard with e|bad
        · omega
        exact bad (d ▸ pr)
      exact Bool.and_eq_true_iff.mpr ⟨by apply decide_eq_true;omega,
        ih (by omega) (by omega) (by omega) (by omega)⟩
    rw [ite_eq_right pr]
    have ne : a≠p := fun e => pr (e ▸ pa)
    exact Bool.and_eq_true_iff.mpr ⟨by apply decide_eq_true;omega,
      ih (by omega) (by omega) (by omega) (by omega)⟩

def Has (n : ℕ) := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n

theorem startTwin (h : a.Prime) (ha : 5≤a) (twin : (a+2).Prime) :
    a%3=2 := by
  have u := (Nat.prime_def_lt'.mp h).2 3 (by decide) (by omega)
  have v := (Nat.prime_def_lt'.mp twin).2 3 (by decide) (by omega)
  omega

theorem ordinary (hn : 6≤n) (he : 2∣n) (res : n%3≠1) (h : Has n) :
    Safe n := by
  obtain ⟨a,b,pa,pb,eq⟩ := h
  have x := pa.two_le
  have y := pb.two_le
  have bigA : 3≤a := by
    by_contra! small
    exact (Nat.prime_def_lt'.mp pb).2 2 (by decide) (by omega) (by omega)
  have bigB : 3≤b := by
    by_contra! small
    exact (Nat.prime_def_lt'.mp pa).2 2 (by decide) (by omega) (by omega)
  have oa := (Nat.prime_def_lt'.mp pa).2 2 (by decide) bigA
  have ob := (Nat.prime_def_lt'.mp pb).2 2 (by decide) bigB
  by_cases g : b=3 ∨ ¬(a+2).Prime
  · exact ⟨a,b,bigA,bigB,pa,pb,eq,g⟩
  refine ⟨b,a,bigB,bigA,pb,pa,by omega,?_⟩
  by_contra! wrong
  push Not at g
  have h1 := startTwin pa (by omega) g.2
  have h2 := startTwin pb (by omega) wrong.2
  omega

def row (n : ℕ) (l r : Bits) := pair (n-3) 3 l r
def ready (n : ℕ) := can n (n-3) 3
def rowTime (n : ℕ) := cost n (n-3) 3

theorem safeReady (h : Safe n) : ready n=true := by
  obtain ⟨a,b,x,y,pa,pb,eq,g⟩ := h
  exact safeSearch x y pa pb g (by omega) (by omega) (by decide) (by omega)

def blockTime (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => blockTime n k+rowTime (n+2*k)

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
      change (one 2 (zero 2 (zero k [])))[j]?.getD false =
        (one 2 (zero 2 []))[j]?.getD false
      apply Bool.eq_iff_iff.mpr
      simp [zero,one,read_rep]

theorem oneRow (hn : 6≤n) (he : 2∣n) (g : ready n=true) (l : Bits) :
    run board (view (row n l [])) (rowTime n)=some (view (row (n+2) l [])) := by
  rw [←pad n 2 l]
  have u := valid (p:=n-3) (q:=3) (f:=n) g (by omega) (by decide) (by omega) l []
  rw [show n-3+3-1=n+2-3 by omega] at u
  exact iterate_sound u

theorem rows (hn : 6≤n) (he : 2∣n) (g : ∀ i, i<k → ready (n+2*i)=true) (l : Bits) :
    run board (view (row n l [])) (blockTime n k)=some (view (row (n+2*k) l [])) := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero];rfl
  | succ k ih =>
    rw [blockTime,run_add,ih (fun i hi => g i (by omega))]
    rw [show n+2*(k+1)=n+2*k+2 by omega]
    exact oneRow (by omega) (by omega) (g k (by omega)) l

end TM17.Overlap
#print axioms TM17.Overlap.valid
#print axioms TM17.Overlap.safeSearch
#print axioms TM17.Overlap.ordinary
#print axioms TM17.Overlap.safeReady
#print axioms TM17.Overlap.oneRow
#print axioms TM17.Overlap.rows
