import ForkSuccess
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Factorial.Basic
/-! The walker checks a whole row when initialized at its left edge.
On success it reaches a particular pair of the following row. That
pair need not be the left edge. The factorial test constructs arbitrarily
long runs of rejections at fixed even sums without a conjecture. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace TM17.Fork

def time (p q : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => time p q i + rejectCost (p+i) (q-i)

def Hit (p q i : ℕ) := (p+i).Prime ∧ (q-i).Prime
def Miss (p q d : ℕ) := ∀ i<d, ¬Hit p q i
def Has (n : ℕ) := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n

theorem elapsed (p q i : ℕ) : i≤time p q i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [time,rejectCost]
    split <;> omega

theorem locate {n : ℕ} (hn : 6≤n) (even : Even n) (yes : Has n) :
    ∃ i, i+3≤n-2 ∧ Miss 2 (n-2) i ∧ Hit 2 (n-2) i := by
  classical
  obtain ⟨a,b,ha,hb,h⟩ := yes
  have any : ∃ i, Hit 2 (n-2) i := by
    have := ha.two_le
    refine ⟨a-2,?_⟩
    unfold Hit
    rw [show 2+(a-2)=a by omega,show n-2-(a-2)=b by omega]
    exact ⟨ha,hb⟩
  let i := Nat.find any
  have found : Hit 2 (n-2) i := Nat.find_spec any
  refine ⟨i,?_,fun _ lt => Nat.find_min any lt,found⟩
  obtain ⟨j,hj⟩ := even
  have b1 := found.1.eq_two_or_odd
  have b2 := found.2.two_le
  omega

variable {k : ℕ} {j : Labels k} {m : Machine k} (w : Rules j m)
variable {p q d n : ℕ}
include w

theorem traverse (hp : 2≤p) (hq : d+1≤q) (miss : Miss p q d) (l r : Bits) :
    Go m (time p q d) (pair j p q l r) (pair j (p+d) (q-d) l r) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have g := ih (by omega) (fun i hi => miss i (by omega))
    have a := reject w (p:=p+d) (q:=q-d) (by omega) (by omega)
      (miss d (by omega)) l r
    rw [time,show p+(d+1)=p+d+1 by omega,show q-(d+1)=q-d-1 by omega]
    exact g.plus a

theorem rowYes (hn : 6≤n) (even : Even n) (yes : Has n) (l r : Bits) :
    ∃ i, i+3≤n-2 ∧ Miss 2 (n-2) i ∧ Hit 2 (n-2) i ∧
      Go m (time 2 (n-2) i + successCost (2+i) (n-2-i))
        (pair j 2 (n-2) l (false::false::r))
        (pair j (3+i) (n-1-i) l r) := by
  obtain ⟨i,le,bad,ok⟩ := locate hn even yes
  refine ⟨i,le,bad,ok,?_⟩
  have g := traverse w le_rfl (by omega) bad l (false::false::r)
  have h := success w ok.1 ok.2 (by omega) l r
  rw [show 3+i=2+i+1 by omega,show n-1-i=n-2-i+1 by omega]
  exact g.plus h

theorem rowNo (hn : 4≤n) (no : ¬Has n) (l r : Bits) :
    Go m (time 2 (n-2) (n-3)) (pair j 2 (n-2) l r) (pair j (n-1) 1 l r) := by
  have bad : Miss 2 (n-2) (n-3) := by
    intro i lt yes
    exact no ⟨_,_,yes.1,yes.2,by omega⟩
  have g := traverse w le_rfl (by omega) bad l r
  rwa [show 2+(n-3)=n-1 by omega,show n-2-(n-3)=1 by omega] at g

def base (d : ℕ) := Nat.factorial (d+2)+2

theorem longRun (d : ℕ) (l r : Bits) :
    let b := base d
    Even (b+b) ∧ Miss b b d ∧
    ∀ i≤d, b+i+(b-i)=b+b ∧ i≤time b b i ∧
      Go m (time b b i) (pair j b b l r) (pair j (b+i) (b-i) l r) := by
  intro b
  have size := Nat.self_le_factorial (d+2)
  have eq : b=Nat.factorial (d+2)+2 := rfl
  have miss : Miss b b d := by
    intro i hi hit
    have divides : i+2 ∣ b+i := by
      rw [show b+i=Nat.factorial (d+2)+(i+2) by omega]
      exact Nat.dvd_add (Nat.dvd_factorial (by omega) (by omega)) dvd_rfl
    have a := hit.1.eq_one_or_self_of_dvd _ divides
    omega
  refine ⟨⟨b,rfl⟩,miss,?_⟩
  intro i hi
  exact ⟨by omega,elapsed _ _ _,traverse w (by omega) (by omega) (fun a ha => miss a (by omega)) l r⟩

end TM17.Fork
#print axioms TM17.Fork.rowYes
#print axioms TM17.Fork.rowNo
#print axioms TM17.Fork.longRun
