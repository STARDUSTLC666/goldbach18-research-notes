import MoveUnlimited
/-! The head's signed position in fixed coordinates. Intervals include both
endpoints of every path. Shift gives the displacement from an arbitrary start. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace New18.Head
open Motion

def shift (x : Conf) : ℕ → ℤ
  | 0 => 0
  | i+1 => shift x i + if goDir (run step x i) then 1 else -1

def pos (i : ℕ) := shift blank i

theorem pos_step (i : ℕ) : pos (i+1) = pos i + if Motion.move i then 1 else -1 := by
  rw [pos,pos,shift,direction_ok]
  rfl

lemma shift_add (x : Conf) (i j : ℕ) :
    shift x (i+j) = shift x i + shift (run step x i) j := by
  induction j with
  | zero => simp [shift]
  | succ j ih =>
    rw [← Nat.add_assoc,shift,ih,run_add,shift,add_assoc]

variable {x y z' : Conf} {m n : ℕ} {a b d e l u : ℤ} {P Q : ℤ → ℤ → Prop}

structure Trace (x y : Conf) (n : ℕ) (d : ℤ) (P : ℤ → ℤ → Prop) : Prop where
  reach : run step x n = y
  net : shift x n=d
  paths : ∀ l u : ℤ, P l u → ∀ t, t≤n → l≤shift x t ∧ shift x t≤u

abbrev Box (x y : Conf) (n : ℕ) (d l u : ℤ) :=
  Trace x y n d (fun i j => i≤l ∧ u≤j)

lemma Trace.next (v : Trace x y m d P) (w : Trace y z' n e Q) :
    Trace x z' (m+n) (d+e) (fun i j => P i j ∧ Q (i-d) (j-d)) := by
  refine ⟨by rw [run_add,v.reach,w.reach],by rw [shift_add,v.reach,w.net,v.net],?_⟩
  rintro i j ⟨s,t⟩ k h
  by_cases u : k≤m
  · exact v.paths i j s k u
  have b := w.paths _ _ t (k-m) (by omega)
  rw [show k=m+(k-m) by omega,shift_add,v.reach,v.net]
  omega

lemma Trace.pad (v : Trace x y m d P) (eq : d=e)
    (ok : ∀ i j, i≤l → u≤j → P i j) : Box x y m e l u :=
  ⟨v.reach,v.net.trans eq,fun i j h => v.paths i j (ok i j h.1 h.2)⟩

lemma zero (x : Conf) : Box x x 0 0 0 0 :=
  ⟨rfl,rfl,fun _ _ h t v => by rw [show t=0 by omega]; exact h⟩

lemma right (v : Sweep true x y n) : Box x y n n 0 n := by
  have f (i : ℕ) (h : i≤n) : shift x i = i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [shift,ih (by omega),v.2 i h];simp
  exact ⟨v.1,f n le_rfl,fun i j q t u => by rw [f t u];obtain ⟨_,_⟩ := q;omega⟩

lemma left (v : Sweep false x y n) : Box x y n (-(n:ℤ)) (-(n:ℤ)) 0 := by
  have f (i : ℕ) (h : i≤n) : shift x i = -(i:ℤ) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [shift,ih (by omega),v.2 i h];simp;omega
  exact ⟨v.1,f n le_rfl,fun i j q t u => by rw [f t u];obtain ⟨_,_⟩ := q;omega⟩

end New18.Head
#print axioms New18.Head.pos_step
#print axioms New18.Head.Trace.next
