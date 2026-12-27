import RoomProof
/-! Maximal time before a first two-cell oscillation on a finite interval.
The displacement and the full state including tape are both used. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace New18.Room
open Motion
variable {x : FullConf} {n m q i j : ℕ}

def Locked (x : FullConf) := fullStep (fullStep x)=x ∧ drift x 2=0

theorem locked_iff (x : FullConf) : Locked x ↔ swings x := by
  constructor
  · rintro ⟨e,h⟩
    have v : dir x ≠ dir (fullStep x) := by
      change (0:ℤ)+delta x+delta (fullStep x)=0 at h
      unfold delta at h
      split_ifs at h <;> first | contradiction | omega | simp_all
    unfold swings
    rw [e]
    exact ⟨v,Ne.symm v,v⟩
  intro a
  refine ⟨frozen x a,?_⟩
  have h := a.1
  change (0:ℤ)+delta x+delta (fullStep x)=0
  unfold delta
  cases u : dir x <;> cases w : dir (fullStep x) <;> simp [u,w] at h ⊢

lemma propagate (a : swings x) (n : ℕ) : swings (run fullStep x n) := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [run]
    generalize run fullStep x n = y at ih ⊢
    have v := ih.1
    unfold swings
    simp only [frozen y ih]
    exact ⟨Ne.symm v,v,Ne.symm v⟩

def Exact (m n : ℕ) :=
  (∀ (x : FullConf) (i j : ℕ), i+j+1=m → ¬Stay x i j (n+1)) ∧
  ∃ (x : FullConf) (i j : ℕ), i+j+1=m ∧ Stay x i j n

theorem no_long (t : ∀ s, bound q n s=true)
    (e : i+j=q) : ¬Stay x i j (n+1) := by
  intro h
  have v := cover (l:=[]) (r:=[]) (q:=q) h
    (by constructor <;> simp) (by simp) (by simp) (by simpa using e.symm)
  have u := t x.1
  rw [bound] at u
  cases a : x.2 0 <;> rw [a] at v <;> simp [v] at u

theorem exact_of_check (t : ∀ s, bound q n s=true)
    (s : State) (l : Tape) (h : Bool) (r : Tape)
    (e : l.length+r.length=q) (ok : possible n 0 s l h r=true) :
    Exact (q+1) n := by
  refine ⟨fun _ _ _ a => no_long t (by omega),fill s l h r,l.length,r.length,?_,?_⟩
  · exact congrArg Nat.succ e
  exact realize (fill_ok s l h r) ok

theorem Exact.captured (u : Exact m n) (x : FullConf) (a : ℤ)
    (keep : ∀ t≤n+1, a≤drift x t ∧ drift x t<a+m) :
    Locked (run fullStep x n) := by
  have h := keep 0 (by omega)
  rw [drift] at h
  let i := (-a).toNat
  let j := (a+m-1).toNat
  rw [locked_iff]
  by_contra f
  apply u.1 x i j (by unfold i j;omega)
  constructor
  · intro t v
    have := keep t v
    unfold i j;omega
  intro t v g
  have b := propagate g (n-t)
  rw [←run_add,Nat.add_sub_cancel' (by omega : t ≤ n)] at b
  exact f b

theorem Exact.limit (u : Exact m n) (w : i+j+1=m)
    (h : Stay x i j q) : q≤n := by
  by_contra! f
  exact u.1 x i j w ⟨fun _ z => h.1 _ (by omega),fun _ z => h.2 _ (by omega)⟩

end New18.Room
#print axioms New18.Room.locked_iff
#print axioms New18.Room.exact_of_check
#print axioms New18.Room.Exact.captured
#print axioms New18.Room.Exact.limit
