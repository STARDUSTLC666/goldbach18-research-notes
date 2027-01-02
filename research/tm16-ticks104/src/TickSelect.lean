import TickStop
/-! The first pair not stored by the counter is itself left on the
tape. Its rank is certified in the list of all ordered decompositions. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace TM17.Three.Count.Cells
variable {p q n m u k : ℕ}

def save (k a b : ℕ) (l : Bits) := used k (certificate a b l)

theorem chooseAt (m : ℕ) (hq : 2≤q) (lt : k < (good m q).length) (u : ℕ) :
    ∃ a b t, (good m q)[k]?=some (a,b) ∧ ∀ l r,
      Go table t (point (m+1) q l (used u (supply k r)))
        (start (save (u+k) a b l) r) := by
  induction m generalizing q k u with
  | zero => simp [good] at lt
  | succ m ih =>
    rw [good] at lt ⊢
    by_cases both : (m+2).Prime ∧ q.Prime
    · rw [ite_eq_left both] at lt ⊢
      rw [List.length_cons] at lt
      cases k with
      | zero =>
        exact ⟨_,_,_,rfl,fun l r => (accept both.1 both.2 l _).plus (skipAll u _ r)⟩
      | succ k =>
        obtain ⟨a,b,t,e,path⟩ := ih (q:=q+1) (k:=k) (by omega) (by omega) (u+1)
        rw [show u+(k+1)=u+1+k by omega]
        exact ⟨a,b,_,e,fun l r =>
          (advanceCount both.1 both.2 u l (supply k r)).plus (path l r)⟩
    · rw [ite_eq_right both] at lt ⊢
      obtain ⟨a,b,t,e,path⟩ := ih (q:=q+1) (by omega) lt u
      exact ⟨a,b,_,e,fun l r => (miss (by omega : 2≤m+2) hq both l _).plus (path l r)⟩

theorem chooseRow (hn : 4≤n) (lt : k < count n) :
    ∃ a b t, (pairs n)[k]?=some (a,b) ∧ a.Prime ∧ b.Prime ∧ a+b=n ∧ n+10≤t ∧
       ∀ l r, Go table t (start l (word n k r)) (start (save k a b l) r) := by
  obtain ⟨a,b,t,e,path⟩ := chooseAt (n-3) (by decide : 2≤2) lt 0
  obtain ⟨pa,pb,eq⟩ := (membership hn).mp (List.mem_of_getElem? e)
  rw [show n-3+1=n-2 by omega,Nat.zero_add] at path
  exact ⟨a,b,n+10+t,e,pa,pb,eq,by omega,fun l r =>
    (load hn l _).plus (path l r)⟩

end TM17.Three.Count.Cells
#print axioms TM17.Three.Count.Cells.chooseRow
