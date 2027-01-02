import Rank106
import Rows106
/-! A uniform upper bound without any sparsity hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 25000
namespace R106.Flow
open ZeroStart Pair106
variable {m : Machine} {u : Log} {d : Bool}
theorem smallCap (s : ℕ) : cap s≤15 := by unfold cap;split <;> decide

theorem sweepingBound (fit : Fits m u) (p : onward u d) (s : ℕ) (l : s<16) (x : Tape)
    (f : clearSide d x) (t : ℕ) (hit : Stops (Infer105.step m) (place s x) t) :
    ((s=4 → prev x d=u.put 30) → Strong u d s t) ∧ t≤15 := by
  induction t using Nat.strongRecOn generalizing s x with
  | ind t ih =>
    have empty : x 0=false := f 0 (by cases d <;> simp)
    let j := col u s false
    have read : col u s (x 0)=j := by rw [empty]
    have eq : col u s false=j := rfl
    have sz : j<32 := by have k := (colID u s false).2.2; unfold j;omega
    by_cases ne : j=26
    · have die : Infer105.step m (place s x)=none := by
        simp only [Infer105.step,place,instruction fit l _ read,ne,ite_true,Option.map_none]
      have z : t=0 := by
        by_contra g
        obtain ⟨w,h,_⟩ := hit
        rw [show t=1+(t-1) by omega,iter_add] at h
        change (Infer105.step _ _).bind _=_ at h
        rw [die] at h;contradiction
      have c := picked (eq.trans ne)
      obtain ⟨rfl,a⟩ := c
      simp [z,Strong,live,cap] at a ⊢
      exact a
    by_cases g : u.dir j=d
    · let y := slide x (u.put j) d
      have run : iter (Infer105.step m) (place s x) 1=some (place (dest j) y) :=
        move fit l read ne g
      obtain ⟨le,st⟩ := stop_split run hit
      obtain ⟨fresh,v⟩ := behind f (u.put j)
      have a := (ih _ (by omega) _ (destLt j) y fresh st).1
        (fun h => v.trans (standard _ _ h))
      have b := forward sz ne eq g a
      rw [Nat.sub_add_cancel le] at b
      exact ⟨fun _ => b,le_trans b.2 (smallCap s)⟩
    have hb := back p sz ne g
    let k := col u (dest j) (prev x d)
    let r := backEnd u j (prev x d)
    obtain ⟨nk,dk,nr,dr⟩ := forwardAfter p hb (prev x d) (u.put j)
    have dj : u.dir j=(!d) := by cases d <;> cases e : u.dir j <;> first | rfl | exact (g e).elim
    let y := slide x (u.put j) (!d)
    let z := slide y (u.put k) d
    let w := slide z (u.put r) d
    obtain ⟨e1,e2,_⟩ := twice x d (u.put j) (u.put k)
    have one : iter (Infer105.step m) (place s x) 1=some (place (dest j) y) :=
      move fit l read ne dj
    have two : iter (Infer105.step m) (place (dest j) y) 1=some (place (dest k) z) :=
      move fit (destLt j) (congrArg (col u (dest j)) e1) nk dk
    have three : iter (Infer105.step m) (place (dest k) z) 1=some (place (dest r) w) :=
      move fit (destLt k) (congrArg (col u (dest k)) e2) nr dr
    obtain ⟨le,st⟩ := stop_split (followed (followed one two) three) hit
    obtain ⟨fresh,v⟩ := triple x d (u.put j) (u.put k) (u.put r) f
    have a := (ih _ (by omega) _ (destLt r) w fresh st).1
      (fun h => v.trans (standard _ _ h))
    have b := rewind p g hb eq (prev x d) a
    change 3≤t at le
    change _ → Strong u d s (t-3+3) at b
    rw [Nat.sub_add_cancel le] at b
    refine ⟨b,?_⟩
    by_cases special : j=9
    · have a' : Strong u d (dest (backEnd u 9 (prev x d))) (t-3) := by
        unfold r at a
        rw [special] at a
        exact a
      have := initialE _ a'
      omega
    refine le_trans (b ?_).2 (smallCap s)
    intro h
    have w := (picked eq).1
    unfold backward at hb
    omega

theorem bound (a : Control m) (s : Q) (t : ℕ)
    (hit : Stops (Infer105.step m) (s,Infer105.zero) t) : t≤15 := by
  have quick (h : Normal a.log) {v : ℕ} (k : Agrees a.log full v)
      (r : Bool) (e : v=walk r) : t≤15 := by
    have g := decode a.fits h k
    rw [e] at g
    rw [g] at hit
    exact ((blank _ _ r _ _).mp hit).2.2 ▸ (by decide : 0≤15)
  have slow (d : Bool) (h : onward a.log d) : t≤15 := by
    have f : clearSide d Infer105.zero := fun _ _ => rfl
    have z : place s.val Infer105.zero=(s,Infer105.zero) := by
      simp [place,idx,Nat.mod_eq_of_lt s.isLt]
    exact (sweepingBound a.fits h _ s.isLt _ f t (z.symm ▸ hit)).2
  rcases directions a.log with h|h|h|h
  · exact quick (.inl h) h false rfl
  · exact quick (.inr h) h true rfl
  · exact slow true (fun j l e => (h j l e).trans e)
  · exact slow false (fun j l e => (h j l e).trans (by simp [bit]))

end R106.Flow
#print axioms R106.Flow.bound
