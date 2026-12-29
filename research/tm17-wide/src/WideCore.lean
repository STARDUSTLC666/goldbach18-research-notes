import CapLine
/-! Reuse the Cap17 trial arithmetic. The new control erases the entire
factor split. This permits a full-bound return and a clean right operand
for every composite, independent of the marker size. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Wide
open Cap (entry entry_raw payload gate time)

def control : Cap.Hole
  | 3 => (some (true,true,12),some (true,false,14))
  | 12 => (some (false,false,14),some (false,true,11))
  | 13 => (some (false,false,16),some (true,true,13))
  | 14 => (some (true,true,13),some (false,false,16))
  | 15 => (some (false,false,3),some (true,false,15))
  | 16 => (some (false,true,8),some (false,false,15))
  | _ => (none,none)

abbrev machine := Cap.table control
variable {p q a n m u v : ℕ}

/-- The split right input is accepted for all possible splits. -/
theorem startRight (eq : q=u+v+2) (p : ℕ) (l r : Bits) :
    Go machine (q+1) (gate p 0 l (payload u v r))
      (entry q (q-1) (one p (false::l)) r) := by
  let x := false::true::false::one p (false::l)
  let y := false::one v (false::r)
  have first : Go machine 2 (gate p 0 l (payload u v r))
      (R 11 x (one u y)) := rfl
  have scan := Go.sweepR (show act machine 11 true=some (true,true,11) from rfl)
    u x y
  have mid : Go machine 1 (R 11 (one u x) y)
      (R 1 (one (u+1) x) (one v (false::r))) := rfl
  have endScan := Go.sweepR (show act machine 1 true=some (true,true,1) from rfl)
    v (one (u+1) x) (false::r)
  unfold one at endScan
  rw [rep_add,show v+(u+1)=q-1 by omega] at endScan
  rw [entry_raw (by omega) (by omega),show q-(q-1)=1 by omega]
  exact (((first.plus scan).plus mid).plus endScan).time (by omega)

/-- D1 O0 N1^a N0 Q1 P1^n.  At the end, n ones are followed
by two zeros, regardless of the original marker. -/
theorem fuse (ha : 1≤a) (hn : a<n) (l r : Bits) :
    Go machine (a+n+4) (gate n a l r)
      (L 15 (false::l) (one n (false::false::r))) := by
  let x := true::one (n-a) (false::l)
  let y := false::r
  have h : Go machine 2 (gate n a l r) (R 13 x (one a y)) := by
    obtain ⟨k,rfl⟩ : ∃ k,a=k+1 := ⟨a-1,by omega⟩
    rfl
  have g := Go.sweepR (show act machine 13 true=some (true,true,13) from rfl)
    a x y
  unfold one x at g
  rw [rep_push,rep_add,show a+1+(n-a)=n+1 by omega] at g
  have drop : Go machine 2 (R 13 (one (n+1) (false::l)) y)
      (L 15 (one n (false::l)) (false::y)) := rfl
  have scan := Go.sweepL (show act machine 15 true=some (true,false,15) from rfl)
    n (false::l) (false::y)
  exact (((h.plus g).plus drop).plus scan).time (by omega)

/-- P0 D1 O1 Q1 arrange the rightmost three cells of the old p. -/
theorem cut (hp : 5≤p) (l r : Bits) :
    Go machine (p+1)
      (L 15 (false::one p l) r)
      (L 15 l (one (p-3) (false::false::true::false::r))) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+5 := ⟨p-5,by omega⟩
  let y := false::false::true::false::r
  have h : Go machine 4 (L 15 (false::one (k+5) l) r)
      (L 15 (one (k+2) l) y) := rfl
  have scan := Go.sweepL (show act machine 15 true=some (true,false,15) from rfl)
    (k+2) l y
  exact (h.plus scan).time (by omega)

def guards (l : Bits) := false::false::false::l

theorem refill (hm : 2≤m) (l r : Bits) :
    Go machine (m+8) (L 15 (guards l) (one m (false::false::r)))
      (entry (m+1) m (false::l) r) := by
  obtain ⟨k,rfl⟩ : ∃ k,m=k+2 := ⟨m-2,by omega⟩
  let x := false::true::false::false::l
  let y := false::false::r
  have h : Go machine 8 (L 15 (guards l) (one (k+2) y))
      (R 11 x (one (k+1) y)) := rfl
  have g := Go.sweepR (show act machine 11 true=some (true,true,11) from rfl)
    (k+1) x y
  have z : Go machine 1 (R 11 (one (k+1) x) y)
      (entry (k+2+1) (k+2) (false::l) r) := by
    rw [entry_raw (by omega) (by omega),show k+2+1-(k+2)=1 by omega]
    rfl
  exact ((h.plus g).plus z).time (by omega)

theorem restore (hp : 5≤p) (ha : 1≤a) (hq : a<q) (l r : Bits) :
    Go machine (2*p+q+a+10) (gate q a (one p (guards l)) r)
      (entry (p-2) (p-3) (false::l) (payload 0 q (false::r))) := by
  have h := fuse ha hq (one p (guards l)) r
  let tail := one q (false::false::r)
  have g := cut hp (guards l) tail
  have z := refill (show 2≤p-3 by omega) l (true::false::tail)
  rw [show p-3+1=p-2 by omega] at z
  exact ((h.plus g).plus z).time (by omega)

theorem grow (hn : 2≤n) (ha : 1≤a) (hi : a<n) (l r : Bits) :
    Go machine (2*n+a+12) (gate n a (false::false::l) r)
      (entry (n+1) n (false::l) r) :=
  ((fuse ha hi (false::false::l) r).plus (refill hn l r)).time (by omega)

end TM17.Wide
#print axioms TM17.Wide.startRight
#print axioms TM17.Wide.fuse
#print axioms TM17.Wide.refill
#print axioms TM17.Wide.restore
#print axioms TM17.Wide.grow
