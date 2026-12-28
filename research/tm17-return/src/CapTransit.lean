import CapLine
/-! Right rejection, even bridge, and continuation at the next odd pair.
The cap at the final odd entry is 3. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Cap

def roll : Hole
  | 3 => (none,some (false,true,13))
  | 13 => (some (true,false,15),some (true,false,12))
  | 14 => (some (true,false,16),none)
  | 15 => (some (false,false,13),some (false,false,13))
  | 16 => (some (false,false,15),some (true,false,16))
  | _ => (none,none)

abbrev machine := table (ctl roll)
variable {n p q u v d a : ℕ}

theorem dropTwo (hn : 5≤n) (l r : Bits) :
    Go machine 10 (gate n 1 l r) (entry (n-1) 3 l (true::r)) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+5 := ⟨n-5,by omega⟩
  rw [entry_raw (by omega) (by omega)]
  rfl

/-- The split in the failed right argument is recycled into the new code. -/
theorem retract (hp : 4≤p) (ha : 2≤a) (hq : a<q) (l r : Bits) :
    Go machine (q-a+10) (gate q a (one p (false::l)) r)
      (entry (p-1) 2 l (payload (q-a) (a-1) r)) := by
  obtain ⟨k,rfl⟩ : ∃ k,a=k+2 := ⟨a-2,by omega⟩
  let x := false::one p (false::l)
  let y := true::false::one (k+1) (false::r)
  have first : Go machine 4 (gate q (k+2) (one p (false::l)) r)
      (L 16 (one (q-(k+2)) x) y) := rfl
  have scan := Go.sweepL (show act machine 16 true=some (true,false,16) from rfl)
    (q-(k+2)) x y
  unfold y at scan
  rw [rep_push] at scan
  have out : Go machine 6 (L 16 x (payload (q-(k+2)) (k+1) r))
      (entry (p-1) 2 l (payload (q-(k+2)) (k+1) r)) := by
    obtain ⟨j,rfl⟩ : ∃ j,p=j+4 := ⟨p-4,by omega⟩
    rw [entry_raw (by omega) (by omega)]
    rfl
  exact ((first.plus scan).plus out).time (by omega)

theorem bridge (hn : 5≤n) (he : 2 ∣ n) (l r : Bits) :
    Go machine (time n 2+10) (entry n 2 l r) (entry (n-1) 3 l (true::r)) := by
  obtain ⟨a,h,g⟩ := test (ctl roll) (by omega : 1≤2) (show 2<n by omega) l r
  have := h.below
  have ge : 1≤a := by
    by_contra! small
    exact h.maximal 2 (by omega) (by omega) he
  rw [show a=1 by omega] at g
  exact g.plus (dropTwo hn l r)

theorem backTwo (hp : 6≤p) (even : 2 ∣ (p-1)) (ha : 2≤a) (hq : a<q)
    (l r : Bits) :
    Go machine (q-a+10 + (time (p-1) 2+10))
      (gate q a (one p (false::l)) r)
      (entry (p-2) 3 l (payload (q-a+1) (a-1) r)) :=
  (retract (by omega) ha hq l r).plus (bridge (by omega) even l _)

theorem markerOdd (h : Marker q (q-1) (a+1)) (odd : ¬2 ∣ q) : 2≤a+1 := by
  by_contra! small
  have := h.divisor
  rw [show a+1+1=2 by omega] at this
  exact odd this

def retreatTime (p q d a : ℕ) :=
  time p d + (q+1) + time q (q-1) + (q-a+10 + (time (p-1) 2+10))

theorem rightComposite (hp : p.Prime) (large : 6≤p) (even : 2 ∣ p-1)
    (bad : ¬q.Prime) (odd : ¬2 ∣ q) (lo : 1≤d) (hi : d<p)
    (eq : q=u+v+2) (l r : Bits) :
    ∃ a, Marker q (q-1) a ∧ 2≤a ∧
    Go machine (retreatTime p q d a) (entry p d l (payload u v r))
      (entry (p-2) 3 l (payload (q-a+1) (a-1) r)) := by
  obtain ⟨a,m,g⟩ := rejected (ctl roll) (show q-1<q by omega) (by omega)
    (full (by omega)) bad (one p (false::l)) r
  have ma := markerOdd m odd
  have mb := m.below
  have f := passPrime (ctl roll) hp lo hi l (payload u v r)
  have y := (f.plus (startRight roll eq p l r)).plus g
  exact ⟨a+1,m,ma,y.plus (backTwo large even ma (by omega) l r)⟩

theorem recoverAndReset (hp : p.Prime) (large : 6≤p) (even : 2 ∣ p-1)
    (bad : ¬q.Prime) (odd : ¬2 ∣ q) (lo : 1≤d) (hi : d<p)
    (eq : q=u+v+2) (left : (p-2).Prime) (right : (q+2).Prime) (l r : Bits) :
    ∃ a, Marker q (q-1) a ∧
    run machine (view (entry p d l (payload u v (false::r))))
      (retreatTime p q d a + gain (p-2) (q+2) 3) =
        some (view (entry (p+q) (q+2) l (true::false::r))) := by
  obtain ⟨a,m,ma,g⟩ := rightComposite hp large even bad odd lo hi eq l (false::r)
  have mb := m.below
  have z := doublePrime roll left right (by omega : 1≤3) (by omega)
    (show q+2=(q-a+1)+(a-1)+2 by omega) l r
  rw [show p-2+(q+2)=p+q by omega] at z
  exact ⟨a,m,iterate_sound (g.plus z)⟩

end TM17.Cap
#print axioms TM17.Cap.retract
#print axioms TM17.Cap.bridge
#print axioms TM17.Cap.rightComposite
#print axioms TM17.Cap.recoverAndReset
