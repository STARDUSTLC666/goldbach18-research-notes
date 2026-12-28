import LiftTrial
/-! The new double-turn controller. The two blocks of the right number
have lengths u and k, with q = u+k+1. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Lift

def word (u k : ℕ) (r : Bits) := one u (false::one k (false::r))

def entry (p u k : ℕ) (l r : Bits) :=
  trial (p-2) 0 (false::false::l) (word u k r)

theorem turn (a : ℕ) (l r : Bits) :
    Go board (a+3) (R 3 (one (a+1) (false::l)) (false::r))
      (L 9 l (false::one a (false::true::r))) := by
  have st : Go board 2 (R 3 (one (a+1) (false::l)) (false::r))
      (L 15 (one a (false::l)) (false::true::r)) := rfl
  have sc := Go.sweepL (show act board 15 true=some (true,false,15) from rfl)
    a (false::l) (false::true::r)
  have en : Go board 1 (L 15 (false::l) (one a (false::true::r)))
      (L 9 l (false::one a (false::true::r))) := rfl
  exact ((st.plus sc).plus en).time (by omega)

variable {n p q u v a : ℕ}

theorem again (hn : 2≤n) (l r : Bits) :
    Go board (n+5) (L 9 (one n (false::l)) (false::r))
      (L 9 l (false::one (n-1) (false::true::r))) := by
  obtain ⟨x,rfl⟩ : ∃ x,n=x+2 := ⟨n-2,by omega⟩
  have st : Go board 3 (L 9 (one (x+2) (false::l)) (false::r))
      (R 3 (one (x+2) (false::l)) (false::r)) := rfl
  exact (st.plus (turn (x+1) l r)).time (by omega)

theorem reject (ha : 0<a) (hn : a+2≤n) (l r : Bits) :
    Go board (n+a+7) (gate n a l r)
      (L 9 l (false::one (n-a-1) (false::one a (false::true::r)))) := by
  obtain ⟨x,rfl⟩ : ∃ x,a=x+1 := ⟨a-1,by omega⟩
  let tail := one (n-(x+1)) (false::l)
  have sc := Go.sweepR (show act board 3 true=some (true,true,3) from rfl)
    (x+1) (false::tail) (false::r)
  have st := sc.plus (turn x tail r)
  exact (st.plus (again (by omega : 2≤n-(x+1)) l (one x (false::true::r)))).time (by omega)

theorem wipe (x k : ℕ) (l r : Bits) :
    Go board (x+k+1)
      (R 13 (true::true::false::l) (word x k r)) (trial (x+k) 0 l r) := by
  let z := true::true::false::l
  have sc := Go.sweepR (show act board 13 true=some (false,true,13) from rfl)
    x z (false::one k (false::r))
  have mid : Go board 1 (R 13 (zero x z) (false::one k (false::r)))
      (R 1 (zero (x+1) z) (one k (false::r))) := rfl
  have last := Go.sweepR (show act board 1 true=some (false,true,1) from rfl)
    k (zero (x+1) z) (false::r)
  unfold zero at last
  rw [rep_add,show k+(x+1)=x+k+1 by omega] at last
  exact ((sc.plus mid).plus last).time (by omega)

theorem restore (hn : 2≤n) (a : ℕ) (l r : Bits) :
    Go board (n+a+5) (L 9 (false::false::l) (false::word n a r))
      (trial (n+a-2) 0 (false::false::l) r) := by
  obtain ⟨x,rfl⟩ : ∃ x,n=x+2 := ⟨n-2,by omega⟩
  have st : Go board 6 (L 9 (false::false::l) (false::word (x+2) a r))
      (R 13 (true::true::false::false::false::l) (word x a r)) := rfl
  rw [show x+2+a-2=x+a by omega]
  exact (st.plus (wipe x a (false::false::l) r)).time (by omega)

theorem join (hp : 3≤p) (v : ℕ) (l r : Bits) :
    Go board (2*p+v+10)
      (L 9 (one p (false::false::false::l)) (false::one v (false::r)))
      (trial (p+v-2) 0 (false::false::l) r) := by
  have st := again (by omega : 2≤p) (false::false::l) (one v (false::r))
  have en := restore (by omega : 2≤p-1) (v+1) l r
  rw [show p-1+(v+1)=p+v by omega] at en
  exact (st.plus en).time (by omega)

theorem advance (p : ℕ) (hu : 0<u) (k : ℕ) (eq : u+k+1=q) (l r : Bits) :
    Go board (q+3) (gate p 0 (false::false::l) (word u k r))
      (trial (q-2) 0 (one p (false::false::false::l)) r) := by
  obtain ⟨x,rfl⟩ : ∃ x,u=x+1 := ⟨u-1,by omega⟩
  let y := one p (false::false::false::l)
  have st : Go board 4 (gate p 0 (false::false::l) (word (x+1) k r))
      (R 13 (true::true::false::y) (word x k r)) := rfl
  rw [show q-2=x+k by omega]
  exact (st.plus (wipe x k y r)).time (by omega)

theorem double (hp : 3≤p) (hq : 3≤q) (l r : Bits) :
    Go board (2*(p+q)+16)
      (gate q 0 (one p (false::false::false::l)) (false::false::r))
      (entry (p+q-1) 2 0 l r) := by
  let y := one p (false::false::false::l)
  have st : Go board 5 (gate q 0 y (false::false::r))
      (R 3 (one q (false::y)) (false::true::false::false::r)) := rfl
  have tr := turn (q-1) y (true::false::false::r)
  rw [show q-1+1=q by omega] at tr
  have en := join hp (q-1) l (word 2 0 r)
  rw [show p+(q-1)=p+q-1 by omega] at en
  exact ((st.plus tr).plus en).time (by omega)

theorem splitRight (hp : 3≤p) (ha : 0<a) (hq : a+2≤q) (l r : Bits) :
    Go board (2*(p+q)+16)
      (gate q a (one p (false::false::false::l)) (false::r))
      (entry (p+q-a-1) a 1 l r) := by
  have st := reject ha hq (one p (false::false::false::l)) (false::r)
  have en := join hp (q-a-1) l (word a 1 r)
  rw [show p+(q-a-1)=p+q-a-1 by omega] at en
  exact (st.plus en).time (by omega)

theorem splitLeft (ha : 0<a) (hp : a+3≤p) (u k : ℕ) (l r : Bits) :
    Go board (2*p+a+11) (gate p a (false::false::l) (word u k r))
      (entry (p-1) (u+1) k l r) := by
  have st := reject ha (by omega : a+2≤p) (false::false::l) (word u k r)
  have en := restore (by omega : 2≤p-a-1) a l (word (u+1) k r)
  rw [show p-a-1+a=p-1 by omega] at en
  exact (st.plus en).time (by omega)

end TM17.Lift
#print axioms TM17.Lift.double
#print axioms TM17.Lift.splitRight
#print axioms TM17.Lift.splitLeft
