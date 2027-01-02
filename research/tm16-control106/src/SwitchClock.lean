import SwitchInput
import SwitchEvents
/-! Separate the two possible printed results and synchronize the five
concrete machines at their first local signal. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace TM104.Switch
open ZeroStart S
variable {m : Mode} {n t p q : ℕ} {ok : Bool} {z : Zipper S}

def best (n p q : ℕ) := p.Prime ∧ q.Prime ∧ p+q=n ∧
  ∀ i j : ℕ, i.Prime → j.Prime → i+j=n → i≤p

def printed (p q : ℕ) := printPair p q [] (pad false 2 [])
def exhausted (n : ℕ) := settle 0 (n-3) [] (pad false 2 [])

def Answer (n : ℕ) (ok : Bool) (z : Zipper S) : Prop :=
  if ok then ∃ p q, best n p q ∧ z=printed p q
  else ¬HasPair n ∧ z=exhausted n

theorem answerIff (h : Answer n ok z) : ok=true ↔ HasPair n := by
  cases ok with
  | false =>
    change ¬HasPair n ∧ _ at h
    exact ⟨fun v => by contradiction, fun g => (h.1 g).elim⟩
  | true =>
    obtain ⟨p,q,⟨a,b,c,_⟩,_⟩ : ∃ p q, best n p q ∧ z=printed p q := h
    exact ⟨fun _ => ⟨p,q,a,b,c⟩,fun _ => rfl⟩

theorem shape (h : Answer n ok z) :
    Exit ok z ∧ ∃ l r, z=⟨response ok,false::l,false::r⟩ := by
  cases ok with
  | false =>
    obtain ⟨_,rfl⟩ : ¬HasPair n ∧ z=exhausted n := h
    refine ⟨⟨rfl,rfl,rfl,?_⟩,⟨_,_,rfl⟩⟩
    unfold exhausted settle Lpos block
    rw [pad_s true]
    rfl
  | true =>
    obtain ⟨p,q,_,rfl⟩ : ∃ p q, best n p q ∧ z=printed p q := h
    exact ⟨⟨rfl,rfl,rfl,rfl⟩,⟨_,_,rfl⟩⟩

theorem run (n : ℕ) (hn : 4≤n) :
    ∃ (ok : Bool) (z : Zipper S) (t : ℕ), Answer n ok z ∧
      iter (tick prog) (start n 2) t=some z := by
  by_cases small : n=4
  · subst n
    refine ⟨true,printed 2 2,20,?_,rfl⟩
    change ∃ p q, best 4 p q ∧ printed 2 2=printed p q
    refine ⟨2,2,⟨by decide,by decide,rfl,?_⟩,rfl⟩
    intro i j _ hj e
    have := hj.two_le
    omega
  rcases two n (by omega) with ⟨miss,t,g⟩|⟨p,q,hp,hq,e,lo,c,t,g⟩
  · refine ⟨false,_,t,?_,g⟩
    exact (show ¬HasPair n ∧ _ from ⟨miss,rfl⟩)
  · refine ⟨true,_,t,?_,g⟩
    change ∃ i j, best n i j ∧ printed p q=printed i j
    exact ⟨p,q,⟨hp,hq,e,maxFirst lo c⟩,rfl⟩

def First (m : Mode) (n t : ℕ) (y : Frame m) : Prop :=
    iter (step m) (input m n) t=some y ∧ signal y ∧
    ∀ j, j<t → ∃ x, iter (step m) (input m n) j=some x ∧ ¬signal x

theorem synchronized (n : ℕ) (hn : 4≤n) :
    ∃ (ok : Bool) (z : Zipper S) (t : ℕ), Answer n ok z ∧
      n≤t+3 ∧ (ok=true ↔ HasPair n) ∧ ∀ m : Mode,
      First m n t (view m z) ∧ (view m z).2 2=(!ok) := by
  obtain ⟨b,w,u,a,r⟩ := run n hn
  have e := (shape a).1
  refine ⟨b,w,u,a,delay n u w hn r (exitStop e),answerIff a,fun m => ?_⟩
  obtain ⟨s,v⟩ := visible e m
  unfold First
  rw [geometry _ _ hn]
  exact ⟨⟨project m r,s,silent r e m⟩,v⟩

end TM104.Switch
#print axioms TM104.Switch.synchronized
