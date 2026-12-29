import Search
/-! A prime pair starts a search of the odd number one less. It cannot
find a pair in this interval. The same exhaustion branch advances the row. -/
set_option autoImplicit false
namespace TM16.Bridge
open ZeroStart S

theorem send (k j : Nat) (l r : Bits) :
    Path watch (yes (k+3) (j+2) l (false::false::r))
      (settle k (j+1) l (block 2 r)) := by
  change Path watch ⟨K,false::block (j+1) (block (k+2) (false::l)),
    true::false::false::false::r⟩ _
  unfold block
  rw [pad_s true j]
  apply (goRight (show InstrOK K true (false,true,D) from ⟨rfl,rfl⟩) _ _).trans
  apply (goRight (show InstrOK D false (false,true,O) from ⟨rfl,rfl⟩) _ _).trans
  apply (goLeft (show InstrOK O false (true,false,P) from ⟨rfl,rfl⟩) _ _).trans
  apply (goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,rfl⟩) _ _).trans
  apply (goLeft (show InstrOK Q false (false,false,E) from ⟨rfl,rfl⟩) _ _).trans
  apply (goLeft (show InstrOK E false (false,false,J) from ⟨rfl,rfl⟩) _ _).trans
  apply (goRight (show InstrOK J true (false,true,P) from ⟨rfl,rfl⟩) _ _).trans
  apply (goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,rfl⟩) _ _).trans
  apply (slide j (false::block (k+2) (false::l)) (true::false::block 2 r)).trans
  rw [pad_append]
  exact cross k (j+1) l (block 2 r)

theorem countBlock (n : Nat) (r : Bits) : ones (block n r)=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold block at *
    rw [pad_s, ones, ih, Nat.add_comm]

theorem special (l r : Bits) (q : ℕ) (even : q%2=0) :
    Path watch ⟨M,l,false::false::block (q+1) r⟩ ⟨N,false::l,false::block (q+1) r⟩ := by
  apply ZeroStart.Path.step
  have a : alarm ⟨M,l,false::false::block (q+1) r⟩ = false := by
    unfold block
    rw [pad_s, alarm, show ones (pad true q (false::r))=q from countBlock q r,even]
    rfl
  rw [watch,a]
  rfl

theorem gather (q : Nat) (l r : Bits) (even : q%2=0) :
    Path watch (settle 0 q l (block 2 r)) (point (q+3) 3 l r) := by
  change Path watch ⟨M,false::false::false::l,false::false::block (q+1) (block 2 r)⟩ _
  apply (special _ _ q even).trans
  unfold block
  rw [pad_s true q]
  apply (goRight (show InstrOK N false (true,true,N) from ⟨rfl,rfl⟩) _ _).trans
  apply (goRight (show InstrOK N true (true,true,B) from ⟨rfl,rfl⟩) _ _).trans
  apply (goAcross (show InstrOK B true (true,true,B) from ⟨rfl,rfl⟩) q _ _).trans
  rw [pad_append,pad_append]
  exact goLeft (show InstrOK B false (false,false,M) from ⟨rfl,rfl⟩) _ _

theorem noOdd {n p q : Nat} (odd : n%2=1) (sz : p+q=n) (lo : 4≤q) :
    ¬ Window n p := by
  rintro ⟨i,j,u,v,a,b,e⟩
  have hi := odd_or_two' a
  have hj := odd_or_two' b
  omega

theorem auxiliary (p q : Nat) (l r : Bits) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (odd : p%2=1) (even : Even (p+q)) :
    Path watch (yes p q l (false::false::r))
      (settle 0 (p+q-4) l (block 2 r)) := by
  have prep := send (p-3) (q-2) l r
  rw [show p-3+3=p by omega,show q-2+2=q by omega,show q-2+1=q-1 by omega] at prep
  apply prep.trans
  by_cases last : p=3
  · rw [show p-3=0 by omega,show p+q-4=q-1 by omega]
    exact ZeroStart.Path.refl _ _
  obtain ⟨m,hm⟩ := even
  have big : 5 ≤ p := by omega
  rw [show p-3=p-4+1 by omega]
  apply (next (p-4) (q-1) l (block 2 r)).trans
  rw [show p-4+2=p-2 by omega,show q-1+2=q+1 by omega]
  have a := sweep (p+q-1) (p-2) (q+1) l (block 2 r) (by omega) (by omega) (by omega)
  rcases a with ⟨_,back⟩|⟨i,j,u,v,x,y,e,_⟩
  · rwa [show p+q-1-3=p+q-4 by omega] at back
  · exact (noOdd (n:=p+q-1) (p:=p-2) (q:=q+1) (by omega)
      (by omega) (by omega) ⟨i,j,u,v,x,y,e⟩).elim

theorem grow (p q : Nat) (l r : Bits) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (odd : p%2=1) (even : Even (p+q)) :
    Path watch (yes p q l (false::false::r)) (point (p+q-1) 3 l r) := by
  apply (auxiliary p q l r hp hq odd even).trans
  rw [show p+q-1=p+q-4+3 by omega]
  obtain ⟨m,hm⟩ := even
  exact gather (p+q-4) l r (by omega)
end TM16.Bridge
#print axioms TM16.Bridge.auxiliary
#print axioms TM16.Bridge.grow
