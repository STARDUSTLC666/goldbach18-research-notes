import EJConsume
/-! Arbitrary partial divider positions and the three universal entries. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM103.Stack
open ZeroStart TM102.EJ TM102.EJ.S

/-- The rotating division window need not be at its canonical phase. -/
theorem spin (a b s t : ℕ) (l r : Bits) (sl : 1 ≤ s) :
    ∃ x y z, x+y=a+b ∧ 1≤z ∧
      Runs (ringPos marks code a b s t l r) (atK marks code x y z l r) := by
  induction t generalizing a b s with
  | zero => exact ⟨a,b,s,rfl,sl,readResult core _ _ _ _ _⟩
  | succ t ih =>
    cases b with
    | zero =>
      obtain ⟨x,y,z,eq,lo,run⟩ := ih 0 a (s+1) (by omega)
      exact ⟨x,y,z,by omega,lo,(rotateReset core a s t l r).trans run⟩
    | succ b =>
      obtain ⟨x,y,z,eq,lo,run⟩ := ih (a+1) b (s+1) (by omega)
      exact ⟨x,y,z,by omega,lo,(rotateStep core a b s t l r).trans run⟩

theorem spinning (a b s t : ℕ) (l r : Bits) (sl : 1 ≤ s) :
    Land (view (ringPos marks code a b s t l r)) := by
  induction h : a+b using Nat.strongRecOn generalizing a b s t with
  | ind n ih =>
    obtain ⟨x,y,z,e,u,path⟩ := spin a b s t l r sl
    apply pull path
    cases y with
    | zero => exact terminal z x l r u
    | succ y =>
      apply pull (reduceBound core x y z l r)
      apply pull (launch core (x+y) z l r)
      exact ih (x+y) (by omega) 0 (x+y) 1 z (by omega) (by omega)

theorem expose (l : Bits) : ∃ b t, SameBits l (b::t) := by
  cases l with
  | nil => exact ⟨false,[],(SameBits.zeros 1).symm⟩
  | cons b l => exact ⟨b,l,SameBits.refl _⟩

theorem rightEq (s : S) {l l' r r' : Bits} (u : SameBits l l') (v : SameBits r r') :
    view ⟨s,l,r⟩ = view ⟨s,l',r'⟩ := runsame rfl u v

theorem leftEq (s : S) {l l' r r' : Bits} (u : SameBits l l') (v : SameBits r r') :
    view (Lpos s l r) = view (Lpos s l' r') := by
  have h : front l=front l' := by unfold front;rw [List.headD_eq_getD,List.headD_eq_getD];exact u 0
  refine runsame rfl ?_ ?_
  · intro i
    change l.tail.getD i false=l'.tail.getD i false
    rw [after_tail,after_tail]
    exact u _
  · change SameBits (front l::r) (front l'::r')
    rw [h]
    exact v.cons _

theorem enteredG (l r : Bits) : Land (view (Lpos G l (true::r))) := by
  obtain ⟨b,v,hb,_,_⟩ := uncons l
  obtain ⟨s,w,hs,_,_⟩ := uncons v
  obtain ⟨t,m,ht,_,_⟩ := uncons w
  obtain ⟨a,z,ha,_,_⟩ := uncons r
  have h := hb.trans (pack (hs.trans (pack ht s)) b)
  rw [leftEq G h (ha.cons true)]
  exact pull (rebuild core a b s t m z) (spinning a b (s+1) t m z (by omega))

theorem oneC (l r : Bits) : Land (view ⟨C,l,true::r⟩) :=
  pull (left1 (show prog C true=some (true,false,G) from rfl) l r) (enteredG l r)

theorem oneB (l r : Bits) : Land (view ⟨B,l,true::r⟩) := by
  obtain ⟨k,m,h,_,_⟩ := uncons r
  rw [rightEq B (SameBits.refl l) (h.cons true)]
  apply pull (right1 (show prog B true=some (true,true,B) from rfl) _ _)
  apply pull (across (show prog B true=some (true,true,B) from rfl) k _ _)
  rw [pad_append,pad_s]
  apply pull (left1 (show prog B false=some (false,false,C) from rfl) _ _)
  exact oneC _ _

theorem enteredM (l r : Bits) : Land (view (Lpos M l (true::r))) := by
  obtain ⟨b,m,h⟩ := expose l
  rw [leftEq M h (SameBits.refl _)]
  cases b
  · exact pull (right1 (show prog M false=some (false,true,B) from rfl) m (true::r))
      (oneB (false::m) r)
  · exact pull (left1 (show prog M true=some (true,false,G) from rfl) m (true::r))
      (enteredG m (true::r))

theorem oneF (l r : Bits) : Land (view ⟨F,l,true::r⟩) :=
  pull (left1 (show prog F true=some (true,false,M) from rfl) l r) (enteredM l r)

/-- No restrictions whatsoever on the two finite tape words. -/
theorem anyC (l r : Bits) : Land (view ⟨C,l,r⟩) := by
  obtain ⟨b,z,h⟩ := expose r
  rw [rightEq C (SameBits.refl _) h]
  cases b
  · apply pull (left1 (show prog C false=some (true,false,F) from rfl) _ _)
    obtain ⟨a,m,e⟩ := expose l
    rw [leftEq F e (SameBits.refl _)]
    cases a
    · exact pull (right1 (show prog F false=some (true,true,F) from rfl) m (true::z))
        (oneF (true::m) z)
    · exact oneF m (true::z)
  · exact oneC _ _

theorem anyB (l r : Bits) : Land (view ⟨B,l,r⟩) := by
  obtain ⟨b,z,h⟩ := expose r
  rw [rightEq B (SameBits.refl _) h]
  cases b
  · exact pull (left1 (show prog B false=some (false,false,C) from rfl) _ _)
      (anyC _ _)
  · exact oneB _ _

theorem anyM (l r : Bits) : Land (view ⟨M,l,r⟩) := by
  obtain ⟨b,z,h⟩ := expose r
  rw [rightEq M (SameBits.refl _) h]
  cases b
  · exact pull (right1 (show prog M false=some (false,true,B) from rfl) _ _)
      (anyB _ _)
  · exact pull (left1 (show prog M true=some (true,false,G) from rfl) _ _)
      (enteredG _ _)

theorem arbitraryInput (l r : Bits) : Escapes (view ⟨C,l,r⟩) :=
  safe (anyC l r)

end TM103.Stack
#print axioms TM103.Stack.anyC
#print axioms TM103.Stack.arbitraryInput
