import EJOutcomes
/-! States that never halt, even when entered on an arbitrary finite tape. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM103.Stack
open ZeroStart TM102.EJ TM102.EJ.S

theorem anyF (l r : Bits) : Live (view ⟨F,l,r⟩) := by
  induction r generalizing l with
  | nil => exact atTail (.scan _ _ (by simp))
  | cons b r ih =>
    cases b
    · exact earlier (right1 (show prog F false=some (true,true,F) from rfl) _ _) (ih _)
    · exact Or.inl (oneF l r)

theorem anyN (l r : Bits) : Live (view ⟨N,l,r⟩) := by
  induction r generalizing l with
  | nil => exact atTail (.scan _ _ (by simp))
  | cons b r ih =>
    cases b
    · exact earlier (right1 (show prog N false=some (true,true,N) from rfl) _ _) (ih _)
    · exact earlier (right1 (show prog N true=some (true,true,B) from rfl) _ _)
        (Or.inl (anyB _ _))

theorem anyL (l r : Bits) : Live (view ⟨L,l,r⟩) := by
  obtain ⟨k,t,u,_,_⟩ := uncons r
  rw [rightEq L (SameBits.refl _) u]
  apply earlier (across (show prog L true=some (true,true,L) from rfl) k _ _)
  exact earlier (right1 (show prog L false=some (false,true,F) from rfl) _ _)
    (anyF _ _)

theorem afterA (s : ℕ) (l r : Bits) (pos : 1 ≤ s) :
    Live (view ⟨K,false::block s l,r⟩) := by
  obtain ⟨b,t,u⟩ := expose r
  rw [rightEq K (SameBits.refl _) u]
  cases b
  · exact earlier (right1 (show prog K false=some (false,true,N) from rfl) _ _)
      (anyN _ _)
  · obtain ⟨a,m,g,_,_⟩ := uncons t
    rw [rightEq K (SameBits.refl _) (g.cons true)]
    exact Or.inl (terminal s a l m pos)

theorem oneA (l r : Bits) : Live (view ⟨A,l,true::r⟩) := by
  obtain ⟨k,m,u,_,_⟩ := uncons r
  obtain ⟨a,t,g,_,_⟩ := uncons l
  rw [rightEq A g (u.cons true)]
  apply earlier (right1 (show prog A true=some (true,true,A) from rfl) _ _)
  apply earlier (across (show prog A true=some (true,true,A) from rfl) k _ _)
  apply earlier (right1 (show prog A false=some (false,true,K) from rfl) _ _)
  unfold block
  rw [←pad_s,pad_merge]
  exact afterA _ t m (by omega)

theorem oneI (l r : Bits) : Live (view (Lpos I l (true::r))) := by
  obtain ⟨b,m,h⟩ := expose l
  rw [leftEq I h (SameBits.refl _)]
  cases b
  · exact earlier (right1 (show prog I false=some (false,true,A) from rfl) m (true::r))
      (oneA _ _)
  · exact earlier (right1 (show prog I true=some (false,true,L) from rfl) m (true::r))
      (anyL _ _)

theorem anyH (l r : Bits) : Live (view ⟨H,l,r⟩) := by
  obtain ⟨b,z,h⟩ := expose r
  rw [rightEq H (SameBits.refl _) h]
  change Live (view (Lpos H (b::l) z))
  obtain ⟨k,m,u,_,_⟩ := uncons (b::l)
  rw [leftEq H u (SameBits.refl _)]
  apply earlier (back (show prog H true=some (true,false,H) from rfl) k _ _)
  exact earlier (left1 (show prog H false=some (true,false,I) from rfl) m _)
    (oneI _ _)

theorem anyG (l r : Bits) : Live (view ⟨G,l,r⟩) := by
  obtain ⟨b,z,h⟩ := expose r
  rw [rightEq G (SameBits.refl _) h]
  change Live (view (Lpos G (b::l) z))
  obtain ⟨k,m,u,_,_⟩ := uncons (b::l)
  rw [leftEq G u (SameBits.refl _)]
  apply earlier (back (show prog G true=some (false,false,G) from rfl) k _ _)
  exact earlier (left1 (show prog G false=some (false,false,H) from rfl) m _)
    (anyH _ _)

end TM103.Stack
#print axioms TM103.Stack.anyG
