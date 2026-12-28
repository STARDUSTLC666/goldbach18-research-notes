import GapEntry
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state local
controller uses a split right word and leaves J0 free. It is a partial
construction. No self-start or correct merge is claimed.
-/
/-!
# A gap is preserved on a left rejection

The same N0 transition can consume the marker of a failed trial.
This avoids shifting it one square per pass. It does not solve the
distinct controller problem on a rejected *right* argument.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.Gap
open Split (trial mark testTime)
open Long (baseZ firstWord gate)
variable (j0 : Slot) {p n a : ℕ}

theorem retreat (ha : 1≤a) (lt : a+1<n) (x r : Bits) :
    Go (table j0) (2*n+a+5) (gate n a x r)
      (R 1 (zero (n-2) (true::true::false::x)) (false::true::r)) := by
  obtain ⟨b,rfl⟩ : ∃ b,a=b+1 := ⟨a-1,by omega⟩
  obtain ⟨u,e⟩ : ∃ u,n-(b+1)=u+2 := ⟨n-(b+1)-2,by omega⟩
  let y := one (u+2) (false::x)
  let tail := true::r
  let z := false::tail
  unfold gate
  rw [e]
  have start := Go.sweepR (show act (table j0) 3 true=some (true,true,3) from rfl)
    (b+1) (false::y) (false::r)
  have turn : Go (table j0) 4 (R 3 (one (b+1) (false::y)) (false::r))
      (L 15 (one b (false::y)) z) := by rfl
  have back := Go.sweepL (show act (table j0) 15 true=some (true,false,15) from rfl)
    b (false::y) z
  have cross : Go (table j0) 1 (L 15 (false::y) (one b z))
      (L 2 y (false::one b z)) := by rfl
  have home := Go.sweepL (show act (table j0) 2 true=some (true,false,2) from rfl)
    (u+2) (false::x) (false::one b z)
  have restart : Go (table j0) 3 (L 2 (false::x) (one (u+2) (false::one b z)))
      (R 13 (true::true::false::x) (code u b tail)) := by rfl
  have ret := scan j0 u b (true::true::false::x) tail
  rw [show u+b+1=n-2 by omega] at ret
  exact ((((((start.plus turn).plus back).plus cross).plus home).plus restart).plus ret).time
    (by omega)

def leftTime (p : ℕ) := testTime p+(2*p+mark p+5)
def rightTime (p q : ℕ) := bothTime p q+(2*q+mark q+5)

theorem leftFail (hp : 2≤p) (bad : ¬p.Prime) (u k : ℕ) (l r : Bits) :
    Go (table j0) (leftTime p) (input p u k l r) (input (p-1) (u+1) k l r) := by
  obtain ⟨h,g⟩ := baseTest j0 hp l (code u k r)
  have pos : 1≤mark p := Nat.one_le_iff_ne_zero.mpr (fun e => bad (h.zero.mp e))
  exact g.plus (retreat j0 pos h.proper _ _)

/-- The right rejection still retains the old left word on the far left.
It begins another full trial of q−1 and leaves an extra one on the right. -/
theorem rightFail (hp : p.Prime) {u k : ℕ} (hu : 2≤u) (bad : ¬Nat.Prime (u+k))
    (l r : Bits) :
    Go (table j0) (rightTime p (u+k)) (input p u k l r)
      (trial (u+k-3) 0 (firstWord (p+1) l) (true::r)) := by
  obtain ⟨h,g⟩ := both j0 hp hu k l r
  have pos : 1≤mark (u+k) := Nat.one_le_iff_ne_zero.mpr (fun e => bad (h.zero.mp e))
  have lt := h.proper
  unfold trial
  rw [show u+k-3+1=u+k-2 by omega]
  exact g.plus (retreat j0 pos lt _ _)

end TM17.Gap
#print axioms TM17.Gap.retreat
#print axioms TM17.Gap.leftFail
#print axioms TM17.Gap.rightFail
