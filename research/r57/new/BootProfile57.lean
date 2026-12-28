import Force56
/-! A finite-control obstruction for repeated scans. An observer sees
the complete transformation for the unary tail, with all possible
starting states. It can use any Boolean function of that transformation.
For 7 or fewer scan states the profile at 25 always equals a prime's. -/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2200000
namespace Goldbach18.Port56.Profile57
variable {k : ℕ}

def wave (f : Fin k → Fin k) : ℕ → Fin k → Fin k
  | 0 => id
  | n+1 => fun x => f (wave f n x)

lemma add (f : Fin k → Fin k) (x : Fin k) (a t : ℕ) :
    wave f (a+t) x = wave f t (wave f a x) := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg f ih

lemma move {f : Fin k → Fin k} {x : Fin k} {a d b v : ℕ}
    (e : wave f a x = wave f (a+d) x) (h : a ≤ b) (mul : d ∣ v) :
    wave f b x = wave f (b+v) x := by
  have one (j : ℕ) (l : a ≤ j) : wave f j x = wave f (j+d) x := by
    have t := congrArg (wave f (j-a)) e
    rwa [← add,← add,show a+(j-a)=j by omega,show a+d+(j-a)=j+d by omega] at t
  obtain ⟨m,rfl⟩ := mul
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ih.trans (one _ (by omega))

lemma bump {n : ℕ} (h : k < n) (g : Fin n → Fin k) :
    ∃ i j : ℕ, ∃ _t : i < j, ∃ b : j < n, g ⟨i,by omega⟩ = g ⟨j,b⟩ := by
  have y : ¬Function.Injective g := by
    intro t
    have r := Fintype.card_le_of_injective g t
    simp only [Fintype.card_fin] at r
    omega
  unfold Function.Injective at y
  push Not at y
  obtain ⟨i,j,e,t⟩ := y
  rcases lt_or_gt_of_ne t with w|w
  · exact ⟨i,j,w,j.isLt,e⟩
  exact ⟨j,i,w,i.isLt,e.symm⟩

lemma orbit {m : ℕ} (h : k ≤ m) (f : Fin k → Fin k) (x : Fin k) :
    ∃ a d : ℕ, 0 < d ∧ a+d ≤ m ∧ wave f a x = wave f (a+d) x := by
  obtain ⟨i,j,t,b,e⟩ := bump (show k < m+1 by omega) (fun i => wave f i.val x)
  exact ⟨i,j-i,by omega,by omega,by rw [show i+(j-i)=j by omega]; exact e⟩

/-- At most m states lie outside r distinct points of a cycle. A
path of length m hits the cycle or repeats among its own points. -/
lemma span {r m d p v : ℕ} {f : Fin k → Fin k} {z : Fin k}
    (sz : k ≤ r+m) (enough : m ≤ p) (small : ∀ i : ℕ, 0 < i → i ≤ m → i ∣ v)
    (cyc : wave f 0 z = wave f (0+d) z) (mul : d ∣ v)
    (dist : ∀ i j, i < j → j < r → wave f i z ≠ wave f j z) :
    wave f p = wave f (p+v) := by
  funext y
  obtain ⟨i,j,t,b,e⟩ := bump (show k < r+m+1 by omega)
    (fun i => if i.val<r then wave f i.val z else wave f (i.val-r) y)
  change (if i < r then wave f i z else wave f (i-r) y) =
    (if j < r then wave f j z else wave f (j-r) y) at e
  split_ifs at e with a c c
  · exact (dist i j t c e).elim
  · have e' (u : ℕ) : wave f (j-r+u) y = wave f (i+u) z := by
      rw [add,add,e]
    have g := move cyc (show 0 ≤ i+(p-(j-r)) by omega) mul
    have w := e' (p-(j-r))
    have x := e' (p-(j-r)+v)
    rw [show j-r+(p-(j-r))=p by omega] at w
    rw [show j-r+(p-(j-r)+v)=p+v by omega,← Nat.add_assoc] at x
    exact w.trans (g.trans x.symm)
  · omega
  have eq : wave f (i-r) y = wave f ((i-r)+(j-i)) y := by
    rwa [show i-r+(j-i)=j-r by omega]
  exact move eq (by omega) (small _ (by omega) (by omega))

/-- Four fixed primes suffice as witnesses. -/
theorem mirror (h : k ≤ 7) (f : Fin k → Fin k) :
    wave f 10=wave f 22 ∨ wave f 2=wave f 22 ∨
    wave f 16=wave f 22 ∨ wave f 8=wave f 22 := by
  by_cases w : wave f 10=wave f 22
  · exact .inl w
  have b : ∃ x, wave f 10 x ≠ wave f 22 x := by
    by_contra! c
    exact w (funext c)
  obtain ⟨x,e⟩ := b
  obtain ⟨a,d,t,u,g⟩ := orbit h f x
  have lo : 5 ≤ d := by
    by_contra! n
    exact e (move g (by omega : a ≤ 10)
      (show d ∣ 12 by interval_cases d <;> decide))
  let z := wave f a x
  have cyc : wave f 0 z=wave f (0+d) z := by
    unfold z
    rw [← add,← add]
    simpa using g
  have dist : ∀ i j, i < j → j < 5 → wave f i z ≠ wave f j z := by
    intro i j ij hj h0
    unfold z at h0
    rw [← add,← add,show a+j=a+i+(j-i) by omega] at h0
    have v : j-i ∣ 12 := by
      generalize z' : j-i = n
      have p : 0 < n := by omega
      have q : n<5 := by omega
      interval_cases n <;> decide
    exact e (move h0 (by omega : a+i ≤ 10) v)
  have aux (n : ℕ) (hp : 2 ≤ n) (hv : d ∣ 22-n) (he : 2 ∣ 22-n) (hn : n<22) :
      wave f n = wave f 22 := by
    have small (i : ℕ) (hp : 0 < i) (hi : i ≤ 2) : i ∣ 22-n := by
      interval_cases i
      · exact one_dvd _
      exact he
    have h0 := span (show k ≤ 5+2 by omega) hp small cyc hv dist
    rwa [show n+(22-n)=22 by omega] at h0
  right
  have hi : d ≤ 7 := by omega
  interval_cases d
  · exact .inl (aux 2 le_rfl (by decide) (by decide) (by decide))
  · exact .inr (.inl (aux 16 (by decide) (by decide) (by decide) (by decide)))
  exact .inr (.inr (aux 8 (by decide) (by decide) (by decide) (by decide)))

/-- This semantic scan condition needs only progress, and applies
to the actual reachability of the larger target from C(2,q). -/
structure Profile (f : Plug) (k : ℕ) where
  tag : Fin k → Fin k
  progress : Progress f
  depends : ∀ i j : ℕ, 0 < i → 0 < j → wave tag i=wave tag j →
    (grows f 2 (i+3) ↔ grows f 2 (j+3))

variable {f : Plug}

lemma clash (d : Profile f k) {i j : ℕ} (u : 0 < i) (v : 0 < j)
    (e : wave d.tag i=wave d.tag j)
    (p : (i+3).Prime) (q : ¬(j+3).Prime)
    (hp : RightAtTwo f (i+3)) (hq : RightAtTwo f (j+3)) : False :=
  d.progress.exclusive (by omega) ⟨(d.depends i j u v e).mp (hp.1 p),hq.2 q⟩

theorem upper (d : Profile f k) (h : k ≤ 7)
    (ok : ∀ q, 2 ≤ q → q ≤ 24 → RightAtTwo f q) : ¬RightAtTwo f 25 := by
  intro bad
  rcases mirror h d.tag with e|e|e|e <;>
    exact clash d (by decide) (by decide) e (by decide +kernel) (by decide +kernel)
      (ok _ (by decide) (by decide)) bad

end Goldbach18.Port56.Profile57
#print axioms Goldbach18.Port56.Profile57.span
#print axioms Goldbach18.Port56.Profile57.mirror
#print axioms Goldbach18.Port56.Profile57.upper
