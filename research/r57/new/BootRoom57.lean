import BootTight57
/-! A budget argument for transformations on nine points. Two
incompatible powers would consume disjoint reserves of points. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Goldbach18.Port56.Profile57
variable {k r m d a n t : ℕ} {f : Fin k → Fin k} {x : Fin k}

lemma fixedImage (e : wave f a x = wave f (a+d) x)
    (h : d ∣ t) (n : ℕ) :
    wave f 0 (wave f n (wave f a x)) = wave f (0+t) (wave f n (wave f a x)) := by
  rw [←add,←add,←add,←add]
  simpa only [Nat.add_zero,Nat.zero_add,Nat.add_assoc] using
    move e (show a ≤ a+n by omega) h

lemma avoids {y : Fin k} (g : wave f n x ≠ wave f (n+t) x)
    (p : wave f 0 y=wave f (0+t) y) {i : ℕ} (h : i ≤ n) :
    wave f i x ≠ y := by
  intro e
  rw [←e,←add,←add] at p
  rw [Nat.add_zero,Nat.zero_add] at p
  exact g (move p h (dvd_refl _))

/-- If the first m+1 samples avoid r distinct points, then one of
those m+1 samples must have already occurred. -/
lemma outside (z : ℕ → Fin k) (sz : k ≤ r+m)
    (dist : ∀ i j, i < j → j < r → z i ≠ z j)
    (away : ∀ i j, i ≤ m → j < r → wave f i x ≠ z j) :
    ∃ a d : ℕ, 0 < d ∧ a+d ≤ m ∧ wave f a x = wave f (a+d) x := by
  obtain ⟨i,j,h,b,e⟩ := bump (show k < r+m+1 by omega)
    (fun i => if i.val < r then z i.val else wave f (i.val-r) x)
  change (if i < r then z i else wave f (i-r) x) =
    (if j < r then z j else wave f (j-r) x) at e
  split_ifs at e with a c c
  · exact (dist i j h c e).elim
  · exact (away _ _ (by omega) a e.symm).elim
  · omega
  exact ⟨i-r,j-i,by omega,by omega,by rwa [show i-r+(j-i)=j-r by omega]⟩

lemma reserve (z : ℕ → Fin k) (sz : k ≤ r+m)
    (dist : ∀ i j, i < j → j < r → z i ≠ z j)
    (fixed : ∀ i, i < r → wave f 0 (z i) = wave f (0+t) (z i))
    (small : ∀ i : ℕ, 0 < i → i ≤ m → i ∣ t) :
    wave f m = wave f (m+t) := by
  funext y
  by_contra g
  obtain ⟨a,d,h,b,e⟩ := outside (f:=f) (x:=y) z sz dist
    (fun _ _ hi hj => avoids g (fixed _ hj) hi)
  exact g (move e (by omega) (small _ h (by omega)))

/-- On nine points, a 5-cycle leaves enough space for an even
disjoint cycle or for a long transient, but not for both. -/
lemma five (h : k ≤ 9) (z : Fin k)
    (cyc : wave f 0 z=wave f (0+5) z)
    (dist : ∀ i j, i < j → j < 5 → wave f i z ≠ wave f j z) :
    wave f 4=wave f 19 ∨ wave f 2=wave f 22 := by
  by_cases u : wave f 4=wave f 19
  · exact .inl u
  right
  have q : ∃ y, wave f 4 y ≠ wave f 19 y := by
    by_contra! e
    exact u (funext e)
  obtain ⟨y,b⟩ := q
  have away (i j : ℕ) (l : i ≤ 4) (_ : j < 5) : wave f i y ≠ wave f j z :=
    avoids (n:=4) (t:=15) b (fixedImage cyc (by decide : 5 ∣ 15) j) l
  obtain ⟨r,s,t,v,e⟩ := outside (fun i => wave f i z) (show k ≤ 5+4 by omega) dist away
  have parity : s=2 ∨ s=4 := by
    by_contra w
    have : s=1 ∨ s=3 := by omega
    have c : s ∣ 15 := by rcases this with x|x <;> rw [x] <;> decide
    exact b (move e (by omega : r ≤ 4) c)
  let p := wave f r y
  have sep : wave f 0 p ≠ wave f 1 p := by
    intro g
    unfold p at g
    rw [←add,←add,Nat.add_zero] at g
    exact b (move g (by omega : r ≤ 4) (by decide : 1 ∣ 15))
  let w : ℕ → Fin k := fun i => if i < 5 then wave f i z else wave f (i-5) p
  have different (i j : ℕ) (ij : i < j) (l : j < 7) : w i ≠ w j := by
    unfold w
    split_ifs with a c c
    · exact dist i j ij c
    · unfold p
      rw [←add]
      exact Ne.symm (away _ _ (by omega) a)
    · omega
    rw [show i=5 by omega,show j=6 by omega]
    exact sep
  have keep (i : ℕ) (_ : i < 7) : wave f 0 (w i) = wave f (0+20) (w i) := by
    unfold w
    split
    · exact fixedImage cyc (by decide : 5 ∣ 20) i
    have q' : s ∣ 20 := by rcases parity with x|x <;> rw [x] <;> decide
    exact fixedImage e q' (i-5)
  exact reserve w (show k ≤ 7+2 by omega) different keep
    (fun i h j => by interval_cases i <;> decide)

end Goldbach18.Port56.Profile57
#print axioms Goldbach18.Port56.Profile57.outside
#print axioms Goldbach18.Port56.Profile57.reserve
#print axioms Goldbach18.Port56.Profile57.five
