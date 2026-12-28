import BootRoom57
/-! Nine complete transformation slots still cannot distinguish the
first necessary prime/composite pair. A second clash at q=22 is used
when a 5-cycle can distinguish the exponent for 5 from that for 25. -/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
namespace Goldbach18.Port56.Profile57
variable {k : ℕ}

theorem mirrorNine (h : k ≤ 9) (f : Fin k → Fin k) :
    wave f 10=wave f 22 ∨ wave f 4=wave f 19 ∨ wave f 2=wave f 22 ∨
    wave f 16=wave f 22 ∨ wave f 8=wave f 22 ∨ wave f 14=wave f 22 ∨
    wave f 4=wave f 22 := by
  by_cases w : wave f 10=wave f 22
  · exact .inl w
  right
  have b : ∃ x, wave f 10 x ≠ wave f 22 x := by
    by_contra! c
    exact w (funext c)
  obtain ⟨x,e⟩ := b
  obtain ⟨a,d,t,u,g⟩ := orbit h f x
  have lo : 5 ≤ d := by
    by_contra! n
    exact e (move g (by omega : a ≤ 10)
      (show d ∣ 12 by interval_cases d <;> decide))
  have hi : d ≤ 9 := by omega
  let z := wave f a x
  have cyc : wave f 0 z=wave f (0+d) z := fixedImage g (dvd_refl d) 0
  have short (i j : ℕ) (ij : i < j) (ij' : j-i ≤ 4) (hj : j < d)
      (eq : wave f i z = wave f j z) : False := by
    unfold z at eq
    rw [←add,←add,show a+j=a+i+(j-i) by omega] at eq
    have v : j-i ∣ 12 := by
      generalize z' : j-i = n
      have p : 0 < n := by omega
      have q : n < 5 := by omega
      interval_cases n <;> decide
    exact e (move eq (by omega : a+i ≤ 10) v)
  have dist : ∀ i j, i < j → j < d → wave f i z ≠ wave f j z := by
    intro i j ij hj h0
    by_cases n : j-i ≤ 4
    · exact short i j ij n hj h0
    have x' := congrArg (wave f (d-j)) h0
    rw [←add f z i (d-j),←add f z j (d-j),show j+(d-j)=0+d by omega,←cyc] at x'
    exact short 0 (i+(d-j)) (by omega) (by omega) (by omega) x'.symm
  interval_cases d
  · rcases five h z cyc dist with r|r
    · exact .inl r
    exact .inr (.inl r)
  · exact .inr (.inr (.inl (span (show k ≤ 6+3 by omega) (show 3 ≤ 16 by decide)
      (fun i a b => show i ∣ 6 by interval_cases i <;> decide) cyc (by decide) dist)))
  · exact .inr (.inr (.inr (.inl (span (show k ≤ 7+2 by omega) (show 2 ≤ 8 by decide)
      (fun i a b => show i ∣ 14 by interval_cases i <;> decide) cyc (by decide) dist))))
  · exact .inr (.inr (.inr (.inr (.inl (span (show k ≤ 8+1 by omega) (show 1 ≤ 14 by decide)
      (fun i a b => show i ∣ 8 by interval_cases i; decide) cyc (by decide) dist)))))
  exact .inr (.inr (.inr (.inr (.inr (span (show k ≤ 9+0 by omega) (show 0 ≤ 4 by decide)
    (fun i a b => show i ∣ 18 by omega) cyc (by decide) dist)))))

theorem upperNine {f : Plug} (d : Profile f k) (h : k ≤ 9)
    (ok : ∀ q, 2 ≤ q → q ≤ 25 → RightAtTwo f q) : False := by
  rcases mirrorNine h d.tag with e|e|e|e|e|e|e <;>
    exact clash d (by decide) (by decide) e (by decide +kernel) (by decide +kernel)
      (ok _ (by decide) (by decide)) (ok _ (by decide) (by decide))

theorem sharpNine (lo : 5 ≤ k) (hi : k ≤ 9) :
    IsGreatest {n | possible k n} 24 := by
  constructor
  · exact ⟨Wheel57.rows,5,lo,⟨profile⟩,fun _ h b =>
      (Wheel57.atTwo h).mpr (Wheel57.correct h (by omega))⟩
  rintro n ⟨_,_,l,⟨d⟩,ok⟩
  by_contra! h
  exact upperNine d (by omega) (fun q a b => ok q a (by omega))
end Goldbach18.Port56.Profile57
#print axioms Goldbach18.Port56.Profile57.mirrorNine
#print axioms Goldbach18.Port56.Profile57.upperNine
#print axioms Goldbach18.Port56.Profile57.sharpNine
