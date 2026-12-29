import LatchSpec
import Mathlib.NumberTheory.LSeries.PrimesInAP
/-! R91. Sharpened obstruction where an explicit decomposition exists.
Here the initial right term belongs to [6,B]. By exchanging the
terms one obtains a representation still inside the remaining range. -/
set_option autoImplicit false
set_option maxHeartbeats 5100000
namespace TM17.Latch

theorem primeAfterGapMod (N B : ℕ) (hb : 2≤B) :
    ∃ r, N+2*B+12<r ∧ r.Prime ∧ 3∣r+1 ∧ ∀ i, 1 ≤ i → i ≤ B → ¬(r-i).Prime := by
  let d := (B+1).factorial
  have nd : d≠0 := Nat.ne_of_gt (Nat.factorial_pos _)
  obtain ⟨r,lo,hr,e⟩ := Nat.forall_exists_prime_gt_and_zmodEq
    (N+2*B+12) (q:=d) (a:= -1) nd isCoprime_one_left.neg_left
  have div : d∣r+1 := by
    apply Int.natCast_dvd_natCast.mp
    rw [show ((r+1:ℕ):ℤ)=(r:ℤ)-(-1) by omega]
    exact Int.modEq_iff_dvd.mp e.symm
  refine ⟨r,lo,hr, (Nat.dvd_factorial (by decide : 0<3) (by omega)).trans div,?_⟩
  intro i a b
  have u : i+1∣d := Nat.dvd_factorial (by omega) (by omega)
  have h := Nat.dvd_sub (u.trans div) (dvd_refl (i+1))
  rw [show r+1-(i+1)=r-i by omega] at h
  exact Nat.not_prime_of_dvd_of_lt h (by omega) (by omega)

theorem representedPeak (N B : ℕ) (big : 6≤B) :
    ∃ m p, N≤m ∧ B+6≤m ∧ 2∣m ∧ Has m ∧ p.Prime ∧ 3≤p ∧ 5≤m-p ∧ 3∣m-p ∧
      ∀ s, 6≤s → s≤B → peak (m-s)=p := by
  obtain ⟨r,lo,hr,h3,gap⟩ := primeAfterGapMod N B (by omega)
  have odd := hr.eq_two_or_odd
  obtain ⟨pr,lower,size,top⟩ := peakInfo (p:=r-1) (by omega)
  have ex : ∃ j : ℕ, 3≤j ∧ j≤5 ∧ j.Prime ∧ j%2=1 ∧ 3∣r+j-peak (r-1) := by
    by_cases e : 3∣r+3-peak (r-1)
    · exact ⟨3,by omega,by omega,by decide,by decide,e⟩
    have gt : 3<peak (r-1) := by
      have h := top 5 (by decide) (by omega)
      omega
    have np : ¬3∣peak (r-1) := fun d =>
      Nat.not_prime_of_dvd_of_lt d (by decide) gt pr
    exact ⟨5,by omega,by omega,by decide,by decide,by omega⟩
  obtain ⟨j,ll,hi,pj,d,v⟩ := ex
  have cap : peak (r-1)<r-B := by
    by_contra! bad
    apply gap (r-peak (r-1)) (by omega) (by omega)
    rwa [show r-(r-peak (r-1))=peak (r-1) by omega]
  refine ⟨r+j,peak (r-1),by omega,by omega,by omega,⟨r,j,hr,pj,rfl⟩,pr,lower,
    by omega,v,?_⟩
  intro s a b
  obtain ⟨other,_,bound,mtop⟩ := peakInfo (p:=r+j-s) (by omega)
  exact le_antisymm (top _ other (by omega)) (mtop _ pr (by omega))

theorem representedStop (N B : ℕ) (big : 6≤B) :
    ∃ m p, N≤m ∧ B+6≤m ∧ 2∣m ∧ Has m ∧ p.Prime ∧ 3≤p ∧ 5≤m-p ∧ 3∣m-p ∧
      ∀ s, 6≤s → s≤B → ∃ t, 0<t ∧ ∀ r : Bits,
        Go machine t (point (m-s) s [] r) (output p (m-p) [] r) ∧
        step machine (view (output p (m-p) [] r))=none ∧
        ∀ f, run (fill f) (view (point (m-s) s [] r)) t=some (view (output p (m-p) [] r)) ∧
          ∀ i<t, ∃ c, run (fill f) (view (point (m-s) s [] r)) i=some c ∧ Safe c := by
  obtain ⟨m,p,bound,large,dv,yes,pr,lo,hi,comp,h⟩ := representedPeak N B big
  have bad : ¬(m-p).Prime := Nat.not_prime_of_dvd_of_lt comp (by decide) (by omega)
  refine ⟨m,p,bound,large,dv,yes,pr,lo,hi,comp,?_⟩
  intro s low high
  obtain ⟨t,g⟩ := descend (p:=m-s) (by omega) s
  rw [h s low high,show m-s+s=m by omega] at g
  refine ⟨t+stopTime p (m-p),by unfold stopTime;omega,?_⟩
  intro r
  have path := (g r).plus (rightStop pr (by omega) bad [] r)
  exact ⟨path,stop _ _ _ _,fun f => common f (iterate_sound path)⟩

theorem stillAvailable (N B : ℕ) (big : 6≤B) :
    ∃ m p, N≤m ∧ 2∣m ∧ p.Prime ∧ 5≤m-p ∧ 3∣m-p ∧
      ∀ s, 6≤s → s≤B →
        (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=m ∧ a≤m-s ∧ s≤b) ∧
        ∃ t, 0<t ∧ ∀ r : Bits,
          Go machine t (point (m-s) s [] r) (output p (m-p) [] r) ∧
          step machine (view (output p (m-p) [] r))=none := by
  obtain ⟨m,p,bound,_,even,⟨a,b,pa,pb,e⟩,pr,_,hm,div,run⟩ :=
    representedStop (N+2*B) B big
  refine ⟨m,p,by omega,even,pr,hm,div,?_⟩
  intro s lo hi
  obtain ⟨t,ht,g⟩ := run s lo hi
  refine ⟨?_,t,ht,fun r => ⟨(g r).1,(g r).2.1⟩⟩
  by_cases h : s≤b
  · exact ⟨a,b,pa,pb,e,by omega,h⟩
  exact ⟨b,a,pb,pa,by omega,by omega,by omega⟩

end TM17.Latch
#print axioms TM17.Latch.primeAfterGapMod
#print axioms TM17.Latch.representedPeak
#print axioms TM17.Latch.representedStop
#print axioms TM17.Latch.stillAvailable
