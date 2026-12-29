import LatchSpec
/-! Uniformly bounded choices of the initial right term cannot
prevent reaching O0. The row and the failing pair are simultaneous
for all offsets up to the given bound. -/
set_option autoImplicit false
set_option maxHeartbeats 5100000
namespace TM17.Latch

theorem commonPeak (N B : ℕ) :
    ∃ m p, N≤m ∧ B+6≤m ∧ 2∣m ∧ p.Prime ∧ 3≤p ∧ 5≤m-p ∧ 3∣m-p ∧
      ∀ s≤B, peak (m-s)=p := by
  let b := (N+2*B+10).factorial
  have large : N+2*B+10≤b := Nat.self_le_factorial _
  have ev : 2∣b := Nat.dvd_factorial (by decide) (by omega)
  have gap (i : ℕ) (lo : 2≤i) (hi : i≤2*B+10) : ¬(b+i).Prime := by
    have dv : i∣b := Nat.dvd_factorial (by omega) (by omega)
    exact Nat.not_prime_of_dvd_of_lt ((Nat.dvd_add_right dv).mpr (dvd_refl _)) lo
      (by omega)
  obtain ⟨pr,lower,size,top⟩ := peakInfo (p:=b+1) (by omega)
  let a := b+2*B
  have ex : ∃ j : ℕ, 6≤j ∧ j≤10 ∧ 2∣j ∧ 3∣a+j-peak (b+1) := by
    by_cases e : 3∣a+6-peak (b+1)
    · exact ⟨6,by omega,by omega,by decide,e⟩
    by_cases f : 3∣a+8-peak (b+1)
    · exact ⟨8,by omega,by omega,by decide,f⟩
    exact ⟨10,by omega,by omega,by decide,by omega⟩
  obtain ⟨j,lo,hi,d,v⟩ := ex
  refine ⟨a+j,peak (b+1),by omega,by omega,by omega,pr,lower,by omega,v,?_⟩
  intro s hs
  obtain ⟨other,_,bound,mtop⟩ := peakInfo (p:=a+j-s) (by omega)
  apply le_antisymm
  · apply top _ other
    by_contra! bad
    apply gap (peak (a+j-s)-b) (by omega) (by omega)
    rwa [show b+(peak (a+j-s)-b)=peak (a+j-s) by omega]
  exact mtop _ pr (by omega)

theorem boundedTrigger (N B : ℕ) :
    ∃ m p, N≤m ∧ B+6≤m ∧ 2∣m ∧ p.Prime ∧ 3≤p ∧ 5≤m-p ∧ 3∣m-p ∧
      ∀ s, 2≤s → s≤B → ∃ t, 0<t ∧ ∀ r : Bits,
        Go machine t (point (m-s) s [] r) (output p (m-p) [] r) ∧
        step machine (view (output p (m-p) [] r))=none ∧
        ∀ f, run (fill f) (view (point (m-s) s [] r)) t=some (view (output p (m-p) [] r)) ∧
          ∀ i<t, ∃ c, run (fill f) (view (point (m-s) s [] r)) i=some c ∧ Safe c := by
  obtain ⟨m,p,big,large,dv,pr,lo,hi,comp,h⟩ := commonPeak N B
  have bad : ¬(m-p).Prime := Nat.not_prime_of_dvd_of_lt comp (by decide) (by omega)
  refine ⟨m,p,big,large,dv,pr,lo,hi,comp,?_⟩
  intro s low high
  obtain ⟨t,g⟩ := descend (p:=m-s) (by omega) s
  rw [h s high,show m-s+s=m by omega] at g
  refine ⟨t+stopTime p (m-p),by unfold stopTime;omega,?_⟩
  intro r
  have path := (g r).plus (rightStop pr (by omega) bad [] r)
  exact ⟨path,stop _ _ _ _,fun f => common f (iterate_sound path)⟩

end TM17.Latch
#print axioms TM17.Latch.commonPeak
#print axioms TM17.Latch.boundedTrigger
