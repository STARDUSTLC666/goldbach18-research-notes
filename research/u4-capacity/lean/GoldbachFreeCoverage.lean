import GoldbachFreeSieve

/-!
# Choosing the second class after observing the residues in a row
-/

namespace FreeCoverage
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open FreeTarget EulerBounds PrimeFamilies
open MarkedUniform (levelZ)

def full (S : Finset ℕ) (p : ℕ) : Prop :=
  ∀ y : ℕ, ¬ p ∣ y → ∃ n ∈ S, n ≡ y [MOD p]

def pay (m : ℕ) (S : Finset ℕ) (p : ℕ) : Prop := p = 2 ∨ p ∣ m ∨ full S p

def charged (N m : ℕ) (S : Finset ℕ) :=
  (ExplicitCertificates.cutoff N).primesLE.filter (pay m S)

def rough (z : ℕ) (S : Finset ℕ) : Prop :=
  ∀ n ∈ S, ∀ p ∈ z.primesLE, ¬ p ∣ n

def row (m : ℕ) (S : Finset ℕ) (r : ℕ) := S.filter fun n => n % m = r

theorem negative (x : ℕ) {p : ℕ} (hp : p.Prime) : x+(p-x % p) ≡ 0 [MOD p] := by
  have h := (Nat.mod_modEq x p).symm.add_right (p-x % p)
  rw [Nat.add_sub_of_le (Nat.mod_lt _ hp.pos).le] at h
  exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))

theorem inverse {m p : ℕ} (hp : p.Prime) (h : ¬p ∣ m) (r y : ℕ) :
    ∃ i, r+m*i ≡ y [MOD p] := by
  have ht := Nat.totient_pos.mpr hp.pos
  have he := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr h).symm
  let v := p-r % p
  let i := m^(p.totient-1)*(v+y)
  have hm : m*i ≡ v+y [MOD p] := by
    unfold i
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel ht]
    simpa only [one_mul] using he.mul_right (v+y)
  refine ⟨i,(hm.add_left r).trans ?_⟩
  rw [← add_assoc]
  simpa only [zero_add] using (negative r hp).add_right y

theorem local_choice {m z r p : ℕ} {T : Finset ℕ} (hr : ∀ n ∈ T, n % m = r)
    (hT : rough z T) (x : ℕ) (hp : p ∈ z.primesLE) :
    ∃ u v : ℕ, (p = 2 → u ≡ v [MOD p]) ∧ (u ≡ v [MOD p] → pay m T p) ∧
    ∀ n ∈ T, m.Coprime (x+n/m) → ¬n/m ≡ u [MOD p] ∧ ¬n/m ≡ v [MOD p] := by
  have hpr := (Nat.mem_primesLE.mp hp).2
  by_cases hd : p ∣ m
  · refine ⟨p-x % p,p-x % p,fun _ => Nat.ModEq.refl _,fun _ => Or.inr (Or.inl hd),?_⟩
    intro n _ hc
    have h : ¬n/m ≡ p-x % p [MOD p] := fun h =>
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hpr,hd,
        Nat.modEq_zero_iff_dvd.mp ((h.add_left x).trans (negative x hpr))⟩ hc
    exact ⟨h,h⟩
  obtain ⟨u,hu⟩ := inverse hpr hd r 0
  have ht (n : ℕ) (hn : n ∈ T) (i : ℕ) (he : n/m ≡ i [MOD p]) :
      n ≡ r+m*i [MOD p] := by
    have h := (he.mul_left m).add_left r
    rw [← hr n hn,Nat.mod_add_div] at h
    rw [← hr n hn]
    exact h
  have hn (n : ℕ) (hn : n ∈ T) : ¬ n/m ≡ u [MOD p] := fun h =>
    hT n hn p hp (Nat.modEq_zero_iff_dvd.mp ((ht n hn u h).trans hu))
  by_cases h : pay m T p
  · exact ⟨u,u,fun _ => Nat.ModEq.refl _,fun _ => h,fun n h' _ => ⟨hn n h',hn n h'⟩⟩
  have hf : ¬full T p := fun hf => h (Or.inr (Or.inr hf))
  unfold full at hf
  push Not at hf
  obtain ⟨y,hy,hmiss⟩ := hf
  obtain ⟨v,hv⟩ := inverse hpr hd r y
  refine ⟨u,v,fun h' => False.elim (h (Or.inl h')),?_,?_⟩
  · intro he
    exact False.elim (hy (Nat.modEq_zero_iff_dvd.mp
      (hv.symm.trans (((he.symm.mul_left m).add_left r).trans hu))))
  exact fun n h' _ => ⟨hn n h',fun he => hmiss n h' ((ht n h' v he).trans hv)⟩

theorem chosen {N m r : ℕ} {T : Finset ℕ} (hr : ∀ n ∈ T, n % m = r)
    (hT : rough (levelZ N) T) (x : ℕ) :
    ∃ f : Rule, f.cost N ≤ E (charged N m T) ∧
      ∀ n ∈ T, m.Coprime (x+n/m) → f.survives (levelZ N) (n/m) := by
  have h (p : ℕ) : ∃ u v : ℕ, (p = 2 → u ≡ v [MOD p]) ∧
      (p ∈ (levelZ N).primesLE → (u ≡ v [MOD p] → pay m T p) ∧
        ∀ n ∈ T, m.Coprime (x+n/m) → ¬n/m ≡ u [MOD p] ∧ ¬n/m ≡ v [MOD p]) := by
    by_cases hp : p ∈ (levelZ N).primesLE
    · obtain ⟨u,v,hu,hv⟩ := local_choice hr hT x hp
      exact ⟨u,v,hu,fun _ => hv⟩
    exact ⟨0,0,fun _ => Nat.ModEq.refl _,fun h' => False.elim (hp h')⟩
  choose u v hv using h
  let f : Rule := ⟨u,v,(hv 2).1 rfl⟩
  refine ⟨f,?_,fun n hn hc p hp => ((hv p).2 hp).2 n hn hc⟩
  have ht : ExplicitCertificates.cutoff N ≤ levelZ N := by
    unfold levelZ
    rcases (ExplicitCertificates.cutoff N).eq_zero_or_pos with he|he
    · simp [he]
    exact le_self_pow₀ he (by decide)
  apply ClassParameters.mono (fun _ hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2)
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,((hv p).2 (PrimeWindow.nested ht hp)).1 he⟩

end
end FreeCoverage
