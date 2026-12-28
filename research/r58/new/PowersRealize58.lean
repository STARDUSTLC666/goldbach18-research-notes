import PowersCount58
import UnarySampleKit
/-! Exact realization of the cycle budget, using a single tail. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Goldbach18.Powers58
open Finset Function GoldbachCircleToolkit.UnarySample
variable {k i j : ℕ} {S : Finset ℕ}

def fits (k : ℕ) (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ (∀ d ∈ S, 0 < d) ∧ cost S ≤ k

def linked (k : ℕ) (S : Finset ℕ) (i j : ℕ) : Prop :=
  i = j ∨ (k - cost S ≤ i ∧ k - cost S ≤ j ∧ ∀ d ∈ S, i % d = j % d)

theorem necessary (hk : 0 < k) (f : Fin k → Fin k) :
    fits k (periods f) ∧ ∀ a b, linked k (periods f) a b → f^[a] = f^[b] := by
  refine ⟨⟨populated f hk,fun _ hd => (member.mp hd).1, by simpa using paid f⟩, ?_⟩
  rintro a b (rfl | ⟨l,u,mods⟩)
  · rfl
  funext x
  let t := k - cost (periods f)
  let y := f^[t] x
  have h : y ∈ periodicPts f := by
    simpa only [Fintype.card_fin] using reached f x
  have mem : minimalPeriod f y ∈ periods f :=
    member.mpr ⟨minimalPeriod_pos_of_mem_periodicPts h, y, rfl⟩
  have e : a ≡ b [MOD minimalPeriod f y] := mods _ mem
  have red : (a-t) % minimalPeriod f y = (b-t) % minimalPeriod f y := by
    have ed : t+(a-t) ≡ t+(b-t) [MOD minimalPeriod f y] := by
      rw [Nat.add_sub_of_le (show t ≤ a from l),Nat.add_sub_of_le (show t ≤ b from u)]
      exact e
    exact Nat.ModEq.add_left_cancel' t ed
  have eq : f^[a-t] y = f^[b-t] y := by
    exact (iterate_mod_minimalPeriod_eq (f:=f) (x:=y) (n:=a-t)).symm.trans
      ((congrArg (fun n => f^[n] y) red).trans iterate_mod_minimalPeriod_eq)
  unfold y at eq
  rwa [← iterate_add_apply, ← iterate_add_apply,Nat.sub_add_cancel l,Nat.sub_add_cancel u] at eq

def width (h : ℕ) (root a : ↥S) : ℕ := a.val + if a = root then h else 0
abbrev Bank (h : ℕ) (root : ↥S) := Σ a : ↥S, Fin (width h root a)

lemma capacity (h : ℕ) (root : ↥S) : Fintype.card (Bank h root) = cost S + h := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp only [width,Finset.sum_add_distrib]
  have c : ∑ a : ↥S, a.val = cost S := Finset.sum_coe_sort S id
  rw [c, Finset.sum_ite_eq']
  simp

theorem realize (h : fits k S) :
    ∃ f : Fin k → Fin k, ∀ a b, f^[a] = f^[b] → linked k S a b := by
  obtain ⟨⟨p,hp⟩,pos,paid⟩ := h
  let root : ↥S := ⟨p,hp⟩
  let t := k - cost S
  let A := Bank t root
  have size : Fintype.card A = k := by
    rw [show Fintype.card A = cost S + t from capacity _ _]
    exact Nat.add_sub_of_le paid
  let e : A ≃ Fin k := Fintype.equivFinOfCardEq size
  have lo (d : ↥S) : 1 ≤ d.val := pos d d.property
  have hi (d : ↥S) : d.val ≤ width t root d := Nat.le_add_right _ _
  let g : A → A := fun z => ⟨z.1,advance (lo z.1) z.2⟩
  have atTime (d : ↥S) (n : ℕ) :
      g^[n] ⟨d,⟨0,(lo d).trans (hi d)⟩⟩ = ⟨d,position (lo d) (hi d) n⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply',ih]
      unfold position
      rw [iterate_succ_apply']
  refine ⟨e.conj g,?_⟩
  intro a b eq
  have idg (x : A) : g^[a] x = g^[b] x := by
    apply e.injective
    rw [((e.semiconj_conj g).iterate_right a) x,
        ((e.semiconj_conj g).iterate_right b) x, eq]
  have each (d : ↥S) : clash (width t root d) d.val a b := by
    have u := idg ⟨d,⟨0,(lo d).trans (hi d)⟩⟩
    rw [atTime,atTime] at u
    exact (position_eq_iff (lo d) (hi d) a b).mp (eq_of_heq (Sigma.mk.inj u).2)
  by_cases same : a = b
  · exact .inl same
  have stop := (each root).resolve_left same
  have diff : width t root root - root.val = t := by simp [width]
  rw [diff] at stop
  exact Or.inr ⟨stop.1,stop.2.1,fun d hd => ((each ⟨d,hd⟩).resolve_left same).2.2⟩

end Goldbach18.Powers58
#print axioms Goldbach18.Powers58.necessary
#print axioms Goldbach18.Powers58.realize
