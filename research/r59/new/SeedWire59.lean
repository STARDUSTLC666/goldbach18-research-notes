import SeedDistinct59
/-! The directed graph of erasing right-transitions on input 1
has a simple, finite initial path. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Seed59
open Twin33 Seed54 Cross49 Rise56
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}

variable {s : ℕ → Fin k}

lemma consume {a b : Fin k} (e : act M a true=some (false,true,b)) (p q : ℕ) :
    step M (pair a (p+1) q) = some (pair b p q) := by
  have at0 : (pair a (p+1) q).2 0=true := by apply decide_eq_true;omega
  unfold step
  unfold act at e
  rw [at0]
  change (M a).2=some (false,true,b) at e
  simp only [pair,↓reduceIte,e,Option.map_some]
  apply congrArg some
  refine Prod.ext rfl ?_
  funext i
  change (if i+(1:ℤ)=0 then false else (pair a (p+1) q).2 (i+1)) = (pair b p q).2 i
  split
  · exact (pair_neg _ _ _ (by omega)).symm
  simp only [pair,decide_eq_decide]
  omega

lemma path (start : s 0=o)
    (wipe : ∀ i, i < n → act M (s i) true=some (false,true,s (i+1)))
    (p q : ℕ) : run M (pair o (p+n) q) n = some (pair (s n) p q) := by
  induction n generalizing p with
  | zero => rw [start];rfl
  | succ n ih =>
    have old := ih (fun i l => wipe i (by omega)) (p+1)
    rw [show p+n.succ=p+1+n by omega]
    change (run M _ n).bind _ = _
    rw [old]
    exact consume (wipe n (by omega)) p q

theorem simple (v : Valid M o z) (start : s 0=o)
    (wipe : ∀ i, i < n → act M (s i) true=some (false,true,s (i+1)))
    {i j : ℕ} (l : i ≤ n) (r : j ≤ n) (eq : s i=s j) : i=j := by
  have w : Shared M o (1+i) 2 (1+j) 2 i j := by
    intro d
    have first := path start (n:=i) (fun t h => wipe t (by omega)) 1 (2+d)
    rw [eq] at first
    exact ⟨_,first,path start (n:=j) (fun t h => wipe t (by omega)) 1 (2+d)⟩
  have := w.equal_sum v (by omega) le_rfl (by omega) le_rfl
  omega

theorem bounded (v : Valid M o z) (start : s 0=o)
    (wipe : ∀ i, i < n → act M (s i) true=some (false,true,s (i+1))) :
    n < k := by
  have inj : Function.Injective (fun i : Fin (n+1) => s i) :=
    fun i j h => Fin.ext (simple v start wipe (by omega) (by omega) h)
  have := Fintype.card_le_of_injective _ inj
  simpa using this

lemma fresh_total (v : Valid M o z) (start : s 0=o)
    (wipe : ∀ i, i < n → act M (s i) true=some (false,true,s (i+1))) :
    act M (s n) true ≠ none := by
  have active := path start wipe 1 2
  intro dead
  have stop : step M (pair (s n) 1 2)=none := by
    apply Option.map_eq_none_iff.mpr
    exact dead
  obtain ⟨u,eq⟩ := finish v (1+n) 2 (by omega) le_rfl active stop
  have contra := congrFun (congrArg Prod.snd eq) 0
  exact (show true ≠ false by decide) contra

end Goldbach18.Seed59
#print axioms Goldbach18.Seed59.simple
#print axioms Goldbach18.Seed59.bounded
#print axioms Goldbach18.Seed59.fresh_total

