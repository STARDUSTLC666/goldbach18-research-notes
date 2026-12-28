import DropFactors60
/-! One read-one transition must erase. This removes one slot
simultaneously from the two crossing estimates and the cycle budget. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Goldbach18.Drop60
open Seed55 Cross49 Strip58 Port56 Drift59 Finset Powers58
variable {k c p q a b : ℕ} {M : Machine k} {o z : Fin k}

theorem eraser (v : Valid M o z) : ∃ s d t, act M s true = some (false,d,t) := by
  obtain ⟨r,hr,hp⟩ := Nat.exists_infinite_primes (k+2)
  obtain ⟨n,_,e⟩ := (v.updates 2 r (by decide) hp.two_le).1 ⟨Nat.prime_two,hp⟩
  obtain ⟨f,tr⟩ := record e
  obtain ⟨i,hi,_,_,one,zero⟩ := Strip58.window v (by decide) hp.two_le (by omega)
    (by decide) (Or.inl (by omega)) tr (l:=4) (by omega) (by omega)
  obtain ⟨w,d,h,_,t⟩ := tr.path i hi
  rw [t,ite_eq_left rfl] at zero
  rw [one,zero] at h
  exact ⟨_,_,_,h⟩

theorem resource (v : Valid M o z) : Room M (k-1) ∧ cost (strides M) ≤ k-1 := by
  obtain ⟨u,d,t,h⟩ := eraser v
  let S := (univ : Finset (Fin k)).erase u
  have card : S.card ≤ k-1 := by simp [S]
  constructor
  · intro dir
    refine ⟨S,card,?_⟩
    intro s b eq _
    suffices s ≠ u by simpa [S] using this
    rintro rfl
    rw [h] at eq
    simp at eq
  apply charge
  refine ⟨S,card,?_⟩
  intro s long
  suffices s ≠ u by simpa [S] using this
  rintro rfl
  have e : follow M s=s := by simp [follow,h]
  exact (fixedNext (by rw [e,e]) long).elim

theorem universal (v : Valid M o z) (hk : 3 ≤ k) :
    ∃ T : Finset ℕ, cost T ≤ k-1 ∧ (∀ x ∈ T, x.Prime) ∧
    ∀ b, 2 ≤ b → ¬ Mark M o b (k-1) → ∃ x ∈ T, x ∣ b := by
  obtain ⟨r,costs⟩ := resource v
  refine ⟨primesOf M,(factorCost _).trans costs,?_,
    fun _ hb h => excused r (by omega) v hb h⟩
  intro x hx
  obtain ⟨_,_,m⟩ := mem_biUnion.mp hx
  exact (Nat.mem_primeFactors.mp m).1

theorem conflict (room : Room M c) (size : 2 ≤ c) (v : Valid M o z)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (ha : 2 ≤ p^a) (hb : 2 ≤ q^b) (excess : cost (strides M) < p+q) :
    Mark M o (p^a) c ∨ Mark M o (q^b) c := by
  by_contra! bad
  have sub : ({p,q} : Finset ℕ) ⊆ primesOf M := by
    simpa [insert_subset_iff] using And.intro (spend room size v hp ha bad.1)
      (spend room size v hq hb bad.2)
  have sum : cost {p,q} ≤ cost (strides M) :=
    (sum_le_sum_of_subset sub).trans (factorCost _)
  rw [cost,sum_insert (by simpa using ne),sum_singleton] at sum
  omega

theorem any18 {N : Machine 18} {i z : Fin 18} (v : Valid N i z) :
    Mark N i 25 17 ∨ Mark N i 169 17 := by
  obtain ⟨room,cap⟩ := resource v
  exact conflict (p:=5) (q:=13) (a:=2) (b:=2) room (by decide) v
    (by decide) (by decide) (by decide) (by decide) (by decide) (cap.trans_lt (by decide))

end Goldbach18.Drop60
#print axioms Goldbach18.Drop60.eraser
#print axioms Goldbach18.Drop60.resource
#print axioms Goldbach18.Drop60.universal
#print axioms Goldbach18.Drop60.conflict
#print axioms Goldbach18.Drop60.any18
