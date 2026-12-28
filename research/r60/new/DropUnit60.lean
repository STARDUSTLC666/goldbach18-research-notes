import DropWindow60
/-! At the unit target the first block has only two ones. A preserved
interval of length at least three must therefore lie in the second block.
There is no exception for a window starting under the terminal head. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Goldbach18.Drop60
open Seed55 Seed54 Seed56 Cross49 Strip58 Port56 Drift59
variable {k c n q D : ℕ} {M : Machine k} {o z : Fin k}
  {f : ℕ → A k} {l h : ℤ} {g : Plug}

def Mark (M : Machine k) (o : Fin k) (q c : ℕ) :=
  ∀ n f, Trace M o 2 q 1 (q+1) n f → ∀ l : ℤ,
    4 ≤ l → l+c ≤ (q:ℤ)+4 → Cut f n l (l+c)

lemma atBack (tr : Trace M o 2 q 1 (q+1) n f) (wide : l+2 ≤ h)
    (dry : Dry M l h (f 0) (f n) n) :
    (f n).p + 3 ≤ l ∧ h ≤ (f n).p + q + 4 := by
  have a := dry.last l le_rfl (by omega)
  have b := dry.last h (by omega) le_rfl
  rw [contents tr.dst,decide_eq_true_eq] at a b
  have gap : ¬(l ≤ (f n).p + 2 ∧ (f n).p + 2 ≤ h) := by
    intro u
    have z := dry.last _ u.1 u.2
    rw [contents tr.dst,decide_eq_true_eq] at z
    omega
  omega

theorem transport (room : Room M c) (ok : Compatible M D)
    (tr : Trace M o 2 q 1 (q+1) n f)
    (lo : 4 ≤ l) (hi : h ≤ (q:ℤ)+4) (wide : l+c ≤ h)
    (size : l+2 ≤ h) (intact : ¬ Cut f n l h) :
    reaches M (pair o 2 (q+D)) (pair o 1 (q+D+1)) := by
  have dry := dry_of_no_cut tr (by omega : (↑(2:ℕ):ℤ)+2 ≤ l)
    (by omega : h ≤ (↑(2:ℕ):ℤ)+q+2) intact
  obtain ⟨a,b⟩ := atBack tr size dry
  have w := Compatible.extend room wide ok dry
    (Or.inl (by rw [tr.start];omega)) (Or.inl (by omega))
  rw [backPair tr.src (by rw [tr.start];omega) (by rw [tr.start];omega),
      backPair tr.dst (by omega) (by omega),show q+1+D=q+D+1 by omega] at w
  obtain ⟨m,path⟩ := w
  refine ⟨m,?_,path⟩
  by_contra! z
  rw [show m=0 by omega] at path
  have a := congrFun (congrArg Prod.snd (Option.some.inj path)) 2
  simp only [pair,decide_eq_decide] at a
  omega

theorem need (room : Room M c) (sz : 2 ≤ c)
    (ok : Compatible M D) (hd : 0 < D)
    (v : Valid M o z) (hq : 2 ≤ q) (cop : q.Coprime D) :
    Mark M o q c := by
  intro n f tr l lo hi
  by_contra intact
  have fam : Family M o 2 q 1 (q+1) D := by
    intro j
    obtain ⟨e,_,u⟩ := transport room (mult ok j) tr lo hi le_rfl (by omega) intact
    exact ⟨e,by rwa [show q+1+D*j=q+D*j+1 by omega]⟩
  exact fam.common v (by decide) hq (by decide) (by omega) (by omega) hd
    (by decide : 1 < 2) le_rfl Nat.prime_two (by rwa [show 2+q-2=q by omega])

theorem test (pr : Progress g) (ok : Compatible (board g) D)
    (hp : (q+D).Prime) (later : RightAtTwo g (q+D)) :
    Mark (board g) 14 q 10 := by
  intro n f tr l lo hi
  by_contra intact
  exact pr.exclusive hp.two_le ⟨later.1 hp,
    transport (Probe.capacity g) ok tr lo hi le_rfl (by omega) intact⟩

end Goldbach18.Drop60
#print axioms Goldbach18.Drop60.atBack
#print axioms Goldbach18.Drop60.transport
#print axioms Goldbach18.Drop60.need
#print axioms Goldbach18.Drop60.test
