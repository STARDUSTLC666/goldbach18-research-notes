import BootTrace58
import Force56
/-! Concrete state-independent targets and a two-probe obstruction
for the eleven-row controller, without a global primality hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Goldbach18.Strip58
open Seed55 Cross49
variable {k n p q r : ℕ} {M : Machine k} {o z : Fin k} {f : ℕ → A k}

def Writes (M : Machine k) (o : Fin k) (p q a b B : ℕ) : Prop :=
  reaches M (pair o p q) (pair o a b) ∧
  ∀ n f, Trace M o p q a b n f → B ≤ (erased f p q n).card

theorem merge (valid : Valid M o z) (hp : p.Prime) (hq : q.Prime) :
    Writes M o p q (p+q) 2 ((q+1)/(k+1)) :=
  ⟨(valid.updates p q hp.two_le hq.two_le).1 ⟨hp,hq⟩,
    fun _ _ w => density valid (by have := hp.two_le;omega) hq.two_le
      (by have := hp.two_le;omega) le_rfl (.inl (by omega)) w⟩

theorem descent (valid : Valid M o z) (hp : p.Prime) (hq : 2 ≤ q)
    (bad : ¬q.Prime) (rough : k < q.minFac) :
    Writes M o p q (p-1) (q+1) ((q+1)/(k+1)) := by
  refine ⟨(valid.updates p q hp.two_le hq).2 (fun x => bad x.2),?_⟩
  intro n f w
  have := hp.two_le
  apply density valid (by omega) hq (by omega) (by omega) _ w
  exact .inr ⟨by omega,p,by omega,le_rfl,hp,by rwa [show p+q-p=q by omega]⟩

theorem square (valid : Valid M o z) (hp : p.Prime) (hr : r.Prime) (big : k < r) :
    Writes M o p (r^2) (p-1) (r^2+1) ((r^2+1)/(k+1)) := by
  have lo := hr.two_le
  have ne : r < r^2 := by nlinarith
  have e := hr.pow_minFac (by decide : 2≠0)
  exact descent valid hp (by omega) (fun t => ne.ne (e.symm.trans t.minFac_eq)) (by rwa [e])

theorem probes {T : Machine 18} {s t : Fin 18} (v : Valid T s t) :
    Writes T s 2 37 39 2 2 ∧
    Writes T s 2 361 1 362 19 ∧
    Writes T s 2 524287 524289 2 27594 := by
  refine ⟨merge v Nat.prime_two (by decide +kernel),
    square (r:=19) v Nat.prime_two (by decide +kernel) (by decide),?_⟩
  exact merge v Nat.prime_two (by norm_num)

namespace Probe
open Port56
variable {g : Plug}

theorem multiple (d : ℕ) (lo : 0 < d) (hi : d ≤ 18) : d ∣ 12252240 := by
  interval_cases d <;> decide

theorem composite : ¬(12252277:ℕ).Prime := by
  intro h
  have := (Nat.dvd_prime h).mp (show 61 ∣ 12252277 from ⟨200857,by decide⟩)
  omega

theorem pair37 {w : ℕ → A 18} (pr : Progress g) (later : RightAtTwo g 12252277)
    (tr : Trace (board g) 14 2 37 39 2 n w)
    (l : ℤ) (lo : 4 ≤ l) (hi : l ≤ 23) :
    ∃ i, i < n ∧ l ≤ (w i).p ∧ (w i).p ≤ l+18 ∧ erase w i := by
  by_contra! loss
  have clean : Solid l (l+18) (w 0).tape := by
    intro j u v
    rw [contents tr.src,tr.start,decide_eq_true_eq]
    omega
  have dry := still tr.path clean loss
  have a := dry.last l le_rfl (by omega)
  have b := dry.last (l+18) (by omega) le_rfl
  rw [contents tr.dst,decide_eq_true_eq] at a b
  have noGap : ¬(l ≤ (w n).p+40 ∧ (w n).p+40 ≤ l+18) := by
    intro s
    have z := dry.last _ s.1 s.2
    rw [contents tr.dst,decide_eq_true_eq] at z
    omega
  have newer := extend (show l+1+↑(18:ℕ) ≤ l+18+1 by omega)
    multiple dry.trim (Or.inl (by rw [tr.start];omega)) (Or.inl (by omega))
  rw [backPair tr.src (by rw [tr.start];omega) (by rw [tr.start];omega),
      frontPair tr.dst (by omega) (by omega)] at newer
  obtain ⟨e,t⟩ := newer
  have pos : 0 < e := by
    by_contra! z
    rw [show e=0 by omega] at t
    have x := congrFun (congrArg Prod.snd (Option.some.inj t)) 3
    simp only [pair,decide_eq_decide] at x
    omega
  exact pr.exclusive (q:=12252277) (by decide) ⟨⟨e,pos,t⟩,later.2 composite⟩

theorem twoWindows (pr : Progress g) (first : RightAtTwo g 37) (later : RightAtTwo g 12252277) :
    reaches (board g) (pair 14 2 37) (pair 14 39 2) ∧
    ∀ n w, Trace (board g) 14 2 37 39 2 n w →
      (∃ i, i < n ∧ 4 ≤ (w i).p ∧ (w i).p ≤ 22 ∧ erase w i) ∧
      (∃ i, i < n ∧ 23 ≤ (w i).p ∧ (w i).p ≤ 41 ∧ erase w i) := by
  refine ⟨first.1 (by decide +kernel),?_⟩
  intro n w h
  exact ⟨pair37 pr later h 4 le_rfl (by decide),pair37 pr later h 23 (by decide) le_rfl⟩

end Probe
end Goldbach18.Strip58
#print axioms Goldbach18.Strip58.merge
#print axioms Goldbach18.Strip58.descent
#print axioms Goldbach18.Strip58.square
#print axioms Goldbach18.Strip58.probes
#print axioms Goldbach18.Strip58.Probe.twoWindows
