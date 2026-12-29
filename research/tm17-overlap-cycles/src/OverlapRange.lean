import OverlapRows
/-!
The idealized selector is characterized exactly by its exclusions.
Only a sum of two lower endpoints of twin primes can evade it, and
a failed row that has any representation must be 4 modulo 6.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM17.Overlap
variable {f n p q : ℕ}

theorem extracted (h : can f p q=true) (hp : 2≤p) (hq : 3≤q) (he : 2∣p+q) :
    ∃ a b : ℕ, 3≤a ∧ 3≤b ∧ a.Prime ∧ b.Prime ∧ a+b=p+q ∧
      a≤p ∧ (5≤a → (a+2).Prime → p≤a+1) := by
  induction f generalizing p q with
  | zero => contradiction
  | succ f ih =>
    rw [can] at h
    by_cases pr : p.Prime
    · rw [ite_eq_left pr] at h
      by_cases ok : q.Prime
      · have odd := (Nat.prime_def_lt'.mp ok).2 2 (by decide) hq
        exact ⟨p,q,by omega,hq,pr,ok,rfl,le_rfl,by intros;omega⟩
      rw [ite_eq_right ok] at h
      obtain ⟨sz,next⟩ := Bool.and_eq_true_iff.mp h
      have big := of_decide_eq_true sz
      obtain ⟨a,b,ha,hb,pa,pb,g,le,str⟩ := ih next (by omega) (by omega) (by omega)
      refine ⟨a,b,ha,hb,pa,pb,by omega,by omega,?_⟩
      intro hi tw
      have d := str hi tw
      have oa := (Nat.prime_def_lt'.mp pa).2 2 (by decide) ha
      have op := (Nat.prime_def_lt'.mp pr).2 2 (by decide) (by omega)
      have res := startTwin pa hi tw
      have div := (Nat.prime_def_lt'.mp pr).2 3 (by decide) (by omega)
      omega
    rw [ite_eq_right pr] at h
    obtain ⟨sz,next⟩ := Bool.and_eq_true_iff.mp h
    have big := of_decide_eq_true sz
    obtain ⟨a,b,ha,hb,pa,pb,g,le,str⟩ := ih next (by omega) (by omega) (by omega)
    refine ⟨a,b,ha,hb,pa,pb,by omega,by omega,?_⟩
    intro hi tw
    have d := str hi tw
    have ne : p≠a+2 := fun k => pr (k.symm ▸ tw)
    omega

theorem selector (hn : 6≤n) (he : 2∣n) : ready n=true ↔ Safe n := by
  refine ⟨?_,safeReady⟩
  intro h
  obtain ⟨a,b,ha,hb,pa,pb,g,_,str⟩ :=
    extracted (f:=n) (p:=n-3) (q:=3) h (by omega) (by decide) (by omega)
  have oa := (Nat.prime_def_lt'.mp pa).2 2 (by decide) ha
  by_cases e : a=3
  · exact ⟨b,a,hb,ha,pb,pa,by omega,.inl e⟩
  refine ⟨a,b,ha,hb,pa,pb,by omega,?_⟩
  by_contra! bad
  have d := str (by omega) bad.2
  omega

theorem ordinaryIff (hn : 6≤n) (he : 2∣n) (res : n%3≠1) :
    ready n=true ↔ Has n := by
  rw [selector hn he]
  refine ⟨?_,ordinary hn he res⟩
  rintro ⟨a,b,_,_,pa,pb,g,_⟩
  exact ⟨a,b,pa,pb,g⟩

theorem exceptional (hn : 6≤n) (he : 2∣n) (bad : ready n≠true) (h : Has n) :
    n%6=4 ∧ ∀ a b : ℕ, a.Prime → b.Prime → a+b=n →
      5≤a ∧ 5≤b ∧ (a+2).Prime ∧ (b+2).Prime := by
  have res : n%3=1 := by
    by_contra wrong
    exact bad ((ordinaryIff hn he wrong).mpr h)
  refine ⟨by omega,?_⟩
  intro a b pa pb eq
  have x := pa.two_le
  have y := pb.two_le
  have bigA : 3≤a := by
    by_contra! small
    exact (Nat.prime_def_lt'.mp pb).2 2 (by decide) (by omega) (by omega)
  have bigB : 3≤b := by
    by_contra! small
    exact (Nat.prime_def_lt'.mp pa).2 2 (by decide) (by omega) (by omega)
  have oa := (Nat.prime_def_lt'.mp pa).2 2 (by decide) bigA
  have ob := (Nat.prime_def_lt'.mp pb).2 2 (by decide) bigB
  have ex : ¬(b=3 ∨ ¬(a+2).Prime) :=
    fun t => bad (safeReady ⟨a,b,bigA,bigB,pa,pb,eq,t⟩)
  have ey : ¬(a=3 ∨ ¬(b+2).Prime) :=
    fun t => bad (safeReady ⟨b,a,bigB,bigA,pb,pa,by omega,t⟩)
  push Not at ex ey
  exact ⟨by omega,by omega,ex.2,ey.2⟩

end TM17.Overlap
#print axioms TM17.Overlap.selector
#print axioms TM17.Overlap.ordinaryIff
#print axioms TM17.Overlap.exceptional
