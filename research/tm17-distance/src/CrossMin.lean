import CrossFinite
/-! Sharp global distance bound across all 17 states and both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Next.Cross
variable {s : Fin 17} {a : Tape 17} {r : ℕ}

theorem excludes (h : safe a=true) : ¬Signal (view a) := by
  unfold safe at h
  rw [decide_eq_true_eq] at h
  rintro (d|⟨n,big,_,e⟩)
  · exact h.1 d.1
  obtain ⟨k,rfl⟩ : ∃ k,n=k+6 := ⟨n-6,by omega⟩
  rcases h.2 with f|f|f
  · exact f (congrArg Prod.fst e)
  · have g := congrArg (fun z : X => z.2 2) e
    change a.right[1]?.getD false=true at g
    exact absurd (f.symm.trans g) (by decide)
  have g := congrArg (fun z : X => z.2 3) e
  change a.right[2]?.getD false=true at g
  exact absurd (f.symm.trans g) (by decide)

theorem valid (h : certificate a=true) : ¬Live (view a) := by
  simp only [certificate,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨e,u,v,(⟨l,b,w⟩|⟨l,b,w⟩)⟩|⟨c,f⟩
  · have e' : a=L a.s [] a.right := by cases a; simp_all [L]
    rw [e']
    exact leftRay w u v _
  · have e' : a=R a.s a.left [] := by cases a; simp_all [R]
    rw [e']
    exact rightRay w u v _
  intro live
  obtain ⟨t,_,z,path,sig⟩ := live 0
  have cyc (j : ℕ) : run machine (view a) (6*j)=some (view a) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.mul_succ]
      exact further ih (iterate_sound c)
  obtain ⟨p,q⟩ := f ⟨t%6,by omega⟩
  rw [show t=6*(t/6)+t%6 by omega,run_add,cyc,Option.bind_some] at path
  rw [iterate_sound p] at path
  obtain rfl := Option.some.inj path
  exact excludes q sig

theorem outside (neg : Bool) (small : r<26) (other : neg=true → s≠3 ∧ s≠14) :
    ¬Live (view (startTape s neg r)) := by
  have h := done s neg ⟨r,small⟩ other
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  exact fun l => valid h.2 ((shift (go h.1)).mp l)

def markAt (s : Fin 17) (i : ℤ) : X := (s, fun z => decide (z=i))

theorem posView (s : Fin 17) (r : ℕ) :
    view (startTape s false r)=markAt s (r:ℤ) := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [markAt,decide_eq_true_eq]
  cases i with
  | negSucc k =>
    exact iff_of_false (by change ¬([] : Bits)[k]?.getD false=true;simp) (by omega)
  | ofNat k =>
    have g : (zero r (one 1 []))[k]?.getD false=true ↔ (k:ℤ)=(r:ℤ) := by
      simp only [zero,one,read_rep]
      simp
      omega
    cases k with
    | zero => exact g
    | succ j =>
      change ((zero r [true]).tail[j]?).getD false=true ↔ _
      rw [List.getElem?_tail]
      exact g

theorem negView (s : Fin 17) (r : ℕ) :
    view (startTape s true (r+1))=markAt s (-((r+1:ℕ):ℤ)) := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [markAt,decide_eq_true_eq]
  cases i with
  | negSucc k =>
    change (zero r (one 1 []))[k]?.getD false=true ↔ _
    simp only [zero,one,read_rep]
    simp
    omega
  | ofNat k =>
    have ne : (k:ℤ) ≠ -((r+1:ℕ):ℤ) := by omega
    apply iff_of_false _ ne
    cases k <;> exact (by decide : false≠true)

theorem globalLower (s : Fin 17) (i : ℤ) (h : Enters (markAt s i)) : 26≤i.natAbs := by
  by_contra! low
  cases i with
  | ofNat k =>
    rw [show Int.ofNat k=(k:ℤ) from rfl,←posView] at h
    exact outside false low (by simp) h.live
  | negSucc k =>
    rw [show Int.negSucc k= -((k+1:ℕ):ℤ) by omega] at h
    by_cases eq : s=3
    · subst s
      have := tightD.2 (k+1) (by omega) h
      omega
    by_cases a : s=14
    · subst s
      have := tightO.2 (k+1) h
      omega
    rw [←negView] at h
    exact outside true low (fun _ => ⟨eq,a⟩) h.live

theorem globalSharp :
    Enters (markAt 3 (-26)) ∧ ∀ q i, Enters (markAt q i) → 26≤i.natAbs :=
  ⟨tightD.1,globalLower⟩

end TM17.Next.Cross
#print axioms TM17.Next.Cross.globalSharp
