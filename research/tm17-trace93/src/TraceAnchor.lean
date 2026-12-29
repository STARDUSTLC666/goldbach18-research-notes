import Trace16
import Trace52
import Trace56
import Mathlib.Data.Fintype.EquivFin
/-! Reduction to three finite cases. The positions are adapted from
cyanseek #15484, comment 20861599, omitting the position at 1024.
Only observations at times 0 through 206 are used. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
namespace TM17.Trace93
variable {m : Machine 17} {q : Q} {k : ℕ}

def clash : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | d+1,i,j =>
    common (17+i) (17+j) &&
      (conflict (17+i) (17+j) || clash d (i+1) (j+1))

theorem impossible {i j d : ℕ} (h : Consistent m q) (c : clash d i j=true) :
    q (17+i)≠q (17+j) := by
  induction d generalizing i j with
  | zero => contradiction
  | succ d ih =>
    rw [clash,Bool.and_eq_true,Bool.or_eq_true] at c
    intro e
    obtain ⟨w,r,f⟩ := lockstep h c.1 e
    rcases c.2 with g|g
    · simp only [conflict, Bool.or_eq_true, decide_eq_true_eq,Bool.and_eq_true] at g
      rcases g with g|g
      · omega
      · simp [w,r] at g
    · exact ih g f

theorem cluster : ∀ i j : Fin 15, i≠j →
    clash 4 (anchors 0 i.val) (anchors 0 j.val) = true := by decide +kernel
theorem gaps : ∀ i : Fin 15,
    (anchors 0 i.val≠89 →
      clash 4 16 (anchors 0 i.val)=true ∧ clash 4 52 (anchors 0 i.val)=true) ∧
    (anchors 0 i.val≠19 → clash 4 56 (anchors 0 i.val)=true) := by decide +kernel

def Ready (q : Q) (k : ℕ) : Prop :=
  (k=16 ∨ k=52 ∨ k=56) ∧
  (k≠16 → q 33=q 106) ∧ (k=56 → q 69=q 106) ∧
  (k≠56 → q (17+k)≠q 106) ∧ (k=56 → q (17+k)≠q 36)

theorem plusThree (h : Consistent m q) {i j : ℕ}
    (c : common i j=true ∧ common (i+1) (j+1)=true ∧ common (i+2) (j+2)=true)
    (e : q i=q j) : q (i+3)=q (j+3) :=
  (lockstep h c.2.2 (lockstep h c.2.1 (lockstep h c.1 e).2.2).2.2).2.2

theorem choice (h : Consistent m q) : ∃ k, Ready q k := by
  by_cases a : q 33=q 106
  · by_cases b : q 69=q 106
    · refine ⟨56,by decide,fun _ => a,fun _ => b,by simp,?_⟩
      intro _ g
      have e : q 36=q 109 := plusThree h (by decide +kernel) a
      have f : q 72=q 109 := plusThree h (by decide +kernel) b
      have t : q 72=q 73 := f.trans (g.trans e).symm
      have u : q 73=q 74 := (lockstep h (by decide +kernel) t).2.2
      exact impossible (i:=57) (j:=92) (d:=1) h (by decide +kernel)
        (u.symm.trans (g.trans e))
    · exact ⟨52,by decide,fun _ => a,by simp,fun _ => b,by simp⟩
  · exact ⟨16,by decide,by simp,by simp,fun _ => a,by simp⟩

theorem anchorInj (h : Consistent m q) (g : Ready q k) :
    Function.Injective (fun i : Fin 16 => q (17+anchors k i.val)) := by
  have old {i : ℕ} (hi : i<15) : anchors k i=anchors 0 i := by
    simp [anchors,show i≠15 by omega]
  have spare (i : ℕ) (hi : i<15) : q (17+k)≠q (17+anchors k i) := by
    rw [old hi]
    obtain ⟨a,b⟩ := gaps ⟨i,hi⟩
    by_cases z : k=56
    · by_cases l : anchors 0 i=19
      · rw [l]; exact g.2.2.2.2 z
      · subst k; exact impossible h (b l)
    · by_cases l : anchors 0 i=89
      · rw [l];exact g.2.2.2.1 z
      · rcases g.1 with rfl|rfl|rfl
        · exact impossible h (a l).1
        · exact impossible h (a l).2
        · contradiction
  intro i j
  dsimp only
  intro e
  by_contra ne
  by_cases a : i.val=15
  · rw [a,show anchors k 15=k by simp [anchors]] at e
    exact spare _ (by omega : j.val<15) e
  by_cases b : j.val=15
  · rw [b,show anchors k 15=k by simp [anchors]] at e
    exact spare _ (by omega : i.val<15) e.symm
  rw [old (by omega : i.val<15),old (by omega : j.val<15)] at e
  exact impossible h (cluster ⟨i,by omega⟩ ⟨j,by omega⟩ (by intro d;apply ne;exact Fin.ext (congrArg (fun x : Fin 15 => x.val) d))) e

theorem extend {f : Fin 16 → Fin 17} (h : Function.Injective f) :
    ∃ u : Fin 17 → Fin 17, Function.Bijective u ∧ ∀ i : Fin 16, u i.castSucc=f i := by
  have out : ∃ z, ∀ i, z≠f i := by
    by_contra! bad
    have g : Function.Surjective f := by
      intro z
      obtain ⟨i,e⟩ := bad z
      exact ⟨i,e.symm⟩
    have t := Fintype.card_le_of_surjective f g
    simp at t
  obtain ⟨z,miss⟩ := out
  let u := fun i : Fin 17 => if a : i.val<16 then f ⟨i,a⟩ else z
  have inj : Function.Injective u := by
    intro i j eq
    unfold u at eq
    split_ifs at eq
    · exact Fin.ext (congrArg (fun x : Fin 16 => x.val) (h eq))
    · exact (miss _ eq.symm).elim
    · exact (miss _ eq).elim
    · exact Fin.ext (by omega)
  refine ⟨u, (Fintype.bijective_iff_injective_and_card u).mpr ⟨inj,rfl⟩,?_⟩
  intro i
  simp [u]

def put (u : Fin 17 → Fin 17) (q : Q) (i : ℕ) :=
  if h : i<17 then u ⟨i,h⟩ else q i

theorem classifyWord (h : Consistent m q) (missing : ∃ s b, act m s b=none) :
    ∃ (u : Fin 17 → Fin 17) (b : Bool), Function.Bijective u ∧ Fits (put u q) b 208 := by
  obtain ⟨k,g⟩ := choice h
  obtain ⟨u,bij,lab⟩ := extend (anchorInj h g)
  by_contra bad
  have avoid (b : Bool) : ¬ Fits (put u q) b 208 :=
    fun e => bad ⟨u,b,bij,e⟩
  have co : Consistent m (put u q) := by
    intro i lo hi
    simp only [put, dite_eq_right (by omega : ¬i<17),dite_eq_right (by omega : ¬i+1<17)]
    exact h _ lo hi
  have inj : ∀ i j, i<17 → j<17 → put u q i=put u q j → i=j := by
    intro i j a b e
    simp only [put,dite_eq_left a,dite_eq_left b] at e
    have eq : (⟨i,a⟩ : Fin 17)=⟨j,b⟩ := bij.1 e
    exact congrArg Fin.val eq
  have surj : ∀ s, ∃ j, j<17 ∧ s=put u q j := by
    intro s
    obtain ⟨j,rfl⟩ := bij.2 s
    exact ⟨j.val,j.isLt,by simp [put]⟩
  let p : Counter := ⟨m,put u q,co,inj,surj,missing,avoid⟩
  have base : Base p k := by
    constructor
    · intro i lo
      change put u q (17+anchors k i)=put u q i
      simp only [put,dite_eq_right (by omega : ¬17+anchors k i<17),dite_eq_left (by omega : i<17)]
      exact (lab ⟨i,lo⟩).symm
    · intro i a
      rcases a with ⟨rfl,z⟩|⟨rfl,z⟩
      · exact g.2.1 z
      · exact g.2.2.1 z
  rcases g.1 with rfl|rfl|rfl
  · exact proof16 p base
  · exact proof52 p base
  · exact proof56 p base

end TM17.Trace93
#print axioms TM17.Trace93.classifyWord
