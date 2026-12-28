import GapOrbit
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state local
controller uses a split right word and leaves J0 free. It is a partial
construction. No self-start or correct merge is claimed.
-/
/-!
# Two obstructions for this controller
Every pair with p≥2, q≥1 remains live. The blank start in A drifts left.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Gap
variable {p q : ℕ}

def Ready (x : Config 17) : Prop :=
  ∃ p q : ℕ, ∃ l : Bits, 2≤p ∧ 1≤q ∧ x=view (work p q l [])

theorem padding (p q : ℕ) (l : Bits) :
    view (work p q l [false,false])=view (work p q l []) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      change (rep true q (zero 3 []))[j]?.getD false=(rep true q (zero 1 []))[j]?.getD false
      apply Bool.eq_iff_iff.mpr
      have a : ∀ k, (zero 3 [])[k]?.getD false=false := allZero_zero 3 allZero_nil
      have b : ∀ k, (zero 1 [])[k]?.getD false=false := allZero_zero 1 allZero_nil
      simp only [read_rep,a,b]

theorem another {x : Config 17} (ready : Ready x) :
    ∃ n y, 0<n ∧ run program x n=some y ∧ Ready y := by
  obtain ⟨p,q,l,hp,hq,rfl⟩ := ready
  by_cases h : p.Prime
  · rw [←padding]
    by_cases unit : q=1
    · subst q
      exact ⟨_,_,by unfold bumpTime;omega,iterate_sound (bumpAny h l []),
        p+2,1,l,by omega,by decide,rfl⟩
    by_cases right : q.Prime
    · exact ⟨_,_,by unfold joinTime;omega,iterate_sound (joinAny h right l []),
        p+q+1,1,l,by omega,by decide,rfl⟩
    · have g := push h (by omega : 2≤q) right l []
      have ne : q≠2 := fun e => right (e.symm ▸ Nat.prime_two)
      exact ⟨_,_,by unfold rightTime;omega,iterate_sound g,
        q-1,1,stack p l,by omega,by decide,rfl⟩
  · have ne : p≠2 := fun e => h (e.symm ▸ Nat.prime_two)
    have g : Go program (leftTime p) (work p q l []) (work (p-1) (q+1) l []) :=
      decline hp h l (one q [false])
    exact ⟨_,_,by unfold leftTime;omega,iterate_sound g,p-1,q+1,l,by omega,by omega,rfl⟩

theorem live (t : ℕ) {x : Config 17} (ready : Ready x) : ∃ y, run program x t=some y := by
  induction t using Nat.strong_induction_on generalizing x with
  | ind t ih =>
    obtain ⟨n,y,gt,g,h⟩ := another ready
    by_cases early : t<n
    · rw [show n=t+(n-t) by omega,run_add] at g
      obtain ⟨w,path,_⟩ := Option.bind_eq_some_iff.mp g
      exact ⟨w,path⟩
    · obtain ⟨z,path⟩ := ih (t-n) (by omega) h
      refine ⟨z,?_⟩
      rw [show t=n+(t-n) by omega,run_add,g,Option.bind_some]
      exact path

theorem allPairs (hp : 2≤p) (hq : 1≤q) (t : ℕ) :
    ∃ y, run program (Long.pair p q) t=some y := by
  apply live
  refine ⟨p,q,[false,false],hp,hq,?_⟩
  unfold work Split.trial
  rw [show p-2+1=p-1 by omega]
  exact (Long.viewPair (by omega : 1≤p) q allZero_nil allZero_nil).symm

def drift (n : ℕ) : Tape 17 := R 14 [] (false::one n [false,true,false,true,false])

theorem driftZ (n : ℕ) : Go program (12+n) (R 0 (zero 2 []) (zero 4 [])) (drift n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.plus (show Go program 1 (drift n) (drift (n+1)) from rfl)

theorem blankPath (n : ℕ) : run program (blank 0) (12+n)=some (view (drift n)) := by
  have g := iterate_sound (driftZ n)
  rw [Long.blankView 2 3] at g
  exact g

theorem driftDistinct {i j : ℕ} (lt : i<j) : view (drift i)≠view (drift j) := by
  intro eq
  have b : (view (drift j)).2 (.ofNat (i+1))=true := by
    change (rep true j _)[i]?.getD false=true
    exact (read_rep true j i _).mpr (.inl ⟨lt,rfl⟩)
  rw [←eq] at b
  change (rep true i [false,true,false,true,false])[i]?.getD false=true at b
  simp [read_rep] at b

theorem blankLive (t : ℕ) : ∃ y, run program (blank 0) t=some y := by
  have g := blankPath t
  rw [Nat.add_comm 12 t,run_add] at g
  obtain ⟨w,path,_⟩ := Option.bind_eq_some_iff.mp g
  exact ⟨w,path⟩

theorem blankNeverRepeats (i j : ℕ) (lt : i<j) :
    run program (blank 0) i ≠ run program (blank 0) j := by
  intro e
  have eq : run program (blank 0) (12+i)=run program (blank 0) (12+j) := by
    rw [Nat.add_comm 12 i,Nat.add_comm 12 j,run_add,run_add,e]
  rw [blankPath,blankPath] at eq
  exact driftDistinct lt (Option.some.inj eq)

end TM17.Gap
#print axioms TM17.Gap.another
#print axioms TM17.Gap.allPairs
#print axioms TM17.Gap.blankPath
#print axioms TM17.Gap.blankLive
#print axioms TM17.Gap.blankNeverRepeats
