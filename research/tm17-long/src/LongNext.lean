import LongNever
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state controller
starts in A, retains the original pair encoding and provides a complete
trial at both entries. Its right-composite branch is defective.
-/
/-!
# The first and last standard inputs

A monitored run from a standard pair is allowed to see only its origin.
If it ends on a different pair, an earlier return to the origin would
let determinism bring the endpoint forward, a contradiction.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Long
variable {p q i j t : ℕ}

def First (p q i j t : ℕ) : Prop :=
  0<t ∧ run table (pair p q) t=some (pair i j) ∧
  ∀ a b n : ℕ, 1≤a → 0<n → n<t → run table (pair p q) n≠some (pair a b)

namespace Watch

theorem reset (perm : Watch.Permit) (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Track perm (2*(p+q)+15) (testingZ p q l (false::false::r))
      (pairZ (p+q) 2 l r) := by
  let y := true::true::false::r
  let x := false::firstWord p l
  have start : Track perm 4 (testingZ p q l (false::false::r))
      (L 2 (one q x) (false::y)) := by rfl
  have sweep := Track.sweepL perm (show act table 2 true=some (true,false,2) from rfl) (by decide)
    q x (false::y)
  have bridge : Track perm 3 (L 2 x (one q (false::y)))
      (L 15 (firstWord p l) (one (q+1) (false::y))) := by
    obtain ⟨i,rfl⟩ : ∃ i,p=i+1 := ⟨p-1,by omega⟩
    rfl
  exact (((start.plus sweep).plus bridge).plus (pack perm p q (by omega) l y)).time (by omega)


theorem first {x y : Tape 17} (origin : view x=pair p q) (dest : view y=pair i j)
    (hi : 1≤i) (ne : pair i j≠pair p q) (gt : 0<t)
    (g : Track (fun z => z=pair p q) t x y) : First p q i j t := by
  have endpoint := iterate_sound g.run
  rw [origin,dest] at endpoint
  refine ⟨gt,endpoint,?_⟩
  intro a b n ha pos lt visit
  rw [←origin] at visit
  have eq : pair a b=pair p q := g.allowed lt ha visit
  rw [origin,eq] at visit
  rw [show t=n+(t-n) by omega,run_add,visit,Option.bind_some] at endpoint
  rw [←origin] at endpoint
  exact ne (g.allowed (by omega) hi endpoint)

end Watch

theorem firstLeft (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) :
    First p q (p-1) (q+1) (leftTime p) := by
  have origin := viewPair (by omega : 1≤p) q allZero_nil allZero_nil
  have dest := viewPair (by omega : 1≤p-1) (q+1) allZero_nil allZero_nil
  have ne : pair (p-1) (q+1)≠pair p q := by
    intro e
    have a : (pair (p-1) (q+1)).2 ((q:ℤ)+1)=true := by apply decide_eq_true;omega
    have b : (pair p q).2 ((q:ℤ)+1)=false := by apply decide_eq_false;omega
    rw [e,b] at a
    contradiction
  exact Watch.first origin dest (by omega) ne (by unfold leftTime;omega)
    (Watch.leftPairZ _ hp bad q [] [] (fun _ _ _ _ => origin))

theorem firstMerge (hp : p.Prime) (hq : q.Prime) :
    First p q (p+q) 2 (mergeTime p q) := by
  have p2 := hp.two_le
  have q2 := hq.two_le
  have origin := viewPair (by omega : 1≤p) q allZero_nil
    (allZero_cons (allZero_cons allZero_nil))
  have dest := viewPair (by omega : 1≤p+q) 2 allZero_nil allZero_nil
  have ne : pair (p+q) 2≠pair p q := by
    intro e
    have a : (pair (p+q) 2).2 (-((p:ℤ)+q))=true := by apply decide_eq_true;omega
    have b : (pair p q).2 (-((p:ℤ)+q))=false := by apply decide_eq_false;omega
    rw [e,b] at a
    contradiction
  exact Watch.first origin dest (by omega) ne (by unfold mergeTime;omega)
    ((Watch.exitZ _ hp hq [] [false,false] (fun _ _ _ _ => origin)).plus
      (Watch.reset _ p2 q [] []))

theorem lastUnit (q i j : ℕ) : ¬reaches table (pair 1 q) (pair i j) := by
  rintro ⟨n,gt,path⟩
  by_cases e : n=1
  · rw [e,pathOne] at path
    have eq : (4:Fin 17)=1 := congrArg Prod.fst (Option.some.inj path)
    contradiction
  rw [show n=2+(n-2) by omega,run_add,boundary] at path
  contradiction

/-- The first input with positive right argument appears at move 69.
At move 24 one can read a degenerate (3,0), so positivity matters. -/
def clearBoot (t : ℕ) : Bool :=
  match iterate table (R 0 (zero 3 []) (zero 7 [])) t with
  | none => false
  | some x => x.s != 1 || x.here || !x.right[0]?.getD false

set_option maxRecDepth 10000 in
private theorem checkedBoot : ∀ t : Fin 69, clearBoot t=true := by decide +kernel

theorem firstBoot (lt : t<69) (hi : 1≤i) (hj : 1≤j) :
    run table (blank 0) t≠some (pair i j) := by
  intro h
  have test := checkedBoot ⟨t,lt⟩
  change clearBoot t=true at test
  unfold clearBoot at test
  cases e : iterate table (R 0 (zero 3 []) (zero 7 [])) t with
  | none => simp [e] at test
  | some x =>
    have a := iterate_sound e
    rw [blankView,h] at a
    have eq := Option.some.inj a
    have state : x.s=1 := (congrArg Prod.fst eq).symm
    have here : x.here=false := by
      change (view x).2 0=false
      rw [←eq]
      apply decide_eq_false;omega
    have right : x.right[0]?.getD false=true := by
      change (view x).2 1=true
      rw [←eq]
      apply decide_eq_true;omega
    simp [e,state,here,right] at test

end TM17.Long
#print axioms TM17.Long.firstBoot
#print axioms TM17.Long.firstLeft
#print axioms TM17.Long.firstMerge
#print axioms TM17.Long.lastUnit
