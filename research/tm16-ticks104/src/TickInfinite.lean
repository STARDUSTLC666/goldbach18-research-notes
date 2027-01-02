import TickSeries
import Mathlib.Data.Nat.Find
/-! First failing query and the value left by its counter.
The generic locality argument adapts R101 ThreeLimit. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Three.Count.Cells

section Locality
variable {d : ℕ} (m : Machine d) {x y z : Config d} {t a : ℕ}

def Near (x y : Config d) (a : ℕ) :=
  x.1=y.1 ∧ ∀ i : ℤ, i<(a:ℤ) → x.2 i=y.2 i

theorem oneMore (h : Near x y (a+1)) (f : step m x=some z) :
    ∃ v, step m y=some v ∧ Near z v a := by
  obtain ⟨⟨ink,dir,s⟩,test,rfl⟩ := Option.map_eq_some_iff.mp f
  have same := h.2 0 (by omega)
  rw [h.1,same] at test
  unfold step
  simp only [test,Option.map_some]
  refine ⟨_,rfl,rfl,?_⟩
  intro i hi
  cases dir
  · change (if i+(-1)=0 then ink else x.2 (i+(-1)))=
      (if i+(-1)=0 then ink else y.2 (i+(-1)))
    rw [h.2 _ (by omega)]
  change (if i+1=0 then ink else x.2 (i+1))=
    (if i+1=0 then ink else y.2 (i+1))
  rw [h.2 _ (by omega)]

theorem forward (h : Near x y (a+t)) (f : run m x t=some z) :
    ∃ v, run m y t=some v ∧ Near z v a := by
  induction t generalizing a z with
  | zero =>
    change some x=some z at f
    cases f
    exact ⟨y,rfl,h⟩
  | succ t ih =>
    change (run m x t).bind (step m)=some z at f
    change ∃ v, (run m y t).bind (step m)=some v ∧ Near z v a
    cases e : run m x t with
    | none => rw [e] at f;contradiction
    | some b =>
      rw [e,Option.bind_some] at f
      rw [show a+(t+1)=a+1+t by omega] at h
      obtain ⟨v,g,near⟩ := ih h e
      rw [g,Option.bind_some]
      exact oneMore m near f

theorem agreesUntil (h : Near x y t) :
    run m x t=none ↔ run m y t=none := by
  constructor
  · intro dead
    cases e : run m y t with
    | none => rfl
    | some z =>
      have f : Near y x (0+t) := by
        rw [Nat.zero_add]
        exact ⟨h.1.symm,fun _ hi => (h.2 _ hi).symm⟩
      obtain ⟨v,g,_⟩ := forward m f e
      rw [g] at dead
      contradiction
  intro dead
  cases e : run m x t with
  | none => rfl
  | some z =>
    obtain ⟨v,g,_⟩ := forward m (a:=0) (by rw [Nat.zero_add];exact h) e
    rw [g] at dead
    contradiction

end Locality

variable {w : Series} {j t n k : ℕ}

theorem prefixNear (w : Series) (a b : ℕ) (h : a≤b) :
    Near (tapeOf (take w b)) (sourceOf w) a := by
  refine ⟨rfl,?_⟩
  intro i hi
  cases i with
  | ofNat i =>
    have h₁ := largeSize w b
    change (i:ℤ)<(a:ℤ) at hi
    exact (readInput w b i (by omega)).symm
  | negSucc i =>
    change [true][i]?.getD false=(i==0)
    cases i <;> simp

def fails (w : Series) (j : ℕ) := count (w j).1 ≤ (w j).2
def earliestAt (w : Series) (j : ℕ) := fails w j ∧ ∀ i<j, ¬fails w i
def budget (x : Request) := x.1+5+5*x.2

theorem firstIsEnough (h : earliestAt w j) : enough (take w j) := by
  intro x hmem
  obtain ⟨i,lt,rfl⟩ := (takeMem w j).mp hmem
  exact Nat.lt_of_not_ge (h.2 i lt)

theorem firstOutcome (v : ∀ i, 4≤(w i).1) (h : earliestAt w j) :
    ∃ t z l r, 14*j+(w j).1+11≤t ∧ Saved (take w j) [] l ∧
      run table (sourceOf w) t=some z ∧
      Near (view (terminal (w j).1 l (result (w j).1 (w j).2 r))) z (budget (w j)) ∧
      step table z=none ∧ (∀ u, run table (sourceOf w) u=none ↔ t<u) := by
  obtain ⟨i,l,le,ledger,path⟩ := stopAfter (limited v j) (firstIsEnough h) (v j) h.1
  let b := j+1+(budget (w j)+i)
  obtain ⟨xs,e⟩ := takeMore w (j+1) (budget (w j)+i)
  change take w b = take w (j+1) ++ xs at e
  have g : run table (tapeOf (take w b)) i =
      some (view (terminal (w j).1 l (result (w j).1 (w j).2 (pack xs [])))) := by
    unfold tapeOf
    rw [e,take,List.append_assoc,packJoin]
    exact iterate_sound (path (pack xs []))
  have near := prefixNear w (budget (w j)+i) b (by unfold b;omega)
  obtain ⟨z,out,matchZ⟩ := forward table near g
  have q : z.1=4 := matchZ.1.symm
  have f : z.2 0=false := (matchZ.2 0 (by unfold budget;omega)).symm
  have last : step table z=none := by
    unfold step
    rw [q,f]
    rfl
  rw [takeLen] at le
  exact ⟨i,z,l,_,le,ledger,out,matchZ,last,fun _ => afterStop out last⟩

theorem anyToFirst (bad : ∃ i, fails w i) : ∃ i, earliestAt w i := by
  classical
  exact ⟨Nat.find bad,Nat.find_spec bad,fun _ lt => Nat.find_min bad lt⟩

theorem allRows (v : ∀ i, 4≤(w i).1) :
    (∃ t, HaltAt normalized (stream w) t) ↔ ∃ i, fails w i := by
  unfold normalized stream
  simp only [liftHalt swap swap undo,haltExists]
  constructor
  · rintro ⟨t,h⟩
    have dead := (agreesUntil table (prefixNear w t t le_rfl)).mpr h
    obtain ⟨ys,n,k,zs,eq,_,c,_⟩ := stopIndex (limited v t) dead
    have mem : (n,k)∈take w t := by rw [eq];simp
    obtain ⟨i,_,he⟩ := (takeMem w t).mp mem
    exact ⟨i,by unfold fails;rw [he];exact c⟩
  intro bad
  obtain ⟨i,h⟩ := anyToFirst bad
  obtain ⟨a,_,_,_,_,_,_,_,_,when⟩ := firstOutcome v h
  exact ⟨a+1,(when _).mpr (by omega)⟩

theorem rowAtStop (v : ∀ i, 4≤(w i).1) (h : HaltAt normalized (stream w) t) :
    ∃ i z, earliestAt w i ∧ 14*i+(w i).1+11≤t ∧
      run normalized (stream w) t = some z ∧ step normalized z=none ∧
      ∀ j<(w i).2, (z.2 (.ofNat ((w i).1+5+5*j))=false ↔ j<count (w i).1) := by
  obtain ⟨i,f⟩ := anyToFirst ((allRows v).mp ⟨t,h⟩)
  obtain ⟨a,z,l,r,le,_,runZ,near,endZ,when⟩ := firstOutcome v f
  unfold normalized stream at h ⊢
  rw [liftHalt swap swap undo,haltStep,ne_eq,when,when] at h
  have eq : t=a := by omega
  subst t
  refine ⟨i,lift swap z,f,le,?_,?_,?_⟩
  · rw [liftRun swap swap undo,runZ];rfl
  · rw [liftStep swap swap undo,endZ];rfl
  intro j hj
  generalize e : w i=x at hj near ⊢
  rcases x with ⟨n,k⟩
  simp only [budget] at near
  change j<k at hj
  change z.2 (.ofNat (n+5+5*j))=false ↔ j<count n
  have hindex : Int.ofNat (n+5+5*j) < ((n+5+5*k:ℕ):ℤ) := by
    change ((n+5+5*j:ℕ):ℤ) < _
    omega
  rw [←near.2 _ hindex,show n+5+5*j=n+(5*j+2+1)+1+1 by omega]
  change (zero n (true::result n k r))[n+(5*j+2+1)]?.getD false = false ↔ _
  rw [skipRep]
  exact counterBit _ _ _ _ (by omega)

end TM17.Three.Count.Cells
#print axioms TM17.Three.Count.Cells.firstOutcome
#print axioms TM17.Three.Count.Cells.allRows
#print axioms TM17.Three.Count.Cells.rowAtStop
