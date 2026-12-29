import LadderRows
/-!
Uniform non-repetition on all valid row entries with a finite prefix.
Even a failed row pushes a surviving one at least one position farther
to the left relative to the new head. Thus no finite orbit can contain
the complete run, even when configurations are centred on the head.
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace TM17.Ladder

variable {n w t b : ℕ} {l : Bits} {c d : Config 17}

def Witness (n : ℕ) (l : Bits) (w : ℕ) : Prop :=
  w=n-1 ∨ ∃ j, l[j]?.getD false=true ∧ w=n+1+j

theorem Witness.seen (h : Witness n l w) (hn : 4≤n) :
    (view (row n l [])).2 (.negSucc (w-1))=true := by
  change (one (n-2-1) (false::true::false::l))[w-1]?.getD false=true
  apply (read_rep _ _ _ _).mpr
  rcases h with eq|⟨j,hj,eq⟩
  · right
    refine ⟨by omega,?_⟩
    rw [show w-1-(n-2-1)=1 by omega]
    rfl
  · right
    refine ⟨by omega,?_⟩
    rw [show w-1-(n-2-1)=j+3 by omega]
    exact hj

theorem Witness.next (h : Witness n l w) (hn : 4≤n) :
    Witness (n+2) l (w+2) := by
  rcases h with eq|⟨j,hj,eq⟩
  · exact .inl (by omega)
  · exact .inr ⟨j,hj,by omega⟩

theorem Witness.push (h : Witness n l w) {p : ℕ} (hp : p+5≤n) :
    Witness (n-p-1) (west p l) (w+1) := by
  rcases h with eq|⟨j,hj,eq⟩
  · right
    refine ⟨p,?_,by omega⟩
    exact (read_rep _ _ _ _).mpr (.inl ⟨by omega,rfl⟩)
  · right
    refine ⟨p+2+j,?_,by omega⟩
    apply (read_rep _ _ _ _).mpr
    right
    refine ⟨by omega,?_⟩
    rw [show p+2+j-(p+1)=j+1 by omega]
    exact hj

theorem far (hn : 4≤n) (he : 2 ∣ n) (l : Bits) (k : ℕ) :
    ∃ m z t w, 4≤m ∧ 2 ∣ m ∧ k≤w ∧ Witness m z w ∧
      flies t (row n l []) (row m z []) := by
  induction k with
  | zero => exact ⟨n,l,0,n-1,hn,he,Nat.zero_le _,.inl rfl,rfl⟩
  | succ k ih =>
    obtain ⟨m,z,t,w,hm,ev,le,h,g⟩ := ih
    by_cases ok : Good m
    · exact ⟨m+2,z,t+rowTime m,w+2,by omega,by omega,by omega,h.next hm,
        g.plus (win hm ev ok z)⟩
    obtain ⟨_,lo,odd,_,_⟩ := data hm ev ok
    exact ⟨m-pick (m-2)-1,west (pick (m-2)) z,t+lossTime m,w+1,
      by omega,by omega,by omega,h.push (by omega),g.plus (lose hm ev ok z)⟩

def Unbounded (c : Config 17) : Prop :=
  ∀ k, ∃ t d i, k≤i ∧ run board c t=some d ∧ d.2 (.negSucc i)=true

theorem growth (hn : 4≤n) (he : 2 ∣ n) (l : Bits) :
    Unbounded (view (row n l [])) := by
  intro k
  obtain ⟨m,z,t,w,hm,_,le,h,g⟩ := far hn he l (k+2)
  exact ⟨t,_,w-1,by omega,g,h.seen hm⟩

theorem blankGrowth : Unbounded (blank 0) := by
  intro k
  obtain ⟨t,d,i,le,g,h⟩ := growth (by decide : 4≤4) (by decide) [] k
  refine ⟨80+t,d,i,le,?_,h⟩
  rw [←view_vacant,run_add,iterate_sound boot]
  exact g

def Bound (c : Config 17) (b : ℕ) : Prop :=
  ∀ i, b≤i → c.2 (.negSucc i)=false

theorem Bound.stepBound (h : Bound c b) (g : step board c=some d) :
    Bound d (b+1) := by
  obtain ⟨⟨bit,dir,s⟩,_,rfl⟩ := Option.map_eq_some_iff.mp g
  intro i hi
  cases dir
  · change (if Int.negSucc i+(-1)=0 then bit else c.2 (Int.negSucc i+(-1)))=false
    rw [show Int.negSucc i+(-1)=Int.negSucc (i+1) by omega,ite_eq_right (by omega)]
    exact h _ (by omega)
  · change (if Int.negSucc i+1=0 then bit else c.2 (Int.negSucc i+1))=false
    rw [show Int.negSucc i+1=Int.negSucc (i-1) by omega,ite_eq_right (by omega)]
    exact h _ (by omega)

theorem Bound.support (h : Bound c b) (g : run board c t=some d) :
    Bound d (b+t) := by
  induction t generalizing d with
  | zero =>
    change some c=some d at g
    cases g
    exact h
  | succ t ih =>
    change (run board c t).bind (step board)=some d at g
    cases e : run board c t with
    | none => rw [e] at g;contradiction
    | some z =>
      rw [e] at g
      exact (ih e).stepBound g

theorem boundedOrbit {a u : ℕ} (lt : a<u) (eq : run board c a=run board c u)
    (j : ℕ) : ∃ i, i<u ∧ run board c j=run board c i := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases small : j<u
    · exact ⟨j,small,rfl⟩
    obtain ⟨i,hi,r⟩ := ih (a+(j-u)) (by omega)
    refine ⟨i,hi,?_⟩
    rw [run_add,eq,←run_add,show u+(j-u)=j by omega] at r
    exact r

theorem Unbounded.distinct (h : Unbounded c) (bd : Bound c b) {a u : ℕ} (lt : a<u) :
    run board c a≠run board c u := by
  intro e
  obtain ⟨t,d,i,le,g,v⟩ := h (b+u)
  obtain ⟨k,small,r⟩ := boundedOrbit lt e t
  rw [r] at g
  rw [bd.support g i (by omega)] at v
  contradiction

theorem Unbounded.alive (h : Unbounded c) (bd : Bound c b) (t : ℕ) :
    run board c t≠none := by
  intro g
  apply h.distinct bd (by omega : t<t+1)
  rw [run_add,g]
  rfl

theorem rowBound (n : ℕ) (l : Bits) :
    Bound (view (row n l [])) (row n l []).left.length := by
  intro i hi
  change (row n l []).left[i]?.getD false=false
  rw [List.getElem?_eq_none hi]
  rfl

theorem rowDistinct (hn : 4≤n) (he : 2 ∣ n) (l : Bits) {a u : ℕ} (lt : a<u) :
    run board (view (row n l [])) a≠run board (view (row n l [])) u :=
  (growth hn he l).distinct (rowBound n l) lt

theorem rowAlive (hn : 4≤n) (he : 2 ∣ n) (l : Bits) (t : ℕ) :
    run board (view (row n l [])) t≠none :=
  (growth hn he l).alive (rowBound n l) t

theorem blankBound : Bound (blank 0) 0 := fun _ _ => rfl

theorem blankDistinct {a u : ℕ} (lt : a<u) : run board (blank 0) a≠run board (blank 0) u :=
  blankGrowth.distinct blankBound lt

theorem blankAlive (t : ℕ) : run board (blank 0) t≠none :=
  blankGrowth.alive blankBound t

end TM17.Ladder
#print axioms TM17.Ladder.rowDistinct
#print axioms TM17.Ladder.rowAlive
#print axioms TM17.Ladder.blankDistinct
#print axioms TM17.Ladder.blankAlive
