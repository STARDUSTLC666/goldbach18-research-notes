import CountClock
/-! Every ordered decomposition produces its own full certificate
configuration, reached once, in descending order of the first summand.
The suffix clock specifies the instant without referring to a simulator. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Three.Count
variable {m n c a b p q s t : ℕ}

theorem atCandidate (hc : 2≤c) (bad : ¬c.Prime) (m : ℕ) (hq : 2≤q)
    (hp : 2≤p) (lo : p≤m+1) (sum : p+b=m+1+q) (l r : Bits) :
    ∃ i, i+work (p-1) b c=work m q c ∧
      Go table i (point (m+1) q l (gap c r)) (point p b l (gap c r)) := by
  induction m generalizing q with
  | zero => omega
  | succ m ih =>
    by_cases h : p=m+2
    · rw [h,show b=q by omega]
      exact ⟨0,Nat.zero_add _,Go.refl _ _⟩
    obtain ⟨i,e,g⟩ := ih (q:=q+1) (by omega) (by omega) (by omega)
    refine ⟨_,?_,(cycle hc bad (by omega : 2≤m+2) hq l r).plus g⟩
    rw [workStep,Nat.add_assoc,e]

def report (p q c : ℕ) :=
  lift swap (view (start (certificate p q []) (gap c [])))

def tailTime (p q c : ℕ) :=
  extra c + returnTime p q + work (p-2) (q+1) c + 1

theorem workGood (c : ℕ) (hp : p.Prime) (hq : q.Prime) :
    work (p-1) q c+1=issued p q+tailTime p q c := by
  obtain ⟨i,rfl⟩ : ∃ i,p=i+2 := ⟨p-2,by have := hp.two_le;omega⟩
  change work (i+1) q c+1=_
  rw [workStep,localTime,ite_eq_left hp,ite_eq_left hq,
    ite_eq_left (And.intro hp hq),successCost,tailTime]
  rw [show i+2-2=i by omega]
  omega

theorem reported (hn : 4≤n) (hc : 2≤c) (bad : ¬c.Prime)
    (member : (p,q) ∈ pairs n) :
    ∃ t, run normalized (initial n c) t=some (report p q c) ∧
      t+tailTime p q c=duration n c := by
  obtain ⟨hp,hq,sum⟩ := (membership hn).mp member
  have a := hp.two_le
  have b := hq.two_le
  obtain ⟨i,e,st⟩ := atCandidate hc bad (n-3) (by decide : 2≤2)
    a (by omega) (b:=q) (by omega) [] []
  rw [show n-3+1=n-2 by omega] at st
  have path := ((load hn [] _).plus st).plus (accept hp hq [] (gap c []))
  refine ⟨n+10+i+issued p q,?_,?_⟩
  · change run (image swap swap) (lift swap (source n c)) _=_
    rw [liftRun swap swap undo]
    have eq : run table (source n c) (n+10+i+issued p q)=
        some (view (start (certificate p q []) (gap c []))) := iterate_sound path
    rw [eq]
    rfl
  have eq := workGood c hp hq
  unfold work at e
  unfold work at eq
  unfold duration overhead count pairs
  omega

theorem strictSuffix (hc : 2≤c) (bad : ¬c.Prime)
    (ha : a.Prime) (hb : b.Prime) (qlo : 2≤q)
    (sum : a+b=p+q) (lt : a<p) : tailTime a b c<tailTime p q c := by
  have alo := ha.two_le
  obtain ⟨i,h,_⟩ := atCandidate hc bad (p-2) (by omega : 2≤q+1)
    alo (by omega) (b:=b) (by omega) [] []
  have e := workGood c ha hb
  unfold tailTime at *
  unfold extra at *
  omega

theorem noRepeat {d : ℕ} {M : Machine d} {x y : Config d} {u : ℕ}
    (halt : HaltAt M x u) (first : run M x s=some y) (second : run M x t=some y)
    (lt : s<t) : False := by
  obtain ⟨z,path,dead⟩ := halt
  have after (k : ℕ) (big : u<k) : run M x k=none := by
    have f : run M x (u+1)=none := by rw [run_add,path];exact dead
    rw [show k=u+1+(k-(u+1)) by omega,run_add,f]
    rfl
  have bound : s≤u := by
    by_contra! big
    rw [after _ big] at first
    contradiction
  have eq : run M x (t+(u-s))=run M x (s+(u-s)) := by
    rw [run_add,run_add M x s,first,second]
  rw [after _ (by omega),show s+(u-s)=u by omega,path] at eq
  contradiction

theorem uniqueReport (hn : 4≤n) (hc : 2≤c) (bad : ¬c.Prime)
    (member : (p,q) ∈ pairs n) :
    ∃! t, run normalized (initial n c) t=some (report p q c) := by
  obtain ⟨i,e,_⟩ := reported hn hc bad member
  have halt := (exactTime hn hc bad (t:=duration n c)).mpr rfl
  refine ⟨i,e,?_⟩
  intro j g
  rcases lt_trichotomy j i with a|a|a
  · exact False.elim (noRepeat halt g e a)
  · exact a
  exact False.elim (noRepeat halt e g a)

theorem reportOrder (hn : 4≤n) (hc : 2≤c) (bad : ¬c.Prime)
    (m₁ : (p,q) ∈ pairs n) (m₂ : (a,b) ∈ pairs n) (lt : a<p)
    (seen₁ : run normalized (initial n c) s=some (report p q c))
    (seen₂ : run normalized (initial n c) t=some (report a b c)) : s<t := by
  obtain ⟨i,g,e⟩ := reported hn hc bad m₁
  obtain ⟨j,h,f⟩ := reported hn hc bad m₂
  have si := (uniqueReport hn hc bad m₁).unique seen₁ g
  have tj := (uniqueReport hn hc bad m₂).unique seen₂ h
  obtain ⟨_,hq,sum⟩ := (membership hn).mp m₁
  obtain ⟨ha,hb,same⟩ := (membership hn).mp m₂
  have x := strictSuffix hc bad ha hb hq.two_le (same.trans sum.symm) lt
  omega

end TM17.Three.Count
#print axioms TM17.Three.Count.reported
#print axioms TM17.Three.Count.uniqueReport
#print axioms TM17.Three.Count.reportOrder
