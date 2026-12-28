import LongNext
import LongClause
/-! Exact characterization of all positive standard pairs on the blank run.
The proof works at individual step resolution, including the trial loops. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace TM17.Long.Checked
variable {p q i j a b t m : ℕ}

theorem injectPair (hp : 1≤p) (hi : 1≤i) (e : pair p q=pair i j) : p=i ∧ q=j := by
  have atBit : ∀ k : ℤ, (pair p q).2 k=true ↔ (pair i j).2 k=true := by
    rw [e]; intro; rfl
  have u := atBit (-(p:ℤ)-1)
  have v := atBit (-(i:ℤ)-1)
  have w := atBit ((j:ℤ)+1)
  have z := atBit ((q:ℤ)+1)
  simp only [pair,decide_eq_true_eq] at u v w z
  have r := u.mp (.inr (.inl trivial))
  have s := v.mpr (.inr (.inl trivial))
  have l : q≤j := by by_contra! less; have := w.mp (by omega); omega
  have d : j≤q := by by_contra! less; have := z.mpr (by omega); omega
  omega

def LErow (p q i j : ℕ) : Prop :=
  p+q < i+j ∨ (p+q=i+j ∧ q≤j)

def Admissible (p q : ℕ) : Prop :=
  1≤p ∧ 2≤q ∧ (p+q)%2=0 ∧ Rows.EarlierClear (p+q) q

def Seen (p q i j : ℕ) : Prop :=
  ∃ n, run table (pair p q) n=some (pair i j)

theorem cutFirst (g : First p q a b t) (hi : 1≤i)
    (h : run table (pair p q) m=some (pair i j)) (pos : 0<m) :
    t≤m ∧ run table (pair a b) (m-t)=some (pair i j) := by
  have le : t≤m := by
    by_contra! lt
    exact g.2.2 i j m hi pos lt h
  rw [show m=t+(m-t) by omega,run_add,g.2.1,Option.bind_some] at h
  exact ⟨le,h⟩

theorem seenFirst (g : First p q a b t) (hp : 1≤p) (hi : 1≤i) :
    Seen p q i j ↔ (p=i ∧ q=j) ∨ Seen a b i j := by
  constructor
  · rintro ⟨n,h⟩
    cases n with
    | zero => exact .inl (injectPair hp hi (Option.some.inj h))
    | succ n => exact .inr ⟨_,(cutFirst g hi h (by omega)).2⟩
  rintro (⟨rfl,rfl⟩|⟨n,h⟩)
  · exact ⟨0,rfl⟩
  exact ⟨t+n,by rw [run_add,g.2.1,Option.bind_some,h]⟩

theorem progress (ok : Admissible p q)
    (path : run table (pair p q) m=some (pair 89 9)) (pos : 0<m) :
    ∃ a b t, First p q a b t ∧ Admissible a b ∧ LErow p q a b ∧
      ∀ i j, Admissible i j → LErow p q i j → p=i ∧ q=j ∨ LErow a b i j := by
  obtain ⟨hp,hq,ev,early⟩ := ok
  by_cases small : p=1
  · subst p
    exact (lastUnit q 89 9 ⟨m,pos,path⟩).elim
  by_cases prime : p.Prime
  · by_cases right : q.Prime
    · refine ⟨p+q,2,_,firstMerge prime right,⟨by omega,by decide,by omega,
        fun _ _ _ h _ => h.two_le⟩,.inl (by omega),?_⟩
      rintro i j ⟨_,two,even,clear⟩ le
      unfold LErow at le ⊢
      by_cases eq : i+j=p+q
      · have := clear p q prime right eq.symm
        omega
      omega
    exact (rightNever prime hq right (by decide : 1≤89) ⟨m,pos,path⟩).elim
  refine ⟨p-1,q+1,_,firstLeft (by omega) prime q,
    ⟨by omega,by omega,by omega,?_⟩,.inr ⟨by omega,by omega⟩,?_⟩
  · rw [show p-1+(q+1)=p+q by omega]
    exact Rows.advanceClear early rfl (fun h => prime h.1)
  intro i j _ le
  unfold LErow at le ⊢
  omega

theorem suffixInputs (ok : Admissible p q)
    (path : run table (pair p q) m=some (pair 89 9)) (hi : 1≤i) :
    Seen p q i j ↔ Admissible i j ∧ LErow p q i j ∧ LErow i j 89 9 := by
  induction m using Nat.strong_induction_on generalizing p q i j with
  | ind m ih =>
    by_cases stop : m=0
    · subst m
      obtain ⟨rfl,rfl⟩ := injectPair (by decide : 1≤89) ok.1 (Option.some.inj path).symm
      constructor
      · rintro ⟨n,h⟩
        by_cases e : n=0
        · subst n
          obtain ⟨rfl,rfl⟩ := injectPair (by decide : 1≤89) hi (Option.some.inj h)
          exact ⟨ok,.inr ⟨rfl,le_rfl⟩,.inr ⟨rfl,le_rfl⟩⟩
        exact (miss89 i j hi ⟨n,by omega,h⟩).elim
      rintro ⟨_,a,b⟩
      unfold LErow at a b
      have ei : i=89 := by omega
      have ej : j=9 := by omega
      subst i j
      exact ⟨0,rfl⟩
    obtain ⟨a,b,t,g,st,le,next⟩ := progress ok path (by omega)
    obtain ⟨_,r⟩ := cutFirst g (by decide : 1≤89) path (by omega)
    have lt : m-t<m := by have := g.1;omega
    have between := (ih (m-t) lt st r st.1 (j:=b)).mp ⟨0,rfl⟩
    rw [seenFirst g ok.1 hi,ih (m-t) lt st r hi]
    constructor
    · rintro (⟨rfl,rfl⟩|⟨ad,l,u⟩)
      · refine ⟨ok,.inr ⟨rfl,le_rfl⟩,?_⟩
        have top := between.2.2
        unfold LErow at le top ⊢
        omega
      refine ⟨ad,?_,u⟩
      unfold LErow at le l ⊢
      omega
    rintro ⟨ad,l,u⟩
    exact (next i j ad l).imp id (fun e => ⟨ad,e,u⟩)

theorem lastInput (hi : 1≤i) (later : 13116124<t) :
    run table (blank 0) t≠some (pair i j) := by
  intro h
  rw [show t=13116124+(t-13116124) by omega,run_add,offer89,Option.bind_some] at h
  exact miss89 i j hi ⟨_,by omega,h⟩

/-- All positive standard inputs reached from blank, including the endpoints. -/
theorem blankPairs (hi : 1≤i) (hj : 1≤j) :
    (∃ t, run table (blank 0) t=some (pair i j)) ↔
    2≤j ∧ (i+j)%2=0 ∧ Rows.EarlierClear (i+j) j ∧
      (i+j<98 ∨ (i+j=98 ∧ j≤9)) := by
  have route : run table (pair 2 2) (13116124-69)=some (pair 89 9) := by
    have h := offer89
    rw [show 13116124=69+(13116124-69) by omega,run_add,boot,Option.bind_some] at h
    exact h
  have good : Admissible 2 2 := ⟨by decide,by decide,by decide,fun _ _ _ h _ => h.two_le⟩
  have rule := suffixInputs (j:=j) good route hi
  constructor
  · rintro ⟨t,h⟩
    have le : 69≤t := by
      by_contra! early
      exact firstBoot early hi hj h
    rw [show t=69+(t-69) by omega,run_add,boot,Option.bind_some] at h
    obtain ⟨⟨_,two,ev,clear⟩,_,top⟩ := rule.mp ⟨_,h⟩
    exact ⟨two,ev,clear,top⟩
  rintro ⟨two,ev,clear,top⟩
  obtain ⟨n,h⟩ := rule.mpr ⟨⟨hi,two,ev,clear⟩,by unfold LErow;omega,top⟩
  exact ⟨69+n,by rw [run_add,boot,Option.bind_some,h]⟩


theorem first98 : Rows.First 79 19 := by
  have little : ∀ j<19, Nat.Prime j → ¬Nat.Prime (98-j) := by decide +kernel
  refine ⟨by decide,by decide,?_⟩
  intro i j ip jp eq
  by_contra! h
  exact little j h jp (by rwa [show 98-j=i by omega])

theorem lost98 : Rows.First 79 19 ∧
    ∀ t, run table (blank 0) t≠some (pair 79 19) := by
  refine ⟨first98,?_⟩
  intro t h
  have := ((blankPairs (by decide : 1≤79) (by decide : 1≤19)).mp ⟨t,h⟩).2.2.2
  omega

end TM17.Long.Checked
#print axioms TM17.Long.Checked.lastInput
#print axioms TM17.Long.Checked.blankPairs
#print axioms TM17.Long.Checked.lost98
