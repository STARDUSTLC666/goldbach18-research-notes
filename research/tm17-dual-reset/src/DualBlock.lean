import DualHalt
import Bound17
/-! No entry into any later even row, including a hypothetical failed row. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace TM17.Dual.Reset

theorem afterStop {M : Machine 17} {x : Config 17} {i j : ℕ}
    (h : Rows.HaltAt M x i) (e : i<j) : run M x j=none := by
  obtain ⟨c,f,g⟩ := h
  rw [show j=i+(1+(j-i-1)) by omega,run_add,f]
  change run M c (1+(j-i-1))=none
  rw [run_add]
  change (step M c).bind _=none
  rw [g]
  rfl

theorem earliestTwelve : Rows.First 7 5 := by
  refine ⟨by decide,by decide,?_⟩
  intro a b pa pb e
  have := pb.two_le
  by_contra! small
  have bad : a=10 ∨ a=9 ∨ b=4 := by omega
  rcases bad with rfl|rfl|rfl
  · exact (by decide : ¬Nat.Prime 10) pa
  · exact (by decide : ¬Nat.Prime 9) pa
  · exact (by decide : ¬Nat.Prime 4) pb

theorem earliestFourteen : Rows.First 11 3 := by
  refine ⟨by decide,by decide,?_⟩
  intro a b pa pb eq
  have := pb.two_le
  by_contra! sm
  have e : a=12 := by omega
  exact (by decide : ¬Nat.Prime 12) (e ▸ pa)

variable {o : Hole} {v : Option ℕ}

theorem zeroAtStop (h : Answer o v) {t : ℕ} {c : Config 17}
    (e : run (table o) (signal 7 5) t=some c) (d : step (table o) c=none) :
    c.2 100=false := by
  have a : Rows.HaltAt (table o) (signal 7 5) t := ⟨c,e,d⟩
  cases v with
  | none =>
    obtain ⟨_,g,_⟩ := h (t+1)
    rw [afterStop a (show t<t+1 by omega)] at g
    contradiction
  | some n =>
    obtain ⟨y,p,_,z,f⟩ := h
    have b : Rows.HaltAt (table o) (signal 7 5) n := ⟨y,p.dest,z⟩
    rcases lt_trichotomy n t with lt|eq|gt
    · rw [afterStop b lt] at e
      contradiction
    · rw [←eq,p.dest] at e
      cases e
      exact f
    · have g := p.dest
      rw [afterStop a gt] at g
      contradiction

theorem smallRows (n : ℕ) (lo : 14≤n) (hi : n<99) (ev : n%2=0) : Rows.Has n := by
  have all : ∀ i : Fin 43, ∃ j : Fin 21, j.val ≤ 2*i.val+14 ∧
      j.val.Prime ∧ (2*i.val+14-j.val).Prime := by decide +kernel
  have f := all ⟨(n-14)/2,by omega⟩
  change ∃ j : Fin 21, j.val ≤ 2*((n-14)/2)+14 ∧
      j.val.Prime ∧ (2*((n-14)/2)+14-j.val).Prime at f
  rw [show 2*((n-14)/2)+14=n by omega] at f
  obtain ⟨j,r,p,q⟩ := f
  exact ⟨_,_,p,q,by omega⟩

theorem bigFirst {a b : ℕ} (win : Rows.First a b) (large : 14≤a+b) : 8≤a := by
  have := win.ordered
  by_contra! k
  have l := win.2.2 11 3 (by decide) (by decide) (by omega)
  omega

theorem blockLater (h : Answer o v) {s : ℕ} (lo : 14≤s) (ev : s%2=0)
    {y : Config 17} (entry : Rows.Row pair' s y) :
    ¬reaches (table o) (signal 7 5) y := by
  obtain ⟨p,q,hp,hq,rfl,pre,rfl⟩ := entry
  rintro ⟨t,_,path⟩
  have combine (c : Config 17) (g : run (table o) (pair' p q) (lineTime p q)=some c) :
      run (table o) (signal 7 5) (t+lineTime p q)=some c := by
    rw [run_add,path]
    exact g
  rcases lineAlternative o hp hq with ⟨a,b,⟨⟨pa,pb,e,_⟩,least⟩,sig⟩|⟨absent,fail⟩
  · have first : Rows.First a b := by
      refine ⟨pa,pb,?_⟩
      intro i j pi pj sum
      have eq := sum.trans e
      exact least i j ⟨pi,pj,eq,pre i j pi pj eq⟩
    have c := Result.clearAll h.forget (combine _ sig.path)
    exact c a b (bigFirst first (by omega)) pb.two_le rfl
  · have zero := zeroAtStop h (combine _ fail.path) fail.stop
    have hi : p+q<99 := by
      by_contra! high
      have on : (terminal (p+q)).2 100=true := by apply decide_eq_true;omega
      exact Bool.false_ne_true (zero.symm.trans on)
    obtain ⟨i,j,pi,pj,eq⟩ := smallRows _ lo hi ev
    exact absent ⟨i,j,pi,pj,eq,pre i j pi pj eq⟩

end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.zeroAtStop
#print axioms TM17.Dual.Reset.smallRows
#print axioms TM17.Dual.Reset.blockLater
