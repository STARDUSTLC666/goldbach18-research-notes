import Probes
import Prune
/-! Supply actual negative examples for probes far to the left. A
successful search gives two Q0 visits and one Q1 visit with known bits. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM16.Bridge
open ZeroStart S

theorem prior {z : Zipper S} (path : Path observe blank (view z))
    (ok : alarm z=false) : before z := by
  obtain ⟨t,h⟩ := path
  obtain ⟨run,nop⟩ := (agrees t _).mp h
  refine ⟨t,run,?_⟩
  intro j a
  rcases a.eq_or_lt with rfl|u
  · rintro ⟨x,e,v⟩
    rw [run] at e
    have h1 := (signalView z).mp ((Option.some.inj e).symm ▸ v)
    rw [ok] at h1
    contradiction
  exact nop j u

theorem certifiedRow (n : ℕ) (lo : 8 ≤ n) (hi : n ≤ 892) (ev : Even n) :
    Path observe blank (row n) ∧ HasPair n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have yesPair : HasPair n := by
      by_contra h
      have u := large (n:=n) ⟨by omega,ev,fun p q a b e => h ⟨p,q,a,b,e⟩⟩
      omega
    refine ⟨?_,yesPair⟩
    by_cases a : n=8
    · subst n
      exact ⟨_,openRow⟩
    obtain ⟨k,eq⟩ := ev
    have prev : Even (n-2) := ⟨k-1,by omega⟩
    obtain ⟨past,good⟩ := ih (n-2) (by omega) (by omega) (by omega) prev
    rcases visit _ (by omega) prev with ⟨h,_⟩|⟨_,go⟩
    · exact (h good).elim
    rw [show n-2+2=n by omega] at go
    exact past.trans go

theorem reachedYes (n : ℕ) (lo : 8 ≤ n) (hi : n ≤ 892) (ev : Even n) :
    ∃ p q, 3≤p ∧ 3≤q ∧ p%2=1 ∧ q%2=1 ∧ p.Prime ∧ p+q=n ∧
      Path observe blank (view (yes p q [] [false,false])) := by
  obtain ⟨past,pair⟩ := certifiedRow n lo hi ev
  rcases sweep n (n-4) 4 [] [false,false] (by omega) (by omega) (by omega) with
      ⟨h,_⟩|⟨p,q,_,_,hp,hq,eq,go⟩
  · exact (h ((covers n lo ev).mp pair)).elim
  obtain ⟨u,v,a,b⟩ := thirds (by omega : 6≤n) ev hp hq eq
  rw [←padRow n] at past
  exact ⟨p,q,u,v,a,b,hp,eq,past.trans (liftPath go)⟩

def side (p k : ℕ) := pad true k (false::block (p-1) [false])
def phase4 (p q : ℕ) : Zipper S := ⟨Q,false::side p (q-1),[false,true,true,false]⟩
def phase8 (p q : ℕ) : Zipper S := ⟨Q,side p (q-2),[false,true,false,true,true,false]⟩

theorem twoStages (p q : ℕ) (lo : 3 ≤ q)
    (h : Path observe blank (view (yes p q [] [false,false]))) :
    before (phase4 p q) ∧ before (phase8 p q) := by
  have go : Path watch (yes p q [] [false,false]) (phase4 p q) := ⟨4,rfl⟩
  have more : Path watch (phase4 p q) (phase8 p q) := by
    unfold phase4 side
    rw [show q-1=q-2+1 by omega,pad_s]
    exact ⟨4,rfl⟩
  have visit4 := h.trans (liftPath go)
  exact ⟨prior visit4 rfl,prior (visit4.trans (liftPath more)) rfl⟩

theorem sideMark (p k d : ℕ) (far : 3 ≤ d) (miss : d ≠ k+1) (hi : d ≤ k+p) :
    (side p k).getD (d-1) false=true := by
  unfold side block pad
  simp only [List.getD, List.getElem?_append, List.length_replicate]
  split
  · rename_i e
    rw [List.getElem?_replicate_of_lt e]
    rfl
  · rw [show d-1-k=d-2-k+1 by omega,List.getElem?_cons_succ,List.getElem?_append]
    rw [ite_eq_left (by simp;omega),List.getElem?_replicate_of_lt (by omega)]
    rfl

theorem twoSamples (d : ℕ) (far : 4≤d) (hi : d≤866) :
    ∃ p q, before (phase4 p q) ∧ before (phase8 p q) ∧
      (side p (q-1)).getD (d-2) false=true ∧ (side p (q-2)).getD (d-1) false=true := by
  let n := if d%2=0 then d+26 else d+9
  have m : (d%2=0 ∧ n=d+26) ∨ (d%2=1 ∧ n=d+9) := by
    unfold n
    split <;> omega
  have ev : Even n := ⟨n/2,by omega⟩
  obtain ⟨p,q,_,b,_,odd,hp,eq,go⟩ := reachedYes n (by omega) (by omega) ev
  have np : p ≠ 9 := by rintro rfl; exact (by decide : ¬Nat.Prime 9) hp
  have nt : p ≠ 25 := by rintro rfl; exact (by decide : ¬Nat.Prime 25) hp
  have nf : p ≠ 27 := by rintro rfl; exact (by decide : ¬Nat.Prime 27) hp
  have u := twoStages p q b go
  exact ⟨p,q,u.1,u.2,sideMark p (q-1) (d-1) (by omega) (by omega) (by omega),
    sideMark _ _ _ (by omega) (by omega) (by omega)⟩

def lastStrip : Zipper S := strip 889 [] (block 2 [])

theorem cleanStrip : before lastStrip := by
  obtain ⟨p,q,hp,hq,odd,_,_,eq,go⟩ := reachedYes 892 (by decide) (by decide) ⟨446,rfl⟩
  have aux := auxiliary p q [] [] hp hq odd (by rw [eq]; exact ⟨446,rfl⟩)
  rw [eq] at aux
  exact prior (go.trans (liftPath (aux.trans (gather 888 [] (block 2 []))))) rfl

theorem lastBits (j : ℤ) : (view lastStrip).2 j=true ↔ -889 ≤ j ∧ j ≤ 3 := by
  cases j with
  | negSucc i =>
    change (pad true 889 [false,false,false,false]).getD i false=true ↔ _
    rw [stripCells]
    omega
  | ofNat i =>
    change (pad true 4 (pad false 1 [])).getD i false=true ↔ _
    rw [readPad,show Int.ofNat i=(i:ℤ) from rfl]
    omega

end TM16.Bridge
#print axioms TM16.Bridge.certifiedRow
#print axioms TM16.Bridge.twoStages
#print axioms TM16.Bridge.twoSamples
#print axioms TM16.Bridge.cleanStrip
