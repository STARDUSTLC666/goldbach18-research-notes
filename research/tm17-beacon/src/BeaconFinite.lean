import BeaconLine
/-! Finite truncations, with the last reset adapted from CascadeDrift. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Beacon
open Split (mark testTime)
variable {p q n k t : ℕ} {x y : Tape 17}

def Drifts (x : Tape 17) : Prop := ∃ l, Run machine x (R 1 l [])

theorem Drifts.earlier (d : Drifts y) (g : Go machine t x y) : Drifts x := by
  obtain ⟨l,u⟩ := d
  exact ⟨l,(Run.ofGo g).trans u⟩

theorem emptyRight (p k : ℕ) (l : Bits) : Drifts (gate p 0 l (zero k [])) := by
  let a := false::true::false::true::zero (p+1) (true::l)
  have h : Go machine 6 (gate p 0 l (zero k [])) (R 1 a (zero (k-3) [])) := by
    match k with
    | 0 | 1 | 2 | _+3 => rfl
  have g := Go.sweepR (show act machine 1 false=some (false,true,1) from rfl)
    (k-3) a []
  exact ⟨_,Run.ofGo (h.plus g)⟩

theorem lastTrial {p : ℕ} (hp : 3≤p) (k : ℕ) (l : Bits) :
    Drifts (focus p l (zero (k+1) [])) := by
  have h := (test (by omega : 2≤p) l (zero (k+1) [])).2
  unfold trial at h
  rw [show p-2+1=p-1 by omega] at h
  by_cases prime : p.Prime
  · rw [(test prime.two_le [] []).1.zero.mpr prime] at h
    exact (emptyRight p (k+1) l).earlier h
  have ne : p≠3 := fun e => prime (by rw [e];decide)
  have toMark := h.plus (advance (by omega : 2≤p) prime _ _)
  have drop := (toMark.plus (oneMark p l (zero k []))).plus (reset hp _ _)
  exact (lastTrial (by omega : 3≤p-1) (k+1) l).earlier drop
termination_by p

theorem lastSuccess (hp : p.Prime) (hq : q.Prime) (he : 2 ∣ p+q) (l : Bits) :
    Drifts (point p q l []) := by
  obtain ⟨x,⟨_,bd,maximal⟩,g⟩ :=
    bounded q p (p+q+2) (by omega) (true::l) [false]
  have ge := hq.two_le
  have pos : 0<x := by
    by_contra! h
    exact maximal 2 (by omega) (by omega) (by omega)
  have a := ((doublePrime hp hq l []).plus (reload p q l [])).plus g
  have b := a.plus (seek pos (by omega) _ _)
  have c := (b.plus (oneMark (p+q+2) (true::l) [])).plus (reset (by omega : 3≤p+q+2) _ _)
  exact (lastTrial (by omega : 3≤p+q+2-1) 1 (true::l)).earlier c


theorem lastLine {p q : ℕ} (hp : 2≤p) (hq : 2≤q) (he : 2 ∣ p+q)
    (yes : Remaining p q) (l : Bits) : Drifts (point p q l []) := by
  by_cases ok : p.Prime ∧ q.Prime
  · exact lastSuccess ok.1 ok.2 he l
  have large : 3≤p := by
    by_contra! small
    obtain ⟨a,b,ha,hb,e,le⟩ := yes
    have := ha.two_le
    exact ok ⟨(show a=p by omega) ▸ ha,(show b=q by omega) ▸ hb⟩
  obtain ⟨i,_,first⟩ := decline large hq ok l
  exact (lastLine (by omega : 2≤p-1) (by omega : 2≤q+1)
    (by omega) ((remove hp ok).mp yes) l).earlier (first [])
termination_by p


theorem clearTail (hn : 6≤n) (he : 2 ∣ n) (yes : ∀ i≤k, Has (n+4*i)) :
    Drifts (entry n (fuel k [])) := by
  obtain ⟨t,_,path⟩ := rows hn he (k:=k) (fun i h => yes i h.le)
  have rem := (start (n:=n+4*k) (by omega)).mpr (yes k le_rfl)
  exact (lastLine (by omega : 2≤n+4*k-3) (by decide : 2≤3) (by omega) rem []).earlier (path [])

theorem Drifts.noStop (d : Drifts x) (t : ℕ) : ¬HaltAt (view x) t := by
  rintro ⟨y,atY,none⟩
  obtain ⟨l,j,reach⟩ := d
  have onward (u : ℕ) (a : Bits) :
      ∃ z, run machine (view (R 1 a [])) u=some z := by
    induction u generalizing a with
    | zero => exact ⟨_,rfl⟩
    | succ u ih =>
      obtain ⟨z,h⟩ := ih (false::a)
      refine ⟨z,?_⟩
      have f : Go machine 1 (R 1 a []) (R 1 (false::a) []) := rfl
      rw [Nat.add_comm,run_add,iterate_sound f]
      exact h
  obtain ⟨z,runZ⟩ := onward (t+1) l
  have yes : run machine (view x) (j+(t+1))=some z := by
    rw [run_add,iterate_sound reach]
    exact runZ
  have dead : run machine (view x) (t+1)=Option.none := by
    change (run machine (view x) t).bind _=_
    rw [atY,Option.bind_some,none]
  rw [Nat.add_comm,run_add,dead] at yes
  contradiction

/-- The finite tape with k copies of 0011 tests exactly k+1 rows. -/
theorem finiteIff (hn : 6≤n) (he : 2∣n) (k : ℕ) :
    (∃ t, HaltAt (view (entry n (fuel k []))) t) ↔ ∃ i≤k, ¬Has (n+4*i) := by
  constructor
  · rintro ⟨t,g⟩
    by_contra! good
    exact (clearTail hn he good).noStop t g
  rintro ⟨i,le,bad⟩
  obtain ⟨t,h⟩ := unsafeRows hn he bad
  have concat (j d : ℕ) : fuel (j+d) []=fuel j (fuel d []) := by
    induction j with
    | zero => rw [Nat.zero_add]; rfl
    | succ j ih => rw [Nat.succ_add,fuel,ih];rfl
  refine ⟨t,?_⟩
  rw [show k=i+(k-i) by omega,concat]
  exact h _

end TM17.Beacon
#print axioms TM17.Beacon.clearTail
#print axioms TM17.Beacon.finiteIff
