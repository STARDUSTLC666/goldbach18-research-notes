import NextOne
/-! A necessary recurrent event of every valid search, independent
of whether a Goldbach exception exists. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace TM17.Next.Cross
open Split (mark testTime)
abbrev X := Config 17
variable {x y z : X} {i j t n m p q : ℕ}

def Seen (x y : X) := ∃ t, run machine x t=some y
def D1 (x : X) := x.1=3 ∧ x.2 0=true
def out (n : ℕ) := view (endFrame n [])
def Signal (x : X) := D1 x ∨ ∃ n, 6≤n ∧ 2∣n ∧ x=out n
def Live (x : X) := ∀ j, ∃ t, j≤t ∧ ∃ y, run machine x t=some y ∧ Signal y

theorem go {a b : Tape 17} (h : Go machine t a b) : Seen (view a) (view b) :=
  ⟨_,iterate_sound h⟩

theorem further (h : run machine x i=some y) (g : run machine y j=some z) :
    run machine x (i+j)=some z := by rw [run_add,h];exact g

theorem Seen.thenDo (h : Seen x y) (g : Seen y z) : Seen x z := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := g
  exact ⟨_,further a b⟩

theorem shift (h : Seen x y) : Live x ↔ Live y := by
  obtain ⟨i,h⟩ := h
  constructor
  · intro g j
    obtain ⟨t,le,z,r,s⟩ := g (i+j)
    obtain ⟨k,rfl⟩ : ∃ k,t=i+k := ⟨t-i,by omega⟩
    rw [run_add,h] at r
    exact ⟨k,by omega,z,r,s⟩
  intro g j
  obtain ⟨t,le,z,r,s⟩ := g j
  exact ⟨i+t,by omega,z,further h r,s⟩

theorem pad (p q : ℕ) :
    view (point p q [] (more []))=view (point p q [] []) := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    rcases j with _|_|j
    · rfl
    · rfl
    apply Bool.eq_iff_iff.mpr
    change (one (q+1) (zero 4 []))[j]?.getD false=true ↔
      (one (q+1) (zero 2 []))[j]?.getD false=true
    simp only [one,read_rep]
    simp

theorem outEven (hn : 6≤n) (he : 2∣n) : Live (out n) := by
  intro j
  have g : run machine (out n) (2*j)=some (out n) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.mul_succ]
      exact further ih (iterate_sound (tailLoop n []))
  exact ⟨_,by omega,_,g,Or.inr ⟨n,hn,he,rfl⟩⟩

theorem sawGate {a : ℕ} {l r : Bits} (pos : 0<a) (g : Seen x (view (gate n a l r))) :
    ∃ t y, run machine x t=some y ∧ D1 y := by
  obtain ⟨i,g⟩ := g
  obtain ⟨u,rfl⟩ : ∃ u,a=u+1 := ⟨a-1,by omega⟩
  exact ⟨_,_,g,rfl,rfl⟩

theorem soon (hp : 2≤p) (he : 2∣p+3) :
    ∃ t y, run machine (view (point p 3 [] [])) t=some y ∧ D1 y := by
  by_cases h : p.Prime
  · rw [←pad]
    obtain ⟨a,⟨_,_,best⟩,g⟩ := bounded 1 p (p+3) (by omega) [false] (word [])
    have pos : 0<a := by
      by_contra! bad
      exact best 2 (by omega) (by omega) he
    have f := Go.plus (doublePrime h (by decide : Nat.Prime 3) [] (more []))
      (reload p (by decide : 3≤3) [] [])
    have e : Go machine 1 (joined p 3 [] []) (post (joined p 3 [] [])) := rfl
    have tpos : 0<Split.trialCost 1 p := by
      simp only [Split.trialCost,Split.passCost];omega
    have a1 := cancel e tpos g
    exact sawGate pos (go (cancel (first _ _ _ _) (by omega) (f.plus a1)))
  have pos : 0<testTime p := by
    unfold testTime
    cases p-2 <;> simp only [Split.trialCost,Split.passCost] <;> omega
  exact sawGate (positive hp h).1
    (go (cancel (first _ _ _ _) pos (left hp 3 [false] [])))

theorem line (hn : 6≤n) (he : 2∣n) : Live (view (lane n [])) := by
  intro j
  induction j generalizing n with
  | zero =>
    obtain ⟨t,y,g,h⟩ := soon (by omega : 2≤n-3) (by omega)
    exact ⟨t,Nat.zero_le _,y,g,Or.inl h⟩
  | succ j ih =>
    by_cases yes : Has n
    · obtain ⟨t,pos,g⟩ := row hn he yes
      have path := iterate_sound (g [])
      rw [show view (lane n (more []))=view (lane n []) by exact pad _ _] at path
      obtain ⟨k,le,z,a,b⟩ := ih (n:=n+2) (by omega) (by omega)
      exact ⟨t+k,by omega,z,further path a,b⟩
    obtain ⟨t,g⟩ := failure hn yes
    exact ((shift (go (g []))).mpr (outEven hn he)) (j+1)

theorem legal (hp : 2≤p) (hq : 3≤q) (he : 2∣p+q) :
    Live (view (point p q [] [])) := by
  by_cases yes : Remaining p q
  · obtain ⟨_,_,g⟩ := complete hp hq he yes []
    rw [←pad]
    apply (shift (go (g []))).mpr
    have a := line (by omega : 6≤p+q+2) (by omega)
    unfold lane at a
    rwa [show p+q+2-3=p+q-1 by omega] at a
  obtain ⟨_,g⟩ := exhausted hp hq yes
  exact (shift (go (g []))).mpr (outEven (by omega) he)

end TM17.Next.Cross
#print axioms TM17.Next.Cross.legal
