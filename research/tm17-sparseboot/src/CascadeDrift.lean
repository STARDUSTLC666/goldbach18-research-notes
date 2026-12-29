import CascadeDown
/-! With no extra right suffix, a right-composite argument ultimately
sends the head to the right forever in B or E. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Cascade
open Split (testTime mark)

def Escapes (x : Tape 17) : Prop :=
  ∃ (s : Fin 17) (l : Bits), (s=1 ∨ s=4) ∧ Run board x (R s l [])

variable {x y : Tape 17} {t n p q : ℕ}

theorem Escapes.before (ex : Escapes y) (g : Go board t x y) : Escapes x := by
  obtain ⟨s,l,h,r⟩ := ex
  exact ⟨s,l,h,(Run.ofGo g).trans r⟩

theorem escapeB (p k : ℕ) (l : Bits) : Escapes (gate p 0 l (zero k [])) := by
  let a := false::true::false::true::zero (p+1) (true::l)
  have h : Go board 6 (gate p 0 l (zero k [])) (R 1 a (zero (k-3) [])) := by
    match k with
    | 0 | 1 | 2 | _+3 => rfl
  have g := Go.sweepR (show act board 1 false=some (false,true,1) from rfl)
    (k-3) a []
  exact ⟨1,_,.inl rfl,Run.ofGo (h.plus g)⟩

theorem empty {n : ℕ} (hn : 3≤n) (k : ℕ) (l : Bits) :
    Escapes (focus n l (zero k [])) := by
  by_cases prime : n.Prime
  · have g := complete prime.two_le l (zero k [])
    rw [(test prime.two_le [] []).1.zero.mpr prime] at g
    exact (escapeB n k l).before g
  have ne : n≠3 := by intro h;rw [h] at prime;exact prime (by decide)
  exact (empty (by omega : 3≤n-1) (k+1) l).before (lower hn prime l _)
termination_by n

theorem loneTrial (hq : 2≤q) (l : Bits) :
    Escapes (trial (q-2) 0 l []) := by
  by_cases prime : q.Prime
  · obtain ⟨m,g⟩ := test hq l []
    rw [m.zero.mpr prime] at g
    exact (escapeB q 0 l).before g
  have b : 4≤q := by
    by_contra! small
    have h : q=2 ∨ q=3 := by omega
    rcases h with h|h <;> rw [h] at prime <;> exact prime (by decide)
  unfold trial
  rw [show q-2+1=q-1 by omega]
  exact (empty (by omega : 3≤q-1) 1 l).before (lower (by omega) prime l [])

theorem singlePrime (n k : ℕ) (l : Bits) :
    Escapes (gate n 0 l (zero (k+1) [true])) := by
  let y := zero (n+1) (true::l)
  match k with
  | 0 =>
    refine ⟨1,false::true::true::false::true::y,.inl rfl,7,?_⟩
    rfl
  | 1 =>
    refine ⟨4,zero 4 (true::y),.inr rfl,13,?_⟩
    rfl
  | e+2 =>
    let a := true::false::true::y
    have g : Go board 6 (gate n 0 l (zero (e+2+1) [true]))
        (R 1 (false::a) (zero e [true])) := rfl
    have sweep := Go.sweepR (show act board 1 false=some (false,true,1) from rfl)
      e (false::a) [true]
    rw [rep_push] at sweep
    exact (loneTrial (by omega : 2≤e+2) y).before (g.plus sweep)

theorem single {n : ℕ} (hn : 3≤n) (k : ℕ) (l : Bits) :
    Escapes (focus n l (zero (k+1) [true])) := by
  by_cases prime : n.Prime
  · have g := complete prime.two_le l (zero (k+1) [true])
    rw [(test prime.two_le [] []).1.zero.mpr prime] at g
    exact (singlePrime n k l).before g
  have ne : n≠3 := by intro h;rw [h] at prime;exact prime (by decide)
  exact (single (by omega : 3≤n-1) (k+1) l).before (lower hn prime l _)
termination_by n

theorem rightEscape (hp : p.Prime) (hq : 3≤q) (bad : ¬q.Prime) (l : Bits) :
    Escapes (pair p q l []) := by
  have ne : q≠3 := by intro h;rw [h] at bad;exact bad (by decide)
  exact (single (by omega : 3≤q-1) 0 (zero (p+1) (true::l))).before
    (rightComposite hp hq bad l [])

def Drift (c : Config 17) : Prop :=
  ∃ t s l, (s=1 ∨ s=4) ∧ ∀ i,
    run board c (t+i)=some (view (R s (zero i l) []))

theorem escapeDrift (h : Escapes x) : Drift (view x) := by
  obtain ⟨s,l,hs,t,g⟩ := h
  refine ⟨t,s,l,hs,fun i => ?_⟩
  have h' : Go board i (R s l []) (R s (zero i l) []) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      refine ih.plus (show Go board 1 _ _ from ?_)
      rcases hs with rfl|rfl <;> rfl
  exact iterate_sound (g.plus h')

end TM17.Cascade
#print axioms TM17.Cascade.single
#print axioms TM17.Cascade.rightEscape
#print axioms TM17.Cascade.escapeDrift
