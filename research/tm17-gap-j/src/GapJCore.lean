import GapLive
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state local
controller has J0 set to 1LD and starts in J. It performs unbounded
trial computations but does not implement the desired Goldbach search.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Gap.J
open Split (trial testTime mark)
variable {p q : ℕ}

def startSlot : Slot := some (true,false,3)
abbrev machine := table startSlot

theorem unpack (hp : 1≤p) (q : ℕ) (x r : Bits) :
    Go machine (2*(p+q)+10) (endTest p q x (false::r)) (work (p+q+1) 2 x r) := by
  let y := true::true::false::r
  have start : Go machine 5 (endTest p q x (false::r))
      (L 15 (one q (false::stack p x)) (false::y)) := by rfl
  have back := Go.sweepL (show act machine 15 true=some (true,false,15) from rfl)
    q (false::stack p x) (false::y)
  have cross : Go machine 1 (L 15 (false::stack p x) (one q (false::y)))
      (L 2 (stack p x) (false::one q (false::y))) := by rfl
  have home := Go.sweepL (show act machine 2 true=some (true,false,2) from rfl)
    (p+1) (false::x) (false::one q (false::y))
  let left := true::true::false::x
  have restart : Go machine 3 (L 2 (false::x) (one (p+1) (false::one q (false::y))))
      (R 13 left (code (p-1) q y)) := by
    obtain ⟨i,rfl⟩ : ∃ i,p=i+1 := ⟨p-1,by omega⟩
    rfl
  have finish := scan startSlot (p-1) q left y
  rw [show p-1+q+1=p+q by omega] at finish
  unfold work trial
  rw [show p+q+1-2+1=p+q by omega]
  exact (((((start.plus back).plus cross).plus home).plus restart).plus finish).time (by omega)

theorem decline (hp : 2≤p) (bad : ¬p.Prime) (x r : Bits) :
    Go machine (leftTime p) (trial (p-2) 0 x r) (trial (p-1-2) 0 x (true::r)) := by
  obtain ⟨h,g⟩ := check startSlot hp x r
  have pos : 1≤mark p := Nat.one_le_iff_ne_zero.mpr (fun e => bad (h.zero.mp e))
  have lt := h.proper
  have ret := retreat startSlot pos lt x r
  have eq : R (1:Fin 17) (zero (p-2) (true::true::false::x)) (false::true::r)=
      trial (p-1-2) 0 x (true::r) := by
    unfold trial
    rw [show p-1-2+1=p-2 by omega];rfl
  rw [eq] at ret
  exact g.plus ret

theorem bumpAny (hp : p.Prime) (x r : Bits) :
    Go machine (bumpTime p+2) (work p 1 x (false::false::false::r)) (work (p+2) 2 x r) := by
  have start := primeTest startSlot hp x (true::false::false::false::false::r)
  have bridge : Go machine 8 (R 3 (false::one p (false::x))
      (false::true::false::false::false::false::r)) (endTest p 1 x (false::r)) := by rfl
  exact ((start.plus bridge).plus (unpack hp.pos 1 x r)).time (by unfold bumpTime;omega)

theorem feed (hp : p.Prime) (hq : 2≤q) (x r : Bits) :
    Go machine (testTime p+(q+4)) (work p q x (false::r))
      (trial (q-2) 0 (stack p x) r) := by
  have start := primeTest startSlot hp x (code q 0 r)
  exact start.plus (lead startSlot hq 0 (one p (false::x)) r)

theorem joinAny (hp : p.Prime) (hq : q.Prime) (x r : Bits) :
    Go machine (joinTime p q+2) (work p q x (false::false::false::r)) (work (p+q+1) 2 x r) := by
  have first := feed hp hq.two_le x (false::false::r)
  have second := primeTest startSlot hq (stack p x) (false::false::r)
  have bridge : Go machine 3 (R 3 (false::one q (false::stack p x)) (false::false::false::r))
      (endTest p q x (false::r)) := by rfl
  exact (((first.plus second).plus bridge).plus (unpack hp.pos q x r)).time (by unfold joinTime bothTime;omega)

theorem push (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (x r : Bits) :
    Go machine (rightTime p q) (work p q x (false::false::r)) (work (q-1) 1 (stack p x) r) := by
  exact ((feed hp hq x (false::r)).plus
    (decline hq bad (stack p x) (false::r))).time (by unfold rightTime bothTime leftTime;omega)

def entry (p q : ℕ) (x : Bits) := view (work p q x [])

theorem padded (p q : ℕ) (x : Bits) :
    view (work p q x [false,false,false])=entry p q x := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      change (rep true q (zero 4 []))[j]?.getD false=(rep true q (zero 1 []))[j]?.getD false
      apply Bool.eq_iff_iff.mpr
      have a : ∀ k, (zero 4 [])[k]?.getD false=false := allZero_zero 4 allZero_nil
      have b : ∀ k, (zero 1 [])[k]?.getD false=false := allZero_zero 1 allZero_nil
      simp only [read_rep,a,b]

theorem boot : run machine (blank 9) 88=some (entry 5 2 []) := by
  have start : Go machine 88 (R 9 (zero 3 []) (zero 8 [])) (work 5 2 [] []) := by rfl
  have eq : view (R (9:Fin 17) (zero 3 []) (zero 8 []))=blank 9 := by
    refine Prod.ext rfl ?_
    funext i
    cases i with
    | negSucc j => exact allZero_zero 3 allZero_nil j
    | ofNat j =>
      cases j with
      | zero => rfl
      | succ j => exact allZero_zero 7 allZero_nil j
  have a := iterate_sound start
  rw [eq] at a
  exact a

theorem leftStep (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (x : Bits) :
    run machine (entry p q x) (leftTime p)=some (entry (p-1) (q+1) x) :=
  iterate_sound (decline hp bad x (one q [false]))

theorem rightStep (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (x : Bits) :
    run machine (entry p q x) (rightTime p q)=some (entry (q-1) 1 (stack p x)) := by
  have g := iterate_sound (push hp hq bad x [])
  rw [padding] at g
  exact g

theorem mergeStep (hp : p.Prime) (hq : q.Prime) (x : Bits) :
    run machine (entry p q x) (joinTime p q+2)=some (entry (p+q+1) 2 x) := by
  have g := iterate_sound (joinAny hp hq x [])
  rw [padded] at g
  exact g

theorem bumpStep (hp : p.Prime) (x : Bits) :
    run machine (entry p 1 x) (bumpTime p+2)=some (entry (p+2) 2 x) := by
  have g := iterate_sound (bumpAny hp x [])
  rw [padded] at g
  exact g

end TM17.Gap.J
#print axioms TM17.Gap.J.boot
#print axioms TM17.Gap.J.leftStep
#print axioms TM17.Gap.J.rightStep
#print axioms TM17.Gap.J.mergeStep
#print axioms TM17.Gap.J.bumpStep
