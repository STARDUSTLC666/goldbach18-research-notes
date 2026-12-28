import GapSkip
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state local
controller uses a split right word and leaves J0 free. It is a partial
construction. No self-start or correct merge is claimed.
-/
/-!
# Exterior preservation and a closed family of trial entries

A right rejection grows the *left* stack of words. That stack never has
to be consumed for a later complete trial or reset. Consequently the
controller cannot reach its unit halt from any entry with p≥2 and q≥1.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Gap
open Split (trial testTime mark)
open Long (gate)
variable {p q : ℕ}

def work (p q : ℕ) (x y : Bits) := trial (p-2) 0 x (one q (false::y))
def stack (p : ℕ) (x : Bits) := one (p+1) (false::x)

def endTest (p q : ℕ) (x r : Bits) : Tape 17 :=
  R 9 (false::one (q+1) (false::stack p x)) (false::r)

theorem unpack (hp : 1≤p) (q : ℕ) (x r : Bits) :
    Go program (2*(p+q)+8) (endTest p q x r) (work (p+q+1) 1 x r) := by
  let y := true::false::r
  have start : Go program 3 (endTest p q x r)
      (L 15 (one q (false::stack p x)) (false::y)) := by rfl
  have back := Go.sweepL (show act program 15 true=some (true,false,15) from rfl)
    q (false::stack p x) (false::y)
  have cross : Go program 1 (L 15 (false::stack p x) (one q (false::y)))
      (L 2 (stack p x) (false::one q (false::y))) := by rfl
  have home := Go.sweepL (show act program 2 true=some (true,false,2) from rfl)
    (p+1) (false::x) (false::one q (false::y))
  let left := true::true::false::x
  have restart : Go program 3 (L 2 (false::x) (one (p+1) (false::one q (false::y))))
      (R 13 left (code (p-1) q y)) := by
    obtain ⟨i,rfl⟩ : ∃ i,p=i+1 := ⟨p-1,by omega⟩
    rfl
  have finish := scan resetSlot (p-1) q left y
  rw [show p-1+q+1=p+q by omega] at finish
  unfold work trial
  rw [show p+q+1-2+1=p+q by omega]
  exact (((((start.plus back).plus cross).plus home).plus restart).plus finish).time (by omega)

theorem decline (hp : 2≤p) (bad : ¬p.Prime) (x r : Bits) :
    Go program (leftTime p) (trial (p-2) 0 x r) (trial (p-1-2) 0 x (true::r)) := by
  obtain ⟨h,g⟩ := check resetSlot hp x r
  have pos : 1≤mark p := Nat.one_le_iff_ne_zero.mpr (fun e => bad (h.zero.mp e))
  have lt := h.proper
  have ret := retreat resetSlot pos lt x r
  have eq : R (1:Fin 17) (zero (p-2) (true::true::false::x)) (false::true::r)=
      trial (p-1-2) 0 x (true::r) := by
    unfold trial
    rw [show p-1-2+1=p-2 by omega];rfl
  rw [eq] at ret
  exact g.plus ret

theorem bumpAny (hp : p.Prime) (x r : Bits) :
    Go program (bumpTime p) (work p 1 x (false::false::r)) (work (p+2) 1 x r) := by
  have start := primeTest resetSlot hp x (true::false::false::false::r)
  have bridge : Go program 8 (R 3 (false::one p (false::x))
      (false::true::false::false::false::r)) (endTest p 1 x r) := by rfl
  exact (start.plus bridge).plus (unpack hp.pos 1 x r)

theorem feed (hp : p.Prime) (hq : 2≤q) (x r : Bits) :
    Go program (testTime p+(q+4)) (work p q x (false::r))
      (trial (q-2) 0 (stack p x) r) := by
  have start := primeTest resetSlot hp x (code q 0 r)
  exact start.plus (lead resetSlot hq 0 (one p (false::x)) r)

theorem joinAny (hp : p.Prime) (hq : q.Prime) (x r : Bits) :
    Go program (joinTime p q) (work p q x (false::false::r)) (work (p+q+1) 1 x r) := by
  have first := feed hp hq.two_le x (false::r)
  have second := primeTest resetSlot hq (stack p x) (false::r)
  have bridge : Go program 3 (R 3 (false::one q (false::stack p x)) (false::false::r))
      (endTest p q x r) := by rfl
  exact (((first.plus second).plus bridge).plus (unpack hp.pos q x r))

theorem push (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (x r : Bits) :
    Go program (rightTime p q) (work p q x (false::false::r)) (work (q-1) 1 (stack p x) r) := by
  exact ((feed hp hq x (false::r)).plus
    (decline hq bad (stack p x) (false::r))).time (by unfold rightTime bothTime leftTime;omega)

end TM17.Gap
#print axioms TM17.Gap.decline
#print axioms TM17.Gap.bumpAny
#print axioms TM17.Gap.joinAny
#print axioms TM17.Gap.push
