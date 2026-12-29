import Sound98
/-! The three exceptional tables really preserve the eleven returns,
with equality of the whole infinite tape and the given exact times. -/
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
namespace TM17.Gate98

def equalBits (l r : Bits) : Bool :=
  l.length ≤ 24 && r.length ≤ 24 &&
    (List.range 24).all (fun j => l[j]?.getD false == r[j]?.getD false)

theorem allBits {l r : Bits} (h : equalBits l r = true) (j : ℕ) :
    l[j]?.getD false = r[j]?.getD false := by
  simp only [equalBits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    beq_iff_eq] at h
  by_cases a : j < 24
  · exact h.2 j a
  · rw [List.getElem?_eq_none (by omega : l.length ≤ j),
        List.getElem?_eq_none (by omega : r.length ≤ j)]

def equalTapes (x y : Tape 16) :=
  x.s == y.s && x.here == y.here && equalBits x.left y.left && equalBits x.right y.right

theorem allTape {x y : Tape 16} (h : equalTapes x y = true) : view x = view y := by
  simp only [equalTapes,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨s,b⟩,l⟩,r⟩ := h
  refine Prod.ext s (funext fun i => ?_)
  cases i with
  | negSucc j => exact allBits l j
  | ofNat j =>
    cases j with
    | zero => exact b
    | succ j => exact allBits r j

def exactTest (g : Fin 3) (j : ℕ) :=
  let u := test j
  match iterate (special g) u.1 u.2.2 with
  | none => false
  | some x => equalTapes x u.2.1

theorem real : ∀ g : Fin 3, ∀ j : Fin 11, exactTest g j.val = true := by decide +kernel

theorem complete (g : Fin 3) : Fits (special g) := by
  intro j
  have r : exactTest g j = true := by
    by_cases lt : j < 11
    · exact real g ⟨j,lt⟩
    have e : test j = test 10 := by
      obtain ⟨u,rfl⟩ : ∃ u, j=u+11 := ⟨j-11,by omega⟩
      rfl
    unfold exactTest
    rw [e]
    exact real g 10
  refine ⟨_, le_rfl, ?_⟩
  unfold exactTest at r
  dsimp only at r
  cases e : iterate (special g) (test j).1 (test j).2.2 with
  | none => rw [e] at r; contradiction
  | some y =>
    rw [e] at r
    have eq := allTape (x:=y) (y:=(test j).2.1) r
    rw [←eq]
    exact iterate_sound e
end TM17.Gate98
#print axioms TM17.Gate98.complete
