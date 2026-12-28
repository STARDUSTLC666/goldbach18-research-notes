import LiftGap
/-! The first 119 steps determine the entire orbit of Lift17.
The witness for each defined instruction consists of a time and one
relative tape cell that distinguishes the two possible directions. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 32768
namespace TM17.Lift

def pinpoint : Fin 17 → Bool → ℕ × ℤ
  | 0, false => (0, -1)
  | 0, true => (23, -1)
  | 1, false => (18, -2)
  | 1, true => (47, 0)
  | 2, false => (12, 2)
  | 2, true => (4, -3)
  | 3, false => (2, 1)
  | 3, true => (80, -2)
  | 4, false => (19, 0)
  | 5, false => (70, 1)
  | 5, true => (69, 0)
  | 6, false => (51, 1)
  | 6, true => (20, 0)
  | 7, false => (73, 0)
  | 7, true => (21, 1)
  | 8, false => (22, 0)
  | 8, true => (66, 0)
  | 9, false => (10, 2)
  | 9, true => (6, 1)
  | 10, false => (1, 0)
  | 10, true => (58, -2)
  | 11, false => (68, 0)
  | 11, true => (67, 0)
  | 12, false => (71, 2)
  | 12, true => (118, 0)
  | 13, false => (17, 0)
  | 13, true => (59, 0)
  | 14, false => (3, -2)
  | 14, true => (8, 0)
  | 15, false => (9, 1)
  | 15, true => (33, 2)
  | 16, false => (5, 0)
  | 16, true => (16, 0)
  | _, _ => (0,0)

def post (x : Config 17) (m : Move 17) : Config 17 :=
  (m.2.2, fun i =>
    let j := i + (if m.2.1 then (1:ℤ) else -1)
    if j=0 then m.1 else x.2 j)

def find (s : Fin 17) (b : Bool) : Bool :=
  match iterate board (vacant 0) (pinpoint s b).1, act board s b with
  | some z, some m => decide ((pinpoint s b).1 < 119 ∧ z.s=s ∧ z.here=b ∧
      ∀ w : Bool, (post (view z) m).2 (pinpoint s b).2 ≠
        (post (view z) (w,!m.2.1,m.2.2)).2 (pinpoint s b).2)
  | _, _ => false

theorem complete : ∀ s b, act board s b ≠ none → find s b=true := by decide +kernel

theorem postUnique {x : Config 17} {m n : Move 17} {j : ℤ}
    (obs : ∀ w : Bool, (post x m).2 j ≠ (post x (w,!m.2.1,m.2.2)).2 j)
    (eq : post x m=post x n) : m=n := by
  obtain ⟨w,d,s⟩ := m
  obtain ⟨v,e,r⟩ := n
  have hr : s=r := congrArg Prod.fst eq
  subst r
  by_cases dir : d=e
  · subst e
    have wr := congrArg (fun y : Config 17 => y.2 (if d then -1 else 1)) eq
    have hw : w=v := by cases d <;> simpa [post] using wr
    rw [hw]
  · have h : e=(!d) := by cases d <;> cases e <;> first | rfl | contradiction
    subst e
    exact False.elim (obs v (congrArg (fun y : Config 17 => y.2 j) eq))

def agrees (M : Machine 17) :=
  ∀ i, i≤119 → run board (blank 0) i=run M (blank 0) i

variable {M : Machine 17}

theorem locked (same : agrees M) (s : Fin 17) (b : Bool) (ok : act board s b ≠ none) :
    act board s b=act M s b := by
  have f := complete s b ok
  unfold find at f
  cases g : iterate board (vacant 0) (pinpoint s b).1 with
  | none => rw [g] at f; contradiction
  | some z =>
    cases a : act board s b with
    | none => contradiction
    | some m =>
      rw [a,g] at f
      obtain ⟨bound,hs,hb,obs⟩ := of_decide_eq_true f
      have h := iterate_sound g
      rw [view_vacant] at h
      have e := same ((pinpoint s b).1+1) (by omega)
      change (run board (blank 0) (pinpoint s b).1).bind (step board)=
        (run M (blank 0) (pinpoint s b).1).bind (step M) at e
      rw [←same _ (by omega),h,Option.bind_some,Option.bind_some] at e
      change (act board z.s z.here).map (post (view z)) =
        (act M z.s z.here).map (post (view z)) at e
      rw [hs,hb,a,Option.map_some] at e
      obtain ⟨n,an,eq⟩ := Option.map_eq_some_iff.mp e.symm
      rw [an,postUnique obs eq.symm]

theorem rigid (same : agrees M) (i : ℕ) : run board (blank 0) i=run M (blank 0) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨c,g⟩ := alive i
    change (run board (blank 0) i).bind (step board)=(run M (blank 0) i).bind (step M)
    rw [←ih,g,Option.bind_some,Option.bind_some]
    have ok : act board c.1 (c.2 0)≠none := by
      intro a
      apply noHalt g
      change (act board c.1 (c.2 0)).map (post c)=none
      rw [a];rfl
    change (act board c.1 (c.2 0)).map (post c)=(act M c.1 (c.2 0)).map (post c)
    rw [locked same _ _ ok]

end TM17.Lift
#print axioms TM17.Lift.complete
#print axioms TM17.Lift.locked
#print axioms TM17.Lift.rigid
