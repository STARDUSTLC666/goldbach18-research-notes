import RelayCycle
/-! Every transition of Relay is determined by the first 4142
steps of the prescribed run from (3,3), even if only head-relative
configurations, without absolute head coordinates, are observed. -/
set_option autoImplicit false
set_option maxHeartbeats 19000000
set_option maxRecDepth 32000
namespace TM17.Relay.Rigid

def seed := pair 3 3 [] []

def sample : Fin 17 → Bool → ℕ × ℤ
  | 0 => fun b => if b then (20, 0) else (19, 0)
  | 1 => fun b => if b then (11, -2) else (13, 0)
  | 2 => fun b => if b then (109, 3) else (113, 2)
  | 3 => fun b => if b then (108, -3) else (6, 0)
  | 4 => fun b => if b then (114, 0) else (4141, -2)
  | 5 => fun b => if b then (9, -2) else (99, -2)
  | 6 => fun b => if b then (16, 0) else (15, -2)
  | 7 => fun b => if b then (17, 0) else (36, 2)
  | 8 => fun b => if b then (27, 2) else (18, 6)
  | 9 => fun b => if b then (88, 0) else (5, 2)
  | 10 => fun b => if b then (42, 0) else (21, -2)
  | 11 => fun b => if b then (8, 2) else (28, 2)
  | 12 => fun b => if b then (10, 2) else (14, 2)
  | 13 => fun b => if b then (22, 0) else (148, 0)
  | 14 => fun b => if b then (83, 2) else (82, 2)
  | 15 => fun b => if b then (0, 0) else (4, 0)
  | _ => fun b => if b then (7, 0) else (81, -2)

def recorded (s : Fin 17) (b : Bool) : Bool :=
  let a := sample s b
  match iterate table seed a.1 with
  | none => false
  | some x => decide (a.1≤4141 ∧ x.s=s ∧ x.here=b ∧ a.2+1≠0 ∧ a.2+(-1)≠0 ∧
      (view x).2 (a.2+1)≠(view x).2 (a.2+(-1)))

theorem observations : ∀ s b, recorded s b=true := by decide +kernel

def update (c : Config 17) (m : Move 17) : Config 17 :=
  (m.2.2,fun i : ℤ => let j := i+(if m.2.1 then 1 else -1)
                       if j=0 then m.1 else c.2 j)

theorem visible {c : Config 17} {u v : Move 17} {j : ℤ}
    (a : j+1≠0) (b : j+(-1)≠0) (ne : c.2 (j+1)≠c.2 (j+(-1)))
    (h : update c u=update c v) : u=v := by
  obtain ⟨i,d,s⟩ := u
  obtain ⟨k,e,t⟩ := v
  have st : s=t := congrArg Prod.fst h
  subst t
  have eq (r : ℤ) := congrArg (fun x : Config 17 => x.2 r) h
  have dir : d=e := by
    have y := eq j
    cases d <;> cases e <;> simp [update,a,b] at y ⊢
    · exact ne y.symm
    · exact ne y
  subst e
  have value : i=k := by
    cases d
    · exact eq 1
    · exact eq (-1)
  rw [value]

theorem fixed (m : Machine 17)
    (h : ∀ t≤4142, run m (view seed) t=run table (view seed) t)
    (s : Fin 17) (b : Bool) : act m s b=act table s b := by
  have recs := observations s b
  unfold recorded at recs
  dsimp only at recs
  cases g : iterate table seed (sample s b).1 with
  | none => rw [g] at recs; contradiction
  | some x =>
    rw [g] at recs
    obtain ⟨le,st,bit,pos,neg,ne⟩ := of_decide_eq_true recs
    have u := h ((sample s b).1+1) (by omega)
    rw [run_add,run_add table,h _ (Nat.le.step le),iterate_sound g] at u
    change (act m x.s x.here).map (update (view x)) =
      (act table x.s x.here).map (update (view x)) at u
    rw [st,bit] at u
    revert u
    cases act m s b <;> cases act table s b <;> simp
    exact visible pos neg ne

theorem rigid (m : Machine 17)
    (h : ∀ t≤4142, run m (view seed) t=run table (view seed) t) :
    m=table := by
  funext s
  exact Prod.ext (fixed m h s false) (fixed m h s true)

end TM17.Relay.Rigid
#print axioms TM17.Relay.Rigid.observations
#print axioms TM17.Relay.Rigid.rigid
