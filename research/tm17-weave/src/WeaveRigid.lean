import WeavePair
/-! The relative blank trace through step 180 determines every slot.
Argument adapted from R90 RelayRigid. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
namespace TM17.Weave.Rigid

def seed := vacant (3:Fin 17)
local notation "machine" => table launchWord

def sample : Fin 17 → Bool → ℕ × ℤ
  | 0 => fun b => if b then (12, 3) else (20, 0)
  | 1 => fun b => if b then (64, -3) else (15, -4)
  | 2 => fun b => if b then (112, -5) else (50, -5)
  | 3 => fun b => if b then (49, -4) else (23, -4)
  | 4 => fun b => if b then (51, -6) else (87, -10)
  | 5 => fun b => if b then (41, -4) else (40, -3)
  | 6 => fun b => if b then (17, -2) else (142, -7)
  | 7 => fun b => if b then (18, 0) else (179, -2)
  | 8 => fun b => if b then (38, 0) else (11, 0)
  | 9 => fun b => if b then (5, -3) else (2, -2)
  | 10 => fun b => if b then (22, -3) else (13, -2)
  | 11 => fun b => if b then (39, -2) else (167, -2)
  | 12 => fun b => if b then (63, -2) else (16, -3)
  | 13 => fun b => if b then (14, -3) else (153, -4)
  | 14 => fun b => if b then (74, -5) else (24, -5)
  | 15 => fun b => if b then (33, -2) else (4, -4)
  | _ => fun b => if b then (10, 5) else (3, -3)

def recorded (s : Fin 17) (b : Bool) : Bool :=
  let a := sample s b
  match iterate machine seed a.1 with
  | none => false
  | some x => decide (a.1≤179 ∧ x.s=s ∧ x.here=b ∧ a.2+1≠0 ∧ a.2+(-1)≠0 ∧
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
    (h : ∀ t≤180, run m (view seed) t=run machine (view seed) t)
    (s : Fin 17) (b : Bool) : act m s b=act machine s b := by
  have recs := observations s b
  unfold recorded at recs
  dsimp only at recs
  cases g : iterate machine seed (sample s b).1 with
  | none => rw [g] at recs; contradiction
  | some x =>
    rw [g] at recs
    obtain ⟨le,st,bit,pos,neg,ne⟩ := of_decide_eq_true recs
    have u := h ((sample s b).1+1) (by omega)
    rw [run_add,run_add machine,h _ (Nat.le.step le),iterate_sound g] at u
    change (act m x.s x.here).map (update (view x)) =
      (act machine x.s x.here).map (update (view x)) at u
    rw [st,bit] at u
    revert u
    cases act m s b <;> cases act machine s b <;> simp
    exact visible pos neg ne

theorem rigid (m : Machine 17)
    (h : ∀ t≤180, run m (view seed) t=run machine (view seed) t) :
    m=machine := by
  funext s
  exact Prod.ext (fixed m h s false) (fixed m h s true)

theorem fromBlank (m : Machine 17)
    (h : ∀ t≤180, run m (blank 3) t=run machine (blank 3) t) : m=machine := by
  apply rigid m
  intro t ht
  rw [seed,view_vacant]
  exact h t ht

end TM17.Weave.Rigid
#print axioms TM17.Weave.Rigid.observations
#print axioms TM17.Weave.Rigid.fromBlank
