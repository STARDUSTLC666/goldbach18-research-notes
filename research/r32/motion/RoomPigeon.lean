import OrbitPeriods
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
/-! A bound at every width, counting only the state, absolute head
position and values of the cells that can have been changed. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace New18.Room.Orbit31
variable {x : FullConf} {m i j n : ℕ} {a : ℤ}

private def label : State → Fin 18
  | .A => 0
  | .B => 1
  | .C => 2
  | .D => 3
  | .E => 4
  | .F => 5
  | .G => 6
  | .H => 7
  | .I => 8
  | .J => 9
  | .K => 10
  | .L => 11
  | .M => 12
  | .N => 13
  | .O => 14
  | .P => 15
  | .Q => 16
  | .R => 17

private lemma injective : Function.Injective label := by
  intro u v
  cases u <;> cases v <;> decide

lemma untouched (z : ℤ) (avoid : ∀ t < i, z ≠ drift x t) :
    absolute x i z = x.2 z := by
  induction i with
  | zero => simp [absolute,run,drift]
  | succ i ih =>
    rw [write,ite_eq_right (avoid i (by omega))]
    exact ih (fun t ht => avoid t (by omega))

lemma closes (u : i<j) (d : drift x i=drift x j)
    (s : (run fullStep x i).1 = (run fullStep x j).1)
    (t : ∀ z, absolute x i z=absolute x j z) :
    Closed (run fullStep x i) (j-i) := by
  have q : i+(j-i)=j := by omega
  constructor
  · rw [←run_add,q]
    refine Prod.ext s.symm ?_
    funext z
    have v := t (z+drift x i)
    unfold absolute at v
    rw [←d,add_sub_cancel_right] at v
    exact v.symm
  have v := drift_join x i (j-i)
  rw [q] at v
  omega

def capacity (m : ℕ) := 18*m*2^m

theorem room_repeat (room : ∀ t≤capacity m, a≤drift x t ∧ drift x t<a+m) :
    ∃ i j, i<j ∧ j≤capacity m ∧ Closed (run fullStep x i) (j-i) := by
  let headPos (t : Fin (capacity m+1)) : Fin m :=
    ⟨(drift x t.val-a).toNat,by
      have := room t.val (Nat.le_of_lt_succ t.isLt)
      omega⟩
  let stamp (t : Fin (capacity m+1)) : (Fin 18 × Fin m) × (Fin m → Bool) :=
    ((label (run fullStep x t.val).1,headPos t),fun k => absolute x t.val (a+k.val))
  have collide (u v : Fin (capacity m+1)) (lt : u<v) (eq : stamp u=stamp v) :
      Closed (run fullStep x u.val) (v.val-u.val) := by
    have g := congrArg Prod.fst eq
    have st : label (run fullStep x u.val).1=label (run fullStep x v.val).1 :=
      congrArg Prod.fst g
    have h : (drift x u.val-a).toNat=(drift x v.val-a).toNat :=
      congrArg Fin.val (congrArg Prod.snd g)
    have ru := room u.val (Nat.le_of_lt_succ u.isLt)
    have rv := room v.val (Nat.le_of_lt_succ v.isLt)
    refine closes lt (by omega) (injective st) ?_
    intro z
    by_cases w : a≤z ∧ z<a+m
    · let k : Fin m := ⟨(z-a).toNat,by omega⟩
      have l : a+k.val=z := by dsimp [k];omega
      have b : absolute x u.val (a+k.val)=absolute x v.val (a+k.val) :=
        congrFun (congrArg Prod.snd eq) k
      rwa [l] at b
    have skip (t : Fin (capacity m+1)) : absolute x t.val z=x.2 z := by
      apply untouched
      intro i hi e
      have s := room i (by omega)
      exact w (e.symm ▸ s)
    rw [skip u,skip v]
  obtain ⟨u,v,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt stamp (by
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact Nat.lt_succ_self (capacity m))
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact ⟨u.val,v.val,lt,Nat.le_of_lt_succ v.isLt,collide _ _ lt h⟩
  exact ⟨v.val,u.val,lt,Nat.le_of_lt_succ u.isLt,collide _ _ lt h.symm⟩

theorem room_limit (cycles : ∀ (x : FullConf) (p : ℕ), 0<p → Closed x p → Locked x)
    (x : FullConf) (i j : ℕ) : ¬ Stay x i j (capacity (i+j+1)) := by
  intro h
  obtain ⟨u,v,lt,b,c⟩ := room_repeat (x:=x) (m:=i+j+1) (a:=-(i:ℤ))
    (fun t ht => by have := h.1 t ht;omega)
  exact h.2 u (lt.trans_le b) ((locked_iff _).mp (cycles _ _ (by omega) c))

theorem bounded_iff (x : FullConf) :
    (∃ r : ℕ, ∀ t, inside r (drift x t)) ↔
    ∃ t p, 0<p ∧ Closed (run fullStep x t) p := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨u,v,lt,_,c⟩ := room_repeat (x:=x) (m:=r+r+1) (a:=-(r:ℤ))
      (fun t _ => by have := h t; unfold inside at this; omega)
    exact ⟨u,v-u,by omega,c⟩
  rintro ⟨u,p,h,c⟩
  refine ⟨u+p,fun t => ?_⟩
  by_cases e : t≤u
  · have := drift_range x t
    unfold inside at *
    omega
  have a := drift_range x u
  have b := confined h c (t-u)
  have g := drift_join x u (t-u)
  rw [show u+(t-u)=t by omega] at g
  unfold inside at *
  omega

end New18.Room.Orbit31
#print axioms New18.Room.Orbit31.room_repeat
#print axioms New18.Room.Orbit31.room_limit
#print axioms New18.Room.Orbit31.bounded_iff
