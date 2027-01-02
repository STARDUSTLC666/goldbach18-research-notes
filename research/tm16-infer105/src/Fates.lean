import Rows105
import Blank105
/-! Exhaustion always halts. After success the only possibilities are
immediate halting, a two-step halt, a two-cycle and a rightward scan. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
namespace Infer105.Rows
open ZeroStart TM104.Switch
variable {v : ℕ} {z : Zipper S} {n : ℕ}

def driftAt (v : ℕ) (u : Zip) (j : ℕ) : Prop :=
  ∃ l, iter (tick (table v)) u j=some ⟨0,l,[false,false]⟩
def two (v : ℕ) (u : Zip) :=
  iter (tick (table v)) u 2=some u ∧ tick (table v) u≠some u

def Fate (v : ℕ) (u : Zip) : Prop :=
  if v ∈ [13,45,221] then tick (table v) u=none
  else if v=210 then Stops (tick (table v)) u 2
  else if v=34 then two v u
  else if v=2 then driftAt v u 2 else driftAt v u 0

private theorem nStop (hv : v ∈ digits) (l r : Bits) :
    tick (table v) ⟨13,l,false::r⟩=none := by
  have g : table v 13 false=none := by
    simp [digits] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  change (table v 13 false).map _=none
  rw [g];rfl

private theorem bump (hv : v ∈ digits) (l r : Bits) :
    tick (table v) ⟨2,false::l,false::r⟩=some ⟨12,l,false::false::r⟩ := by
  have g : table v 2 false=some (false,false,12) := by
    simp [digits] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  change (table v 2 false).map _=_
  rw [g];rfl

private theorem back2 (hv : v ∈ digits) (l r : Bits) :
    iter (tick (table v)) ⟨2,false::l,false::r⟩ 2=some ⟨ix (v/16),false::l,false::r⟩ := by
  have g : table v 12 false=some (false,true,ix (v/16)) := by
    simp [digits] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  change (tick (table v) _).bind _ = _
  rw [bump hv]
  change (table v 12 false).map _=_
  rw [g];rfl

theorem finish (hv : v ∈ digits) (a : Answer n true z) :
    Fate v (castZip v z) := by
  obtain ⟨p,q,_,rfl⟩ : ∃ p q, best n p q ∧ z=printed p q := a
  let l := (printed p q).back.tail
  change Fate v ⟨ix v,false::l,[false,false]⟩
  simp [digits] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,rfl⟩
  · exact ⟨_,back2 (v:=2) (by decide) l [false]⟩
  · exact nStop (v:=13) (by decide) _ _
  · exact ⟨_,rfl⟩
  · refine ⟨back2 (v:=34) (by decide) l [false],?_⟩
    intro h
    rw [show ix 34=2 by decide,bump (v:=34) (by decide) l [false]] at h
    have c := congrArg (fun u : Zip => u.state.val) (Option.some.inj h)
    exact absurd (show (12:ℕ)=2 from c) (by decide)
  · exact nStop (v:=45) (by decide) _ _
  · exact ⟨_,rfl⟩
  · exact ⟨_,back2 (v:=210) (by decide) l [false],nStop (v:=210) (by decide) _ _⟩
  · exact nStop (v:=221) (by decide) _ _

theorem fail (hv : v ∈ digits) (a : Answer n false z) :
    tick (table v) (castZip v z)=none := by
  obtain ⟨_,rfl⟩ : ¬HasPair n ∧ z=exhausted n := a
  exact nStop hv _ _

theorem onward (hv : v ∈ digits) {u : Zip} {j : ℕ} (d : driftAt v u j) :
    ∀ t, ¬ Stops (tick (table v)) u t := by
  obtain ⟨l,r⟩ := d
  have g : table v 0 false=some (true,true,0) := by
    simp [digits] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have a (s b : Bits) : tick (table v) ⟨0,s,false::b⟩=some ⟨0,true::s,b⟩ := by
    change (table v 0 false).map _=_
    rw [g];rfl
  have e : iter (tick (table v)) ⟨(0:Fin 16),l,[false,false]⟩ 2=some ⟨0,true::true::l,[]⟩ := by
    change (tick (table v) _).bind _=_
    rw [a];exact a _ _
  have h : drift v ⟨0,true::true::l,[]⟩=true := by
    simp [drift,g]
  intro t hit
  exact drifting h _ (stop_split (followed r e) hit).2

theorem rowHalt (hv : v ∈ digits) (big : 4≤n) :
    (∃ t, Stops (tick (table v)) (castZip v (TM104.Switch.start n 2)) t) ↔
      ¬HasPair n ∨ v ∈ [13,45,210,221] := by
  obtain ⟨b,y,t,a,_,iffPair,go⟩ := uniform n big
  have p := go v hv
  cases b with
  | false =>
    have no : ¬HasPair n := fun h => by have := iffPair.mpr h; contradiction
    exact ⟨fun _ => .inl no,fun _ => ⟨t,_,p,fail hv a⟩⟩
  | true =>
    have yes := iffPair.mp rfl
    have f := finish hv a
    unfold Fate at f
    split at f
    next k =>
      have g : v ∈ [13,45,210,221] := by simp at k ⊢;omega
      exact ⟨fun _ => .inr g,fun _ => ⟨t,_,p,f⟩⟩
    split at f
    next e => exact ⟨fun _ => .inr (by simp [e]),fun _ => ⟨_,stop_join p f⟩⟩
    have deny : v ∉ [13,45,210,221] := by simp_all only [List.mem_cons,List.not_mem_nil,or_false]; tauto
    simp only [yes,not_true_eq_false,deny,false_or,iff_false]
    rintro ⟨j,h⟩
    have r := (stop_split p h).2
    split at f
    · exact noStop f.1 _ r
    · split at f <;> exact onward hv f _ r
end Infer105.Rows
#print axioms Infer105.Rows.rowHalt
