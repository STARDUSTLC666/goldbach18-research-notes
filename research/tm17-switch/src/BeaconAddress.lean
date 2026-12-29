import BeaconSwitch
import Mathlib.Data.Nat.Find
/-! A fixed tape with four short header positions and a four-cell
periodic right side. The proof only inspects finite prefixes, even when
there is no counterexample. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Beacon.Switch
variable {s : Fin 17} {b : Bool} {t n u f j k : ℕ} {l : Bits}

/-- Positions with a one, using coordinates relative to the original head. -/
def word (b : Bool) (i : ℤ) : Bool :=
  decide (i= -4 ∨ i= -2 ∨ (b=true ∧ i=0) ∨ i=2 ∨ (5≤i ∧ (i%4=1 ∨ i%4=2)))

def seed (s : Fin 17) (b : Bool) : Config 17 := (s,word b)

theorem bit (b : Bool) (s : Fin 17) (k : ℕ) (i : ℤ) (hi : i ≤ 6+4*(k:ℤ)) :
    word b i = (view (headWord s b (fuel k []))).2 i := by
  unfold word
  cases i with
  | negSucc j =>
    change _ = ([false,true,false,true] : Bits)[j]?.getD false
    match j with
    | 0 | 1 | 2 | 3 => cases b <;> rfl
    | j+4 => exact decide_eq_false (by omega)
  | ofNat j =>
    change (j:ℤ)≤_ at hi
    match j with
    | 0 => cases b <;> rfl
    | 1 | 2 | 3 | 4 | 5 | 6 => cases b <;> rfl
    | j+7 =>
      change decide _ = (fuel k [])[j]?.getD false
      rw [fuelBit (show j<4*k by omega),decide_eq_decide]
      rw [show Int.ofNat (j+7)=(j:ℤ)+7 by change ((j+7:ℕ):ℤ)=_;omega]; omega

theorem cutoff (s : Fin 17) (b : Bool) (h : t≤6+4*k) :
    run machine (seed s b) t=none ↔ run machine (view (headWord s b (fuel k []))) t=none :=
  locality rfl (fun i le => bit b s k i (by omega))

theorem sameHalt (s : Fin 17) (b : Bool) (h : t+1≤6+4*k) :
    HaltAt (seed s b) t ↔ HaltAt (view (headWord s b (fuel k []))) t := by
  rw [haltIff,haltIff,cutoff s b h]
  exact and_congr_left' (not_congr (cutoff s b (by omega : t≤6+4*k)))

def Boot (s : Fin 17) (b : Bool) (f u n : ℕ) (l : Bits) : Prop :=
  ∀ r, Go machine u (headWord s b (fuel f r)) (lane n l r)

def First (n k : ℕ) : Prop := ¬Has (n+4*k) ∧ ∀ j<k, Has (n+4*j)

theorem launch (boot : Boot s b f u n l) (hn : 6≤n) (he : 2∣n) (first : First n k) :
    ∃ t, u+elapsed n k ≤ t ∧ HaltAt (seed s b) t := by
  obtain ⟨i,hi,rows⟩ := block hn he first.2 l
  obtain ⟨j,bad⟩ := miss (n:=n+4*k) (by omega) first.1 l
  let t := u+i+j
  have g := (boot _).plus (rows (fuel t []))
  have stop := liftHalt g (bad _)
  rw [←fuelAdd,←fuelAdd] at stop
  exact ⟨t,by unfold t; omega,(sameHalt s b (k:=f+(k+t)) (by omega)).mpr stop⟩

theorem noStop (boot : Boot s b f u n l) (hn : 6≤n) (he : 2∣n)
    (yes : ∀ k, Has (n+4*k)) (hit : HaltAt (seed s b) t) : False := by
  obtain ⟨i,hi,rows⟩ := block hn he (k:=t+1) (fun j _ => yes j) l
  have g := (boot _).plus (rows [])
  rw [←fuelAdd] at g
  have h := (sameHalt s b (k:=f+(t+1)) (by omega)).mp hit
  have a := Nat.le_mul_of_pos_left (t+1) (by omega : 0<n-2)
  unfold elapsed at hi
  have bnd : t+1≤u+i := by omega
  exact earlier (show run machine _ _ ≠ none by rw [iterate_sound g];simp)
    bnd (haltIff.mp h).2

theorem unique {x : Config 17} (a : HaltAt x t) (c : HaltAt x u) : t=u := by
  have ab := (haltIff.mp a)
  have cd := (haltIff.mp c)
  exact le_antisymm (le_of_not_gt (fun z => earlier ab.1 z cd.2))
    (le_of_not_gt (fun z => earlier cd.1 z ab.2))

theorem timeBound (boot : Boot s b f u n l) (hn : 6≤n) (he : 2∣n)
    (stop : HaltAt (seed s b) t) :
    ∃ k, First n k ∧ Bad (n+4*k) ∧ u+elapsed n k ≤ t ∧ u+4*k ≤ t := by
  classical
  have h : ∃ k, ¬Has (n+4*k) := by
    by_contra! yes
    exact noStop boot hn he yes stop
  let k := Nat.find h
  have no : ¬Has (n+4*k) := Nat.find_spec h
  have first : First n k := ⟨no,fun j lt => by
    by_contra bad
    exact Nat.find_min h lt bad⟩
  obtain ⟨v,low,late⟩ := launch boot hn he first
  rw [unique late stop] at low
  have bad : Bad (n+4*k) :=
    ⟨by omega,⟨n/2+2*k,by omega⟩,fun p q hp hq e => no ⟨p,q,hp,hq,e⟩⟩
  have inc := Nat.mul_le_mul_right k (by omega : 4≤n-2)
  exact ⟨k,first,bad,low,by unfold elapsed at low;omega⟩

theorem exactRows (boot : Boot s b f u n l) (hn : 6≤n) (he : 2∣n) :
    (∃ t, HaltAt (seed s b) t) ↔ ∃ k, Bad (n+4*k) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨k,_,b,_⟩ := timeBound boot hn he h
    exact ⟨k,b⟩
  rintro ⟨k,h⟩
  classical
  have someNo : ∃ i, ¬Has (n+4*i) := ⟨k,by
    rintro ⟨p,q,hp,hq,e⟩
    exact h.2.2 _ _ hp hq e⟩
  have first : First n (Nat.find someNo) := ⟨Nat.find_spec someNo,fun i hi => by
    by_contra bad
    exact Nat.find_min someNo hi bad⟩
  obtain ⟨t,_,endRun⟩ := launch boot hn he first
  exact ⟨t,endRun⟩

end TM17.Beacon.Switch
#print axioms TM17.Beacon.Switch.timeBound
#print axioms TM17.Beacon.Switch.exactRows
