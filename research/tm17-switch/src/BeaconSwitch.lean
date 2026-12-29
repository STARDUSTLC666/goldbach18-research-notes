import BeaconInfinite
/-!
Two ways to address the same four-cell stream, after a short startup.
The first uses one bit of input. The second uses the direction of the
initial move. The tape is *not blank*. The row arguments adapt BeaconLine
and BeaconInfinite (R80, Apache 2.0) to an arbitrary finite left suffix.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
namespace TM17.Beacon.Switch
variable {n k t u : ℕ} {l r : Bits}

def lane (n : ℕ) (l r : Bits) : Tape 17 := point (n-3) 3 l r
def pad (b : Bool) : Bits := if b then [false,true] else []
def base (b : Bool) : ℕ := if b then 10 else 8
def cost (b : Bool) : ℕ := if b then 298 else 102
def headWord (s : Fin 17) (b : Bool) (r : Bits) : Tape 17 :=
  ⟨s,[false,true,false,true],b,false::true::false::false::true::true::r⟩

/-- P starts. In both cases step one writes zero and goes left. -/
theorem toggle (b : Bool) (r : Bits) :
    Go machine (cost b) (headWord 15 b (if b then more (more r) else more r))
      (lane (base b) (pad b) r) := by
  cases b <;> rfl

/-- O and E start on *identical* tapes. Both write a one and enter O. -/
def direction (b : Bool) : Fin 17 := if b then 4 else 14
def delay (b : Bool) : ℕ := if b then 300 else 110

theorem first (b : Bool) :
    act machine (direction b) true = some (true,b,14) := by cases b <;> rfl

theorem turn (b : Bool) (r : Bits) :
    Go machine (delay b) (headWord (direction b) true (if b then more (more r) else more r))
      (lane (base b) (pad b) r) := by
  cases b <;> rfl

theorem next (hn : 6≤n) (he : 2∣n) (yes : Has n) (l : Bits) :
    ∃ t, 0<t ∧ ∀ r, Go machine t (lane n l (more r)) (lane (n+4) l r) := by
  have g := complete (p:=n-3) (q:=3) (by omega) (by decide)
    (by omega) ((start hn).mpr yes) l
  rw [show n-3+3+1=n+4-3 by omega] at g
  exact g

theorem miss (hn : 6≤n) (bad : ¬Has n) (l : Bits) :
    ∃ t, ∀ r, HaltAt (view (lane n l r)) t :=
  exhausted (by omega : 2≤n-3) (by decide : 2≤3)
    (fun h => bad ((start hn).mp h)) l

/-- At least n−2 transitions are spent at the start of each successful row.
This estimate uses the first leftward sweep only. -/
theorem lag {m : ℕ} {s : Bits}
    (hn : 6≤n) (pos : 0<t) (g : Go machine t (lane n l r) (lane m l s)) :
    n-2≤t := by
  obtain ⟨d,rfl⟩ : ∃ d,n=d+6 := ⟨n-6,by omega⟩
  by_contra! early
  by_cases eq : t=1
  · subst t
    have bad := congrArg Tape.s (Option.some.inj g)
    exact absurd (show (12:Fin 17)=1 from bad) (by decide)
  let x := true::false::true::true::l
  let y := false::true::zero 4 (true::true::r)
  let k := t-2
  have hk : k≤d+1 := by unfold k;omega
  have h1 : Go machine 2 (lane (d+6) l r)
      (L 6 (zero (d+1) x) y) := rfl
  have scan := Go.sweepL (show act machine 6 false=some (true,false,6) from rfl)
    k (zero (d+1-k) x) y
  unfold zero at scan
  rw [rep_add,show k+(d+1-k)=d+1 by omega] at scan
  have h := (h1.plus scan).time (show 2+k=t by unfold k;omega)
  unfold Go at h g
  rw [g] at h
  have bad := congrArg Tape.s (Option.some.inj h)
  exact absurd (show (1:Fin 17)=6 from bad) (by decide)

def elapsed (n k : ℕ) := (n-2)*k + 2*k*(k-1)

theorem block (hn : 6≤n) (he : 2∣n) (yes : ∀ j<k, Has (n+4*j)) (l : Bits) :
    ∃ t, elapsed n k ≤ t ∧ ∀ r, Go machine t (lane n l (fuel k r)) (lane (n+4*k) l r) := by
  induction k generalizing n with
  | zero => simp only [Nat.mul_zero,Nat.add_zero]; exact ⟨0,by simp [elapsed],fun _ => Go.refl _ _⟩
  | succ k ih =>
    obtain ⟨i,hi,step⟩ := next hn he (yes 0 (by omega)) l
    have early := lag hn hi (step [])
    have moreYes (j : ℕ) (hj : j<k) : Has (n+4+4*j) := by
      rw [show n+4+4*j=n+4*(j+1) by omega]
      exact yes (j+1) (by omega)
    obtain ⟨j,hj,tail⟩ := ih (n:=n+4) (by omega) (by omega) moreYes
    rw [show n+4*(k+1)=n+4+4*k by omega]
    have eq : elapsed n (k+1)=n-2+elapsed (n+4) k := by
      unfold elapsed
      rw [show n+4-2=n-2+4 by omega]
      cases k <;> simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,
        Nat.mul_zero,Nat.zero_sub,Nat.succ_sub_one] <;> omega
    exact ⟨i+j,by omega,fun r => (step _).plus (tail r)⟩

end TM17.Beacon.Switch
#print axioms TM17.Beacon.Switch.turn
#print axioms TM17.Beacon.Switch.toggle
#print axioms TM17.Beacon.Switch.block
