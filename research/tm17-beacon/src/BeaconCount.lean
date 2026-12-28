import BeaconBox
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
/-! Counting a moving interval, with N+1 stored cells and N+2 possible
locations of its right endpoint in coordinates relative to the head.
The extra location covers a single F or O step on the rightmost blank. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM17.Beacon.Boundary

abbrev Key (N : ℕ) := (Fin 17 × Fin (N+2)) × (Fin (N+1) → Bool)

def encode (N : ℕ) (r : ℤ) (_lo : -1≤r) (hi : r≤(N:ℤ)) (c : Config 17) : Key N :=
  ((c.1,⟨(r+1).toNat,by omega⟩),fun j => c.2 (r-(j.val:ℤ)))

def bound (N : ℕ) : ℕ := 17*(N+2)*2^(N+1)

variable {N t u : ℕ} {x y : Config 17}

theorem keySize (N : ℕ) : Fintype.card (Key N) = bound N := by
  simp only [Key,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,bound]

theorem encodeInj {r w : ℤ} {low : -1≤r} {hi : r≤(N:ℤ)} {lw : -1≤w} {hw : w≤(N:ℤ)}
    (a : Box N r x.2) (b : Box N w y.2)
    (eq : encode N r low hi x=encode N w lw hw y) : x=y := by
  have state : x.1=y.1 := congrArg (fun p : Key N => p.1.1) eq
  have same : (r+1).toNat=(w+1).toNat := congrArg (fun p : Key N => p.1.2.val) eq
  obtain rfl : r=w := by omega
  apply Prod.ext state
  funext i
  by_cases outside : i<r-(N:ℤ) ∨ r<i
  · rw [a i outside, b i outside]
  let j : Fin (N+1) := ⟨(r-i).toNat,by omega⟩
  have cell : x.2 (r-(j.val:ℤ))=y.2 (r-(j.val:ℤ)) := congrArg (fun p : Key N => p.2 j) eq
  rw [show r-(j.val:ℤ)=i by dsimp [j];omega] at cell
  exact cell

theorem uniqueTime (f : HaltAt x t) (g : HaltAt x u) : t=u := by
  have le {m n : ℕ} (a : HaltAt x m) (b : HaltAt x n) : n≤m := by
    by_contra! lt
    have dead := haltDead a
    obtain ⟨z,path,_⟩ := b
    rw [show n=m+1+(n-(m+1)) by omega,run_add,dead] at path
    contradiction
  exact Nat.le_antisymm (le g f) (le f g)

theorem beforeHalt (h : Inside N x) (g : HaltAt x t) (i : Fin (t+1)) :
    ∃ y : Config 17, HaltAt y (t-i.val) ∧
      ∃ r : ℤ, -1≤r ∧ r≤(N:ℤ) ∧ Box N r y.2 := by
  obtain ⟨z,path,stop⟩ := g
  have split : run machine x (i.val+(t-i.val))=some z := by
    rw [show i.val+(t-i.val)=t by omega]
    exact path
  rw [run_add] at split
  obtain ⟨y,toY,later⟩ := Option.bind_eq_some_iff.mp split
  have remaining : HaltAt y (t-i.val) := ⟨z,later,stop⟩
  rcases confined h toY with inside|alive
  · exact ⟨y,remaining,smallBox inside⟩
  exact (notHalt alive ⟨_,remaining⟩).elim

theorem haltBound (h : Inside N x) (g : HaltAt x t) : t<bound N := by
  choose f last r lo hi stored using beforeHalt h g
  let k (i : Fin (t+1)) : Key N := encode N (r i) (lo i) (hi i) (f i)
  have injective : Function.Injective k := by
    intro i j eq
    have same : f i=f j := encodeInj (stored i) (stored j) eq
    have time := uniqueTime (last i) (same.symm ▸ last j : HaltAt (f i) (t-j.val))
    apply Fin.ext
    omega
  have boundCard := Fintype.card_le_of_injective k injective
  rw [Fintype.card_fin,keySize] at boundCard
  exact boundCard

theorem powerBound (N : ℕ) : bound N ≤ 17 * 2^(2*N+3) := by
  have lo : N+2≤2^(N+1) := Nat.lt_two_pow_self
  calc
    _ ≤ 17*2^(N+1)*2^(N+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 17 lo)
    _ = 17*2^(N+1+(N+1)) := by rw [Nat.mul_assoc,pow_add (2:ℕ) (N+1) (N+1)]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem finiteBound (h : Inside N x) (g : HaltAt x t) : t<17*2^(2*N+3) :=
  Nat.lt_of_lt_of_le (haltBound h g) (powerBound N)

theorem boundedIff (h : Inside N x) :
    Halts x ↔ run machine x (bound N)=none := by
  constructor
  · rintro ⟨m,stop⟩
    have lt := haltBound h stop
    have dead := haltDead stop
    have eq : run machine x (m+1+(bound N-(m+1)))=none := by
      rw [run_add,dead]
      rfl
    rw [show m+1+(bound N-(m+1))=bound N by omega] at eq
    exact eq
  · exact deadHalts

def decideHalt (a : Tape 17) : Bool :=
  (run machine (view a) (bound (a.left.length+a.right.length))).isNone

theorem decideHaltIff (a : Tape 17) : decideHalt a=true ↔ Halts (view a) := by
  rw [boundedIff (viewInside a)]
  unfold decideHalt
  cases run machine (view a) (bound (a.left.length+a.right.length)) <;> simp

def decidableTape (a : Tape 17) : Decidable (Halts (view a)) :=
  decidable_of_iff _ (decideHaltIff a)

/- Supplied absolute endpoints L, R measured from the initial head. -/
variable {c : Config 17}

theorem endpoints {L R : ℤ} (lo : L≤0) (hi : 0≤R)
    (outside : ∀ i, i<L ∨ R<i → c.2 i=false) : Inside (R-L).toNat c := by
  refine ⟨R,hi,by omega,?_⟩
  intro i out
  exact outside i (by omega)

theorem byRadius (h : ∀ i, i< -(N:ℤ) ∨ (N:ℤ)<i → c.2 i=false) (stop : HaltAt c t) :
    t<17*(2*N+2)*2^(2*N+1) := by
  have box : Inside (2*N) c := by
    have a := endpoints (c:=c) (L:= -(N:ℤ)) (R:=(N:ℤ)) (by omega) (by omega) h
    rw [show ((N:ℤ) - -(N:ℤ)).toNat = 2*N by omega] at a
    exact a
  exact haltBound box stop

end TM17.Beacon.Boundary
#print axioms TM17.Beacon.Boundary.haltBound
#print axioms TM17.Beacon.Boundary.finiteBound
#print axioms TM17.Beacon.Boundary.boundedIff
#print axioms TM17.Beacon.Boundary.decideHaltIff
#print axioms TM17.Beacon.Boundary.decidableTape
#print axioms TM17.Beacon.Boundary.byRadius
