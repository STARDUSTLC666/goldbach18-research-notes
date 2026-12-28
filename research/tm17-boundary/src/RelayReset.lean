import RelayRow
/-! The right exit can enter a new row. The next row length is on
the tape, so this is a reset on supplied data. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Relay

def archive (p q : ℕ) (l : Bits) : Bits :=
  false::false::false::true::true::zero (q+1) (true::zero (p+1) (true::l))

def load (n : ℕ) (r : Bits) : Bits :=
  false::false::false::true::false::true::zero n (true::false::false::true::true::r)

def force : Bits := [false,false,false,true,false,true,false,true,true]

def exitRight (p q : ℕ) (l : Bits) := R (k:=17) 4 (archive p q l) []

def yes (p q : ℕ) (l : Bits) : Tape 17 :=
  R 16 (true::archive p q l) [true,false,false,true,true]

def no (q : ℕ) (l r : Bits) : Tape 17 :=
  R 16 (true::l) (true::zero (q+6) (true::true::r))

variable (o : Hole) {p q n : ℕ}

theorem standard (p q : ℕ) (l : Bits) :
    Go (table o) 5 (accepted p q l []) (exitRight p q l) := rfl

theorem chooseYes (p q : ℕ) (l : Bits) :
    Go (table o) 16 (accepted p q l force) (yes p q l) := rfl

theorem chooseNo (q : ℕ) (l r : Bits) :
    Go (table o) 1 (lost q (true::l) r) (no q l r) := rfl

theorem nextRow (hn : 4≤n) (p q : ℕ) (l r : Bits) :
    Go (table o) (3*n+19) (accepted p q l (load n r))
      (input n (true::archive p q l) r) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
  let hist := false::true::archive p q l
  let endWord := true::false::false::true::true::r
  have head : Go (table o) 9 (accepted p q l (load (k+4) r))
      (R 4 (false::true::hist) (zero (k+3) endWord)) := rfl
  have sweep := Go.sweepR (show act (table o) 4 false=some (false,true,4) from rfl)
    (k+3) (false::true::hist) endWord
  rw [rep_push] at sweep
  have next := skipMiddle o (k+3) 1 hist r
  have home := finish o (p:=k+3) (by omega) 1 hist r
  exact (((head.plus sweep).plus next).plus home).time (by omega)

theorem transfer (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go (table o) (bothTime p q + (3*(p+q+2)+19)) (pair p q l (load (p+q+2) r))
      (pair (p+q) 2 (false::true::archive p q l) r) := by
  have hn : 4≤p+q+2 := by have := hp.two_le;omega
  exact (doublePrime o hp hq l _).plus (nextRow o hn p q l r)

theorem rightDrift (p q t : ℕ) (l : Bits) :
    Go (table o) (5+t) (accepted p q l []) (R 4 (zero t (archive p q l)) []) := by
  induction t with
  | zero => exact standard o p q l
  | succ t ih =>
    exact ih.plus (show Go (table o) 1 (R 4 (zero t (archive p q l)) [])
      (R 4 (zero (t+1) (archive p q l)) []) from rfl)

theorem leftDrift (q t : ℕ) (r : Bits) :
    Go (table o) t (lost q [] r)
      (L 9 [] (zero t (true::zero (q+6) (true::true::r)))) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact ih.plus (show Go (table o) 1 (L 9 [] (zero t (true::zero (q+6) (true::true::r))))
      (L 9 [] (zero (t+1) (true::zero (q+6) (true::true::r)))) from rfl)

end TM17.Relay
#print axioms TM17.Relay.chooseYes
#print axioms TM17.Relay.chooseNo
#print axioms TM17.Relay.nextRow
#print axioms TM17.Relay.transfer
#print axioms TM17.Relay.rightDrift
#print axioms TM17.Relay.leftDrift
