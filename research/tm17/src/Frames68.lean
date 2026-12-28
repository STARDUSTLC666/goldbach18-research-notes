import Tape68
/-! The trial engines Core12_Upward and Core13_Halt were given by
WONDER662 in discussion 14508. The latter can be connected to a
17-state controller. The two variants of the former use D0 and J0
as open exits. The pass lemmas share the same counter engine. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace TM17.Up

abbrev Cmd := Option (Move 17)

structure Ports where
  c : Row 17
  d : Row 17
  e : Row 17
  j0 : Cmd
  m : Row 17
  n : Row 17
  o : Row 17
  p : Row 17
  q : Row 17

def core (v : Ports) : Machine 17
  | 0 => (some (true,false,9),some (true,false,0))
  | 1 => (some (false,true,11),some (false,false,1))
  | 2 => v.c
  | 3 => v.d
  | 4 => v.e
  | 5 => (some (true,true,11),some (false,false,5))
  | 6 => (some (true,true,6),some (false,true,7))
  | 7 => (some (true,true,8),some (true,true,7))
  | 8 => (some (false,false,0),some (false,false,10))
  | 9 => (v.j0,some (true,true,2))
  | 10 => (some (true,false,5),some (true,false,10))
  | 11 => (some (false,true,6),some (true,false,1))
  | 12 => v.m
  | 13 => v.n
  | 14 => v.o
  | 15 => v.p
  | _ => v.q

def upward (v : Bool) : Ports where
  c := (some (true,true,4),some (false,false,2))
  d := (none,some (false,false,11))
  e := (if v then some (false,false,9) else some (true,true,4),some (true,true,3))
  j0 := none
  m := (none,none)
  n := (none,none)
  o := (none,none)
  p := (none,none)
  q := (none,none)

structure Hooks where
  d0 : Cmd
  j0 : Cmd
  n0 : Cmd
  o : Row 17
  p : Row 17
  q : Row 17

def built (u : Hooks) : Ports where
  c := (some (true,false,4),some (true,true,12))
  d := (u.d0,some (false,false,2))
  e := (some (false,false,1),some (false,false,4))
  j0 := u.j0
  m := (none,some (false,true,3))
  n := (u.n0,some (false,true,2))
  o := u.o
  p := u.p
  q := u.q

def twelve : Hooks where
  d0 := some (false,true,13)
  j0 := some (true,false,13)
  n0 := some (true,true,14)
  o := (some (true,false,15),some (true,false,16))
  p := (some (true,false,8),some (true,false,15))
  q := (some (false,true,13),some (true,false,16))

def start (n : ℕ) (l r : Bits) :=
  R (2 : Fin 17) (false::false::l) (one n (false::r))

def trial (d t : ℕ) (l r : Bits) :=
  R (4 : Fin 17) (one d (false::l)) (true::one t (false::r))

def primeExit (n : ℕ) (l r : Bits) :=
  R (3 : Fin 17) (one (n+1) (false::l)) (false::r)

def factorExit (n d : ℕ) (l r : Bits) :=
  R (9 : Fin 17) (one (d-1) (false::l)) (false::one (n-d+1) (false::r))

/-- The cyclic counter has modulus a+b+1. The part to its right has
s+1 ones followed by one gap and t unprocessed ones. -/
def tick (a b s t : ℕ) (l r : Bits) :=
  R (11 : Fin 17) (one a (false::l)) (false::zero b (true::one s (false::one t (false::r))))

def scan (a b s : ℕ) (l r : Bits) :=
  R (8 : Fin 17) (true::one s (false::one b (false::one a (false::l)))) r

def back (a b s t : ℕ) (l r : Bits) :=
  R (11 : Fin 17) (true::one a (false::l)) (zero b (true::one (s+1) (false::one t (false::r))))

def fork (a b s : ℕ) (l r : Bits) :=
  L (9 : Fin 17) (one b (false::one a (false::l))) (true::one (s+1) (false::r))

end TM17.Up
