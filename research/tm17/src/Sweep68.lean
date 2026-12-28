import Frames68
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace TM17.Up

theorem outward (v : Ports) (a b s : ℕ) (l u : Bits) :
    Go (core v) (b+s+3)
      (R 11 (one a (false::l)) (false::zero b (true::one s (false::u))))
      (scan a b s l u) := by
  let w := false::one a (false::l)
  have g := Go.sweepR (show act (core v) 6 false = some (true,true,6) from rfl)
    b w (true::one s (false::u))
  have h := Go.sweepR (show act (core v) 7 true = some (true,true,7) from rfl)
    s (false::one b w) (false::u)
  have pre : Go (core v) 1
      (R 11 (one a (false::l)) (false::zero b (true::one s (false::u))))
      (R 6 w (zero b (true::one s (false::u)))) := rfl
  have mid : Go (core v) 1
      (R 6 (one b w) (true::one s (false::u)))
      (R 7 (false::one b w) (one s (false::u))) := rfl
  have last : Go (core v) 1
      (R 7 (one s (false::one b w)) (false::u)) (scan a b s l u) := rfl
  exact ((((pre.plus g).plus mid).plus h).plus last).time (by omega)

theorem inward (v : Ports) (a b s t : ℕ) (l r : Bits) :
    Go (core v) (s+b+4) (scan a b s l (true::one t (false::r))) (back a b s t l r) := by
  let w := false::one a (false::l)
  let u := false::one t (false::r)
  have pre : Go (core v) 1 (scan a b s l (true::one t (false::r)))
      (L 10 (one (s+1) (false::one b w)) u) := rfl
  have k := Go.sweepL (show act (core v) 10 true = some (true,false,10) from rfl)
    (s+1) (false::one b w) u
  have mid : Go (core v) 1 (L 10 (false::one b w) (one (s+1) u))
      (L 5 (one b w) (true::one (s+1) u)) := rfl
  have f := Go.sweepL (show act (core v) 5 true = some (false,false,5) from rfl)
    b w (true::one (s+1) u)
  have last : Go (core v) 1 (L 5 w (zero b (true::one (s+1) u)))
      (back a b s t l r) := rfl
  exact ((((pre.plus k).plus mid).plus f).plus last).time (by omega)

theorem reset (v : Ports) (d : ℕ) (l r : Bits) :
    Go (core v) (d+2) (R 11 (one d (false::l)) (true::r))
      (R 11 (false::l) (zero d (true::r))) := by
  have a : Go (core v) 1 (R 11 (one d (false::l)) (true::r))
      (L 1 (one d (false::l)) (true::r)) := rfl
  have b := Go.sweepL (show act (core v) 1 true = some (false,false,1) from rfl)
    d (false::l) (true::r)
  have c : Go (core v) 1 (L 1 (false::l) (zero d (true::r)))
      (R 11 (false::l) (zero d (true::r))) := rfl
  exact ((a.plus b).plus c).time (by omega)

theorem done (v : Ports) (a b s : ℕ) (l r : Bits) :
    Go (core v) (b+2*s+6) (tick a b s 0 l r) (fork a b s l r) := by
  let w := one b (false::one a (false::l))
  have first := outward v a b s l (false::r)
  have pre : Go (core v) 1 (scan a b s l (false::r))
      (L 0 (one (s+1) (false::w)) (false::r)) := rfl
  have g := Go.sweepL (show act (core v) 0 true = some (true,false,0) from rfl)
    (s+1) (false::w) (false::r)
  have last : Go (core v) 1 (L 0 (false::w) (one (s+1) (false::r)))
      (fork a b s l r) := rfl
  exact (((first.plus pre).plus g).plus last).time (by omega)
end TM17.Up
