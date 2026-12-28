import Write45
/-! Based on Gate45.board20 (R52), preserving the original division core.
State 9 on zero now enters 20.  A completed ordinary write returns to
a new entry, while a temporary write still crosses the earlier block. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2800000
namespace Goldbach18.Seed57.Fast
open Gate45

def board28 : Machine 28 := fun a =>
  match a.val with
  |  0 => (some (true,true,0),some (true,true,10))  -- A
  |  1 => (some (false,false,12),some (false,true,1))  -- B
  |  2 => (some (false,false,15),some (true,false,2))  -- C
  |  3 => (some (false,false,17),some (false,true,16))  -- D
  |  4 => (some (true,true,12),some (false,false,9))  -- E
  |  5 => (some (false,true,5),some (true,false,12))  -- F
  |  6 => (some (false,false,6),some (true,false,7))  -- G
  |  7 => (some (false,false,7),some (false,false,8))  -- H
  |  8 => (some (false,true,0),some (true,true,11))  -- I
  |  9 => (some (true,false,20),some (true,false,9))  -- J
  | 10 => (some (true,true,13),some (true,true,15))  -- K
  | 11 => (some (false,true,11),some (true,true,5))  -- L
  | 12 => (some (true,false,6),some (false,true,19))  -- M
  | 13 => (some (false,true,13),some (false,true,1))  -- N
  | 14 => (some (false,true,3),some (false,true,17))  -- O
  | 15 => (some (false,true,14),some (true,false,2))  -- P
  | 16 => (some (true,false,4),some (true,true,16))  -- Q
  | 17 => (some (true,false,16),some (true,true,18))  -- R
  | 18 => (none,some (false,false,14))  -- S
  | 19 => (some (true,true,4),some (true,false,10))  -- T
  | 20 => (some (false,true,21),some (true,false,2)) -- ordinary return
  | 21 => (none,some (false,true,22))                -- external entry
  | 22 => (none,some (true,true,23))
  | 23 => (some (false,false,27),some (true,true,24))
  | 24 => (some (false,false,27),some (true,true,25))
  | 25 => (some (false,false,27),some (true,true,26))
  | 26 => (some (true,false,4),some (true,true,25))  -- fast exit at even p ≥ 4
  |  _ => (some (true,false,15),some (true,false,27)) -- restore, enter old test

def ports : Ports board28 where
  qA := 0
  qB := 1
  qF := 5
  qG := 6
  qH := 7
  qI := 8
  qK := 10
  qL := 11
  qM := 12
  qN := 13
  qO := 14
  qX := 15
  cA0 := rfl
  cA1 := rfl
  cB0 := rfl
  cB1 := rfl
  cF0 := rfl
  cF1 := rfl
  cG0 := rfl
  cG1 := rfl
  cH0 := rfl
  cH1 := rfl
  cI0 := rfl
  cI1 := rfl
  cK0 := rfl
  cK1 := rfl
  cL0 := rfl
  cL1 := rfl
  cM0 := rfl
  cN0 := rfl
  cN1 := rfl
  enter := fun _ _ => ⟨11,by decide,rfl⟩
  cX0 := rfl
  join := fun _ _ => ⟨4,rfl⟩
  z := 2
  xleft := rfl
  zleft := rfl
  zback := rfl

theorem boot : run board28 (blank 16) 35 = some (pair 21 2 2) := by
  have h : Go board28 35 (vacant 16) (pairTape 21 2 2 [false] []) := rfl
  have a := iterate_sound h
  rw [view_vacant,view_pairTape (allZero_cons allZero_nil) allZero_nil] at a
  exact a

theorem ordinary (a q : ℕ) (l r : Bits) :
    Go board28 (2*(a+1)+5) (ports.left (a+1) q l r)
      (pairTape 21 a (q+1) (false::l) r) := by
  let T := one (q+1) (false::r)
  have f : Go board28 2 (ports.left (a+1) q l r)
      (R 16 (false::false::false::l) (one (a+1) (false::T))) := rfl
  have h := Go.sweepR (show act board28 16 true=some (true,true,16) from rfl)
    (a+1) (false::false::false::l) (false::T)
  have d : Go board28 2 (R 16 (one (a+1) (false::false::false::l)) (false::T))
      (L 9 (one a (false::false::false::l)) (false::true::T)) := rfl
  have e := Go.sweepL (show act board28 9 true=some (true,false,9) from rfl)
    a (false::false::false::l) (false::true::T)
  have j : Go board28 2 (L 9 (false::false::false::l) (one a (false::true::T)))
      (pairTape 21 a (q+1) (false::l) r) := rfl
  exact ((((f.plus h).plus d).plus e).plus j).time (by omega)

theorem across (n : ℕ) (l r : Bits) :
    Go board28 (n+2) (L 20 (one (n+1) (false::l)) r)
      (L 15 l (false::one (n+1) r)) := by
  have a := Go.stepL (show act board28 20 true=some (true,false,2) from rfl)
    (one n (false::l)) r
  have b := Go.sweepL ports.zleft n (false::l) (true::r)
  have c := Go.stepL ports.zback l (one (n+1) r)
  rw [rep_push] at b
  exact ((a.plus b).plus c).time (by omega)

theorem temporary (p q : ℕ) (l r : Bits) :
    Go board28 (4+p+q+5) (ports.right p q l (false::false::r))
      (ports.left (p+q+1) 1 l r) := by
  let T := one (p+1) (false::false::l)
  let V := true::true::false::r
  have g : Go board28 5 (ports.right p q l (false::false::r))
      (L 9 (one q (false::T)) (false::V)) := rfl
  have h := Go.sweepL (show act board28 9 true=some (true,false,9) from rfl)
    q (false::T) (false::V)
  have j := Go.stepL (show act board28 9 false=some (true,false,20) from rfl)
    T (one q (false::V))
  have z := across p (false::l) (true::one q (false::V))
  have m := Go.stepR ports.cX0 l (false::one (p+q+2) (false::V))
  have w := ((g.plus h).plus j).plus z
  have sum : one (p+1) (true::one q (false::V)) = one (p+q+2) (false::V) := by
    change one (p+1) (one (q+1) (false::V)) = _
    unfold one; rw [rep_add,show p+1+(q+1)=p+q+2 by omega]
  rw [sum] at w
  exact (w.plus m).time (by omega)

theorem merged (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (test : p.Prime ∧ q.Prime) :
    reaches board28 (pair 14 p q) (pair 21 (p+q) 2) := by
  obtain ⟨a,rfl⟩ : ∃ a,p=a+2 := ⟨p-2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b,q=b+2 := ⟨q-2,by omega⟩
  have w := (temporary (a+2) (b+2) [] []).plus (ordinary (a+2+(b+2)) 1 [] [])
  have r := ((ports.hit a b [] [false,false] test).trans_run (Run.ofGo w)).reaches
  rw [view_pairTape (allZero_cons allZero_nil) (allZero_cons (allZero_cons allZero_nil)),
      view_pairTape (allZero_cons allZero_nil) allZero_nil] at r
  exact r

theorem missed (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (test : ¬(p.Prime ∧ q.Prime)) :
    reaches board28 (pair 14 p q) (pair 21 (p-1) (q+1)) := by
  obtain ⟨a,rfl⟩ : ∃ a,p=a+2 := ⟨p-2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b,q=b+2 := ⟨q-2,by omega⟩
  have r := ((ports.miss a b [] [] test).trans_run
    (Run.ofGo (ordinary (a+1) (b+2) [] []))).reaches
  rw [view_pairTape (allZero_cons allZero_nil) allZero_nil,
    view_pairTape (allZero_cons allZero_nil) allZero_nil] at r
  exact r

end Goldbach18.Seed57.Fast
#print axioms Goldbach18.Seed57.Fast.boot
#print axioms Goldbach18.Seed57.Fast.merged
#print axioms Goldbach18.Seed57.Fast.missed
