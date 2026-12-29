import NextSeed
/-! Every one of the 34 state/symbol pairs occurs outside the
exhaustion cycle on a single Next17 run. Use the proved row
semantics to skip all long trial divisions. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
namespace TM17.Next.Touch
open Split (mark testTime)

def smallPrime : ℕ → ℕ
  | 4 => 2
  | 6 => 3
  | 8 => 3
  | 10 => 3
  | 12 => 5
  | 14 => 3
  | 16 => 3
  | 18 => 5
  | 20 => 3
  | 22 => 3
  | 24 => 5
  | 26 => 3
  | 28 => 5
  | 30 => 7
  | 32 => 3
  | 34 => 3
  | 36 => 5
  | 38 => 7
  | 40 => 3
  | 42 => 5
  | 44 => 3
  | 46 => 3
  | 48 => 5
  | 50 => 3
  | 52 => 5
  | 54 => 7
  | 56 => 3
  | 58 => 5
  | 60 => 7
  | 62 => 3
  | 64 => 3
  | 66 => 5
  | 68 => 7
  | 70 => 3
  | 72 => 5
  | 74 => 3
  | 76 => 3
  | 78 => 5
  | 80 => 7
  | 82 => 3
  | 84 => 5
  | 86 => 3
  | 88 => 5
  | 90 => 7
  | 92 => 3
  | 94 => 5
  | 96 => 7
  | 98 => 19
  | _ => 0

theorem smallTable : ∀ i : Fin 48,
    (smallPrime (4+2*i.val)).Prime ∧ (4+2*i.val-smallPrime (4+2*i.val)).Prime ∧
      smallPrime (4+2*i.val) ≤ 4+2*i.val := by decide +kernel

theorem small {n : ℕ} (lo : 4≤n) (hi : n≤98) (even : 2∣n) : Has n := by
  obtain ⟨d,rfl⟩ := even
  obtain ⟨p,q,le⟩ := smallTable ⟨d-2,by omega⟩
  simp only [show 4+2*(d-2)=2*d by omega] at p q le
  exact ⟨_,_,p,q,by omega⟩

def Visits (init : Config 17) (z : Tape 17) :=
  ∃ t, run machine init t=some (view z)

variable {c : Config 17} {x y : Tape 17} {t p q : ℕ}

theorem Visits.thenGo (h : Visits c x) (g : Go machine t x y) : Visits c y := by
  obtain ⟨u,f⟩ := h
  refine ⟨u+t,?_⟩
  rw [run_add,f]
  exact iterate_sound g

theorem Visits.advance (start : Visits c (lane 26 [])) : Visits c (lane 98 []) := by
  obtain ⟨u,h⟩ := start
  have ok (j : ℕ) (hj : j<36) : Has (26+2*j) := small (by omega) (by omega) (by omega)
  obtain ⟨v,_,g⟩ := reachLane (by decide : 6≤26) (by decide) ok
  refine ⟨u+v,?_⟩
  rw [run_add,h]
  exact g

theorem backTo89 (h : Visits c (lane 98 [])) : Visits c (point 89 9 [] []) := by
  have hop {a b : ℕ} (ha : 2≤a) (hb : 3≤b) (ng : ¬(a.Prime ∧ b.Prime))
      (v : Visits c (point a b [] [])) : Visits c (point (a-1) (b+1) [] []) := by
    obtain ⟨_,_,r⟩ := decline ha hb ng []
    exact v.thenGo (r [])
  have v94 := hop (by decide : 2≤95) (by decide : 3≤3) (by decide) h
  have v93 := hop (by decide : 2≤94) (by decide : 3≤4) (by decide) v94
  have v92 := hop (by decide : 2≤93) (by decide : 3≤5) (by decide) v93
  have v91 := hop (by decide : 2≤92) (by decide : 3≤6) (by decide) v92
  have v90 := hop (by decide : 2≤91) (by decide : 3≤7) (by decide) v91
  have v89 := hop (by decide : 2≤90) (by decide : 3≤8) (by decide) v90
  exact v89

def afterLeft (p q : ℕ) := gate p 0 [false] (one (q+1) [false,false])

theorem leftPrime (v : Visits c (point p q [] [])) (hp : p.Prime) :
    Visits c (afterLeft p q) := by
  have h := left hp.two_le q [false] []
  rw [(test hp.two_le [] []).1.zero.mpr hp] at h
  have pos : 0<testTime p := by
    unfold testTime
    generalize p-2=d
    cases d <;> simp only [Split.trialCost, Split.passCost] <;> omega
  exact v.thenGo (cancel (first _ _ _ _) pos h)

def afterNine := gate 9 2 (one 90 [false,false]) [false]

theorem nine (v : Visits c (point 89 9 [] [])) : Visits c afterNine := by
  have h := right (by decide : Nat.Prime 89) (by decide : 2≤9) [false] []
  rw [show mark 9=2 by decide +kernel] at h
  exact v.thenGo (cancel (first _ _ _ _) (by omega) h)

def window : Fin 3 → Tape 17
  | 0 => afterLeft 23 3
  | 1 => afterLeft 89 9
  | _ => afterNine

theorem windows (v : Visits c (lane 26 [])) (i : Fin 3) : Visits c (window i) := by
  have a := backTo89 v.advance
  match i with
  | 0 => exact leftPrime (p:=23) (q:=3) v (by decide)
  | 1 => exact leftPrime a (by decide)
  | 2 => exact nine a

/-- The two local patterns that immediately return after two steps. -/
def flag (z : Config 17) : Prop :=
  (z.1=12 ∧ z.2 0=false ∧ z.2 1=false) ∨ (z.1=1 ∧ z.2 0=false ∧ z.2 (-1)=false)

instance (z : Config 17) : Decidable (flag z) := by unfold flag; infer_instance

def witness : Fin 17 → Bool → Fin 3 × ℕ
  | 0, false => (0,15)
  | 0, true => (0,16)
  | 1, false => (0,9)
  | 1, true => (0,7)
  | 2, false => (2,195)
  | 2, true => (2,107)
  | 3, false => (0,0)
  | 3, true => (2,0)
  | 4, false => (0,2)
  | 4, true => (0,43)
  | 5, false => (0,51)
  | 5, true => (0,5)
  | 6, false => (0,12)
  | 6, true => (0,11)
  | 7, false => (0,32)
  | 7, true => (0,13)
  | 8, false => (0,14)
  | 8, true => (0,3)
  | 9, false => (2,103)
  | 9, true => (2,10)
  | 10, false => (0,17)
  | 10, true => (0,38)
  | 11, false => (0,24)
  | 11, true => (0,4)
  | 12, false => (0,6)
  | 12, true => (0,10)
  | 13, false => (1,30)
  | 13, true => (0,18)
  | 14, false => (0,40)
  | 14, true => (0,1)
  | 15, false => (2,9)
  | 15, true => (2,1)
  | _, false => (2,11)
  | _, true => (2,106)

def check (j : Fin 17) (b : Bool) : Bool :=
  let w := witness j b
  match iterate machine (window w.1) w.2 with
  | none => false
  | some z => decide (z.s=j ∧ z.here=b ∧ ¬flag (view z))

theorem table : ∀ j b, check j b=true := by decide +kernel

theorem allPairs (v : Visits c (lane 26 [])) (j : Fin 17) (b : Bool) :
    ∃ t z, run machine c t=some z ∧ z.1=j ∧ z.2 0=b ∧ ¬flag z := by
  obtain ⟨u,h⟩ := windows v (witness j b).1
  have ok := table j b
  unfold check at ok
  dsimp only at ok
  cases e : iterate machine (window (witness j b).1) (witness j b).2 with
  | none => rw [e] at ok; contradiction
  | some z =>
    rw [e] at ok
    refine ⟨u+(witness j b).2,view z,?_,of_decide_eq_true ok⟩
    rw [run_add,h]
    exact iterate_sound e

/-- A rule that reads only the state and scanned bit and never fires
outside the cycle cannot fire at all. -/
theorem needNeighbor (v : Visits c (lane 26 [])) (stop : Fin 17 → Bool → Prop)
    (safe : ∀ t z, run machine c t=some z → stop z.1 (z.2 0) → flag z) :
    ∀ j b, ¬stop j b := by
  intro j b yes
  obtain ⟨u,z,h,hj,hb,off⟩ := allPairs v j b
  exact off (safe u z h (by rwa [hj,hb]))

end TM17.Next.Touch
#print axioms TM17.Next.Touch.small
#print axioms TM17.Next.Touch.allPairs
#print axioms TM17.Next.Touch.needNeighbor
