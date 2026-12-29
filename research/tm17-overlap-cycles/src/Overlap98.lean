import OverlapRun
/-! The two right-composite branches of the first nontrivial row. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
namespace TM17.Overlap

theorem extend {t u : ℕ} {y z : Tape 17}
    (g : run board (view seed) t=some (view y)) (h : Go board u y z) :
    run board (view seed) (t+u)=some (view z) := by
  rw [run_add,g]
  exact iterate_sound h

theorem at89 : run board (view seed) 11461844=some (view (pair 89 9 [] [])) := by
  have g := (((((leftComposite (by decide : 3≤95) (by decide) (by decide : 2≤3) [] []).plus
    (leftComposite (by decide : 3≤94) (by decide) (by decide : 2≤4) [] [])).plus
    (leftComposite (by decide : 3≤93) (by decide) (by decide : 2≤5) [] [])).plus
    (leftComposite (by decide : 3≤92) (by decide) (by decide : 2≤6) [] [])).plus
    (leftComposite (by decide : 3≤91) (by decide) (by decide : 2≤7) [] [])).plus
    (leftComposite (by decide : 3≤90) (by decide) (by decide : 2≤8) [] [])
  rw [show 11461844=10142650+1319194 by decide]
  exact extend row98 (g.time (by decide +kernel))

theorem at86 : run board (view seed) 11869117=some (view (pair 86 12 [] [])) := by
  have g := rightComposite (by decide : 5≤89) (by decide) (by decide : 2≤9) (by decide) [] []
  rw [show 11869117=11461844+407273 by decide]
  exact extend at89 (g.time (by decide +kernel))

theorem at83 : run board (view seed) 12332096=some (view (pair 83 15 [] [])) := by
  have g := ((leftComposite (by decide : 3≤86) (by decide) (by decide : 2≤12) [] []).plus
    (leftComposite (by decide : 3≤85) (by decide) (by decide : 2≤13) [] [])).plus
    (leftComposite (by decide : 3≤84) (by decide) (by decide : 2≤14) [] [])
  rw [show 12332096=11869117+462979 by decide]
  exact extend at86 (g.time (by decide +kernel))

theorem at80 : run board (view seed) 12664723=some (view (pair 80 18 [] [])) := by
  have g := rightComposite (by decide : 5≤83) (by decide) (by decide : 2≤15) (by decide) [] []
  rw [show 12664723=12332096+332627 by decide]
  exact extend at83 (g.time (by decide +kernel))

theorem at79 : run board (view seed) 12756732=some (view (pair 79 19 [] [])) := by
  have g := leftComposite (by decide : 3≤80) (by decide) (by decide : 2≤18) [] []
  rw [show 12756732=12664723+92009 by decide]
  exact extend at80 (g.time (by decide +kernel))

theorem row100 : run board (view seed) 13107240=some (view (row 100 [] [])) := by
  rw [show 13107240=80+blockTime 6 47 by decide +kernel]
  exact progress 47 (by decide)

end TM17.Overlap
#print axioms TM17.Overlap.at89
#print axioms TM17.Overlap.at86
#print axioms TM17.Overlap.at83
#print axioms TM17.Overlap.at80
#print axioms TM17.Overlap.at79
#print axioms TM17.Overlap.row100
