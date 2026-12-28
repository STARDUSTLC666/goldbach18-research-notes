import Orbit17
/-! Generated from genFinite.py. Each segment has a certified endpoint.
No first-visit or bound on the number of visits is assumed. -/
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
namespace TM17.Split.Orbit
open TM17.Guard

private def f0 : Tape 17 := R 14 (zero 1 (one 6 (zero 1 (one 8 (zero 9 []))))) (zero 17 [])
private def f1 : Tape 17 := R 1 (one 6 (zero 1 (one 8 (zero 9 [])))) (zero 18 [])
private def f2 : Tape 17 := R 4 (one 5 (zero 1 (one 8 (zero 9 [])))) (one 1 (zero 18 []))
private theorem g1 : Go (table none) 1 f1 f2 := by
  unfold Go
  decide +kernel

theorem safe0LB : Safe (some (false,false,1)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (false,false,1))) (x := f0) (y := f1) rfl (-6) (by decide))
  apply ahead (quiet (some (false,false,1)) g1)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))
private def f3 : Tape 17 := R 2 (one 6 (zero 1 (one 8 (zero 9 [])))) (zero 18 [])
private def f4 : Tape 17 := R 10 (one 5 (zero 9 [])) (zero 2 (one 9 (zero 17 [])))
private theorem g3 : Go (table none) 300 f3 f4 := by
  unfold Go
  decide +kernel
private def f5 : Tape 17 := R 13 (zero 3 (one 3 (zero 1 (one 4 (zero 9 []))))) (one 4 (zero 18 []))
private theorem g4 : Go (table none) 300 f4 f5 := by
  unfold Go
  decide +kernel
private def f6 : Tape 17 := R 1 (zero 9 (one 2 (zero 1 (one 3 (zero 9 []))))) (one 1 (zero 17 []))
private theorem g5 : Go (table none) 300 f5 f6 := by
  unfold Go
  decide +kernel
private def f7 : Tape 17 := R 0 (one 1 (zero 1 (one 3 (zero 9 [])))) (one 4 (zero 1 (one 1 (zero 1 (one 4 (zero 17 []))))))
private theorem g6 : Go (table none) 300 f6 f7 := by
  unfold Go
  decide +kernel
private def f8 : Tape 17 := R 6 (one 1 (zero 4 (one 4 (zero 1 (one 3 (zero 9 [])))))) (zero 2 (one 1 (zero 17 [])))
private theorem g7 : Go (table none) 300 f7 f8 := by
  unfold Go
  decide +kernel
private def f9 : Tape 17 := R 4 (one 1 (zero 4 (one 6 (zero 1 (one 3 (zero 9 [])))))) (zero 18 [])
private theorem g8 : Go (table none) 300 f8 f9 := by
  unfold Go
  decide +kernel
private def f10 : Tape 17 := R 14 (zero 1 (one 12 (zero 1 (one 3 (zero 9 []))))) (zero 16 [])
private theorem g9 : Go (table none) 136 f9 f10 := by
  unfold Go
  decide +kernel
private def f11 : Tape 17 := R 2 (one 12 (zero 1 (one 3 (zero 9 [])))) (zero 17 [])
private def f12 : Tape 17 := R 4 (one 1 (zero 9 [])) (one 1 (zero 1 (one 14 (zero 16 []))))
private theorem g11 : Go (table none) 217 f11 f12 := by
  unfold Go
  decide +kernel

theorem safe0LC : Safe (some (false,false,2)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (false,false,2))) (x := f0) (y := f3) rfl (-6) (by decide))
  apply ahead (quiet (some (false,false,2)) g3)
  apply ahead (quiet (some (false,false,2)) g4)
  apply ahead (quiet (some (false,false,2)) g5)
  apply ahead (quiet (some (false,false,2)) g6)
  apply ahead (quiet (some (false,false,2)) g7)
  apply ahead (quiet (some (false,false,2)) g8)
  apply ahead (quiet (some (false,false,2)) g9)
  apply ahead (atom (o := (some (false,false,2))) (x := f10) (y := f11) rfl (-6) (by decide))
  apply ahead (quiet (some (false,false,2)) g11)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))
private def f13 : Tape 17 := R 9 (one 6 (zero 1 (one 8 (zero 9 [])))) (zero 18 [])

theorem safe0LJ : Safe (some (false,false,9)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (false,false,9))) (x := f0) (y := f13) rfl (-6) (by decide))
  exact drift _ rfl rfl (allZero_zero 17 allZero_nil)
private def f14 : Tape 17 := R 15 (one 6 (zero 1 (one 8 (zero 9 [])))) (zero 18 [])
private def f15 : Tape 17 := R 16 (one 6 (zero 1 (one 8 (zero 9 [])))) (zero 18 [])
private theorem g14 : Go (table none) 2 f14 f15 := by
  unfold Go
  decide +kernel
private def f16 : Tape 17 := R 0 (zero 1 (one 6 (zero 9 []))) (one 2 (zero 1 (one 3 (zero 1 (one 1 (zero 18 []))))))
private theorem g15 : Go (table none) 300 f15 f16 := by
  unfold Go
  decide +kernel
private def f17 : Tape 17 := R 14 (zero 1 (one 8 (zero 1 (one 6 (zero 9 []))))) (zero 17 [])
private theorem g16 : Go (table none) 265 f16 f17 := by
  unfold Go
  decide +kernel
private def f18 : Tape 17 := R 15 (one 8 (zero 1 (one 6 (zero 9 [])))) (zero 18 [])
private def f19 : Tape 17 := R 16 (one 8 (zero 1 (one 6 (zero 9 [])))) (zero 18 [])
private theorem g18 : Go (table none) 2 f18 f19 := by
  unfold Go
  decide +kernel
private def f20 : Tape 17 := R 7 (one 4 (zero 1 (one 4 (zero 9 [])))) (one 1 (zero 1 (one 3 (zero 19 []))))
private theorem g19 : Go (table none) 300 f19 f20 := by
  unfold Go
  decide +kernel
private def f21 : Tape 17 := R 6 (zero 1 (one 1 (zero 1 (one 2 (zero 1 (one 3 (zero 9 []))))))) (zero 1 (one 3 (zero 1 (one 1 (zero 18 [])))))
private theorem g20 : Go (table none) 300 f20 f21 := by
  unfold Go
  decide +kernel
private def f22 : Tape 17 := R 4 (one 1 (zero 9 [])) (one 1 (zero 1 (one 12 (zero 18 []))))
private theorem g21 : Go (table none) 206 f21 f22 := by
  unfold Go
  decide +kernel

theorem safe0LP : Safe (some (false,false,15)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (false,false,15))) (x := f0) (y := f14) rfl (-6) (by decide))
  apply ahead (quiet (some (false,false,15)) g14)
  apply ahead (quiet (some (false,false,15)) g15)
  apply ahead (quiet (some (false,false,15)) g16)
  apply ahead (atom (o := (some (false,false,15))) (x := f17) (y := f18) rfl (-6) (by decide))
  apply ahead (quiet (some (false,false,15)) g18)
  apply ahead (quiet (some (false,false,15)) g19)
  apply ahead (quiet (some (false,false,15)) g20)
  apply ahead (quiet (some (false,false,15)) g21)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))

theorem safe0LQ : Safe (some (false,false,16)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (false,false,16))) (x := f0) (y := f15) rfl (-6) (by decide))
  apply ahead (quiet (some (false,false,16)) g15)
  apply ahead (quiet (some (false,false,16)) g16)
  apply ahead (atom (o := (some (false,false,16))) (x := f17) (y := f19) rfl (-6) (by decide))
  apply ahead (quiet (some (false,false,16)) g19)
  apply ahead (quiet (some (false,false,16)) g20)
  apply ahead (quiet (some (false,false,16)) g21)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))
private def f23 : Tape 17 := R 4 (zero 2 (one 6 (zero 1 (one 8 (zero 9 []))))) (zero 16 [])
private def f24 : Tape 17 := R 6 (zero 1 (one 6 (zero 1 (one 8 (zero 9 []))))) (zero 17 [])
private theorem g23 : Go (table none) 1 f23 f24 := by
  unfold Go
  decide +kernel
private def f25 : Tape 17 := R 6 (one 6 (zero 1 (one 8 (zero 9 [])))) (zero 1 (one 1 (zero 16 [])))
private theorem g24 : Go (table none) 1 f24 f25 := by
  unfold Go
  decide +kernel
private def f26 : Tape 17 := R 15 (one 6 (zero 1 (one 8 (zero 9 [])))) (one 3 (zero 15 []))
private theorem g25 : Go (table none) 160 f25 f26 := by
  unfold Go
  decide +kernel
private def f27 : Tape 17 := R 5 (zero 1 (one 1 (zero 1 (one 1 (zero 1 (one 6 (zero 9 []))))))) (one 6 (zero 16 []))
private theorem g26 : Go (table none) 300 f26 f27 := by
  unfold Go
  decide +kernel
private def f28 : Tape 17 := R 15 (zero 8 []) (zero 1 (one 5 (zero 1 (one 12 (zero 15 [])))))
private theorem g27 : Go (table none) 300 f27 f28 := by
  unfold Go
  decide +kernel
private def f29 : Tape 17 := R 6 (one 6 (zero 1 (one 4 (zero 9 [])))) (zero 1 (one 5 (zero 16 [])))
private theorem g28 : Go (table none) 300 f28 f29 := by
  unfold Go
  decide +kernel
private def f30 : Tape 17 := R 5 (zero 10 (one 1 (zero 1 (one 1 (zero 1 (one 3 (zero 9 []))))))) (zero 16 [])
private theorem g29 : Go (table none) 300 f29 f30 := by
  unfold Go
  decide +kernel
private def f31 : Tape 17 := R 0 (one 1 (zero 1 (one 3 (zero 9 [])))) (one 4 (zero 1 (one 3 (zero 1 (one 4 (zero 15 []))))))
private theorem g30 : Go (table none) 300 f30 f31 := by
  unfold Go
  decide +kernel
private def f32 : Tape 17 := R 5 (one 1 (zero 2 (one 6 (zero 1 (one 3 (zero 9 [])))))) (one 3 (zero 1 (one 1 (zero 15 []))))
private theorem g31 : Go (table none) 300 f31 f32 := by
  unfold Go
  decide +kernel
private def f33 : Tape 17 := R 0 (one 3 (zero 1 (one 3 (zero 9 [])))) (one 6 (zero 1 (one 3 (zero 16 []))))
private theorem g32 : Go (table none) 300 f32 f33 := by
  unfold Go
  decide +kernel
private def f34 : Tape 17 := R 4 (zero 1 (one 1 (zero 6 (one 5 (zero 1 (one 3 (zero 9 []))))))) (zero 16 [])
private theorem g33 : Go (table none) 300 f33 f34 := by
  unfold Go
  decide +kernel
private def f35 : Tape 17 := R 7 (zero 2 (one 3 (zero 1 (one 3 (zero 9 []))))) (zero 1 (one 6 (zero 17 [])))
private theorem g34 : Go (table none) 300 f34 f35 := by
  unfold Go
  decide +kernel
private def f36 : Tape 17 := R 14 (zero 1 (one 14 (zero 1 (one 3 (zero 9 []))))) (zero 14 [])
private theorem g35 : Go (table none) 80 f35 f36 := by
  unfold Go
  decide +kernel
private def f37 : Tape 17 := R 4 (zero 2 (one 14 (zero 1 (one 3 (zero 9 []))))) (zero 13 [])
private def f38 : Tape 17 := R 6 (zero 1 (one 14 (zero 1 (one 3 (zero 9 []))))) (zero 14 [])
private theorem g37 : Go (table none) 1 f37 f38 := by
  unfold Go
  decide +kernel
private def f39 : Tape 17 := R 6 (one 14 (zero 1 (one 3 (zero 9 [])))) (zero 1 (one 1 (zero 13 [])))
private theorem g38 : Go (table none) 1 f38 f39 := by
  unfold Go
  decide +kernel
private def f40 : Tape 17 := R 1 (zero 2 (one 15 (zero 1 (one 3 (zero 9 []))))) (zero 12 [])
private theorem g39 : Go (table none) 293 f39 f40 := by
  unfold Go
  decide +kernel
private def f41 : Tape 17 := R 7 (one 1 (zero 1 (one 3 (zero 9 [])))) (zero 1 (one 12 (zero 2 (one 1 (zero 12 [])))))
private theorem g40 : Go (table none) 300 f40 f41 := by
  unfold Go
  decide +kernel
private def f42 : Tape 17 := R 4 (one 1 (zero 9 [])) (one 1 (zero 1 (one 18 (zero 12 []))))
private theorem g41 : Go (table none) 50 f41 f42 := by
  unfold Go
  decide +kernel

theorem safe0RE : Safe (some (false,true,4)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (false,true,4))) (x := f0) (y := f23) rfl (-6) (by decide))
  apply ahead (quiet (some (false,true,4)) g23)
  apply ahead (quiet (some (false,true,4)) g24)
  apply ahead (quiet (some (false,true,4)) g25)
  apply ahead (quiet (some (false,true,4)) g26)
  apply ahead (quiet (some (false,true,4)) g27)
  apply ahead (quiet (some (false,true,4)) g28)
  apply ahead (quiet (some (false,true,4)) g29)
  apply ahead (quiet (some (false,true,4)) g30)
  apply ahead (quiet (some (false,true,4)) g31)
  apply ahead (quiet (some (false,true,4)) g32)
  apply ahead (quiet (some (false,true,4)) g33)
  apply ahead (quiet (some (false,true,4)) g34)
  apply ahead (quiet (some (false,true,4)) g35)
  apply ahead (atom (o := (some (false,true,4))) (x := f36) (y := f37) rfl (-6) (by decide))
  apply ahead (quiet (some (false,true,4)) g37)
  apply ahead (quiet (some (false,true,4)) g38)
  apply ahead (quiet (some (false,true,4)) g39)
  apply ahead (quiet (some (false,true,4)) g40)
  apply ahead (quiet (some (false,true,4)) g41)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))
private def f43 : Tape 17 := R 5 (zero 2 (one 6 (zero 1 (one 8 (zero 9 []))))) (zero 16 [])
private theorem g43 : Go (table none) 70 f43 f26 := by
  unfold Go
  decide +kernel
private def f44 : Tape 17 := R 5 (zero 2 (one 14 (zero 1 (one 3 (zero 9 []))))) (zero 13 [])
private theorem g44 : Go (table none) 295 f44 f40 := by
  unfold Go
  decide +kernel

theorem safe0RF : Safe (some (false,true,5)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (false,true,5))) (x := f0) (y := f43) rfl (-6) (by decide))
  apply ahead (quiet (some (false,true,5)) g43)
  apply ahead (quiet (some (false,true,5)) g26)
  apply ahead (quiet (some (false,true,5)) g27)
  apply ahead (quiet (some (false,true,5)) g28)
  apply ahead (quiet (some (false,true,5)) g29)
  apply ahead (quiet (some (false,true,5)) g30)
  apply ahead (quiet (some (false,true,5)) g31)
  apply ahead (quiet (some (false,true,5)) g32)
  apply ahead (quiet (some (false,true,5)) g33)
  apply ahead (quiet (some (false,true,5)) g34)
  apply ahead (quiet (some (false,true,5)) g35)
  apply ahead (atom (o := (some (false,true,5))) (x := f36) (y := f44) rfl (-6) (by decide))
  apply ahead (quiet (some (false,true,5)) g44)
  apply ahead (quiet (some (false,true,5)) g40)
  apply ahead (quiet (some (false,true,5)) g41)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))
private def f45 : Tape 17 := R 6 (zero 2 (one 6 (zero 1 (one 8 (zero 9 []))))) (zero 16 [])
private def f46 : Tape 17 := R 1 (zero 3 (one 7 (zero 1 (one 8 (zero 9 []))))) (zero 14 [])
private theorem g45 : Go (table none) 78 f45 f46 := by
  unfold Go
  decide +kernel
private def f47 : Tape 17 := R 15 (one 7 (zero 1 (one 8 (zero 9 [])))) (one 3 (zero 14 []))
private theorem g46 : Go (table none) 91 f46 f47 := by
  unfold Go
  decide +kernel
private def f48 : Tape 17 := R 7 (one 1 (zero 1 (one 6 (zero 9 [])))) (one 1 (zero 1 (one 8 (zero 15 []))))
private theorem g47 : Go (table none) 300 f47 f48 := by
  unfold Go
  decide +kernel
private def f49 : Tape 17 := R 5 (one 1 (zero 2 (one 4 (zero 1 (one 6 (zero 9 [])))))) (one 3 (zero 1 (one 1 (zero 14 []))))
private theorem g48 : Go (table none) 300 f48 f49 := by
  unfold Go
  decide +kernel
private def f50 : Tape 17 := R 4 (zero 2 (one 1 (zero 6 (one 2 (zero 1 (one 6 (zero 9 []))))))) (zero 15 [])
private theorem g49 : Go (table none) 300 f49 f50 := by
  unfold Go
  decide +kernel
private def f51 : Tape 17 := R 4 (one 1 (zero 6 (one 4 (zero 1 (one 6 (zero 9 [])))))) (zero 15 [])
private theorem g50 : Go (table none) 300 f50 f51 := by
  unfold Go
  decide +kernel
private def f52 : Tape 17 := R 14 (zero 1 (one 12 (zero 1 (one 6 (zero 9 []))))) (zero 13 [])
private theorem g51 : Go (table none) 98 f51 f52 := by
  unfold Go
  decide +kernel
private def f53 : Tape 17 := R 6 (zero 2 (one 12 (zero 1 (one 6 (zero 9 []))))) (zero 12 [])
private def f54 : Tape 17 := R 1 (zero 1 (one 13 (zero 1 (one 6 (zero 9 []))))) (one 2 (zero 10 []))
private theorem g53 : Go (table none) 234 f53 f54 := by
  unfold Go
  decide +kernel
private def f55 : Tape 17 := R 15 (one 13 (zero 1 (one 6 (zero 9 [])))) (one 3 (zero 10 []))
private theorem g54 : Go (table none) 259 f54 f55 := by
  unfold Go
  decide +kernel
private def f56 : Tape 17 := R 5 (zero 9 (one 1 (zero 2 (one 1 (zero 1 (one 4 (zero 9 []))))))) (one 3 (zero 1 (one 1 (zero 10 []))))
private theorem g55 : Go (table none) 300 f55 f56 := by
  unfold Go
  decide +kernel
private def f57 : Tape 17 := R 0 (one 1 (zero 1 (one 4 (zero 9 [])))) (one 4 (zero 1 (one 7 (zero 1 (one 4 (zero 10 []))))))
private theorem g56 : Go (table none) 300 f56 f57 := by
  unfold Go
  decide +kernel
private def f58 : Tape 17 := R 11 (zero 1 (one 2 (zero 1 (one 4 (zero 9 []))))) (one 4 (zero 1 (one 5 (zero 1 (one 4 (zero 10 []))))))
private theorem g57 : Go (table none) 300 f57 f58 := by
  unfold Go
  decide +kernel
private def f59 : Tape 17 := R 5 (zero 5 (one 1 (zero 2 (one 7 (zero 1 (one 4 (zero 9 []))))))) (one 1 (zero 1 (one 1 (zero 10 []))))
private theorem g58 : Go (table none) 300 f58 f59 := by
  unfold Go
  decide +kernel
private def f60 : Tape 17 := R 11 (one 3 (zero 1 (one 4 (zero 9 [])))) (one 7 (zero 2 (one 6 (zero 10 []))))
private theorem g59 : Go (table none) 300 f59 f60 := by
  unfold Go
  decide +kernel
private def f61 : Tape 17 := R 7 (one 3 (zero 1 (one 4 (zero 9 [])))) (zero 1 (one 7 (zero 1 (one 3 (zero 1 (one 2 (zero 10 [])))))))
private theorem g60 : Go (table none) 300 f60 f61 := by
  unfold Go
  decide +kernel
private def f62 : Tape 17 := R 7 (zero 9 (one 2 (zero 1 (one 4 (zero 9 []))))) (zero 2 (one 4 (zero 11 [])))
private theorem g61 : Go (table none) 300 f61 f62 := by
  unfold Go
  decide +kernel
private def f63 : Tape 17 := R 5 (zero 1 (one 1 (zero 11 (one 2 (zero 1 (one 4 (zero 9 []))))))) (zero 1 (one 2 (zero 10 [])))
private theorem g62 : Go (table none) 300 f62 f63 := by
  unfold Go
  decide +kernel
private def f64 : Tape 17 := R 12 (one 1 (zero 11 (one 3 (zero 1 (one 4 (zero 9 [])))))) (zero 1 (one 2 (zero 10 [])))
private theorem g63 : Go (table none) 300 f63 f64 := by
  unfold Go
  decide +kernel
private def f65 : Tape 17 := R 7 (zero 8 (one 5 (zero 1 (one 4 (zero 9 []))))) (zero 1 (one 1 (zero 1 (one 1 (zero 11 [])))))
private theorem g64 : Go (table none) 300 f64 f65 := by
  unfold Go
  decide +kernel
private def f66 : Tape 17 := R 1 (one 1 (zero 8 (one 8 (zero 1 (one 4 (zero 9 [])))))) (one 1 (zero 10 []))
private theorem g65 : Go (table none) 300 f65 f66 := by
  unfold Go
  decide +kernel
private def f67 : Tape 17 := R 14 (zero 1 (one 18 (zero 1 (one 4 (zero 9 []))))) (zero 9 [])
private theorem g66 : Go (table none) 264 f66 f67 := by
  unfold Go
  decide +kernel
private def f68 : Tape 17 := R 6 (zero 2 (one 18 (zero 1 (one 4 (zero 9 []))))) (zero 8 [])
private def f69 : Tape 17 := R 11 (zero 12 (one 4 (zero 1 (one 4 (zero 9 []))))) (one 1 (zero 1 (one 3 (zero 7 []))))
private theorem g68 : Go (table none) 300 f68 f69 := by
  unfold Go
  decide +kernel
private def f70 : Tape 17 := R 1 (zero 3 (one 19 (zero 1 (one 4 (zero 9 []))))) (zero 6 [])
private theorem g69 : Go (table none) 168 f69 f70 := by
  unfold Go
  decide +kernel
private def f71 : Tape 17 := R 7 (zero 11 (one 5 (zero 1 (one 4 (zero 9 []))))) (zero 1 (one 1 (zero 1 (one 1 (zero 1 (one 1 (zero 6 [])))))))
private theorem g70 : Go (table none) 300 f70 f71 := by
  unfold Go
  decide +kernel
private def f72 : Tape 17 := R 15 (one 19 (zero 1 (one 4 (zero 9 [])))) (one 3 (zero 6 []))
private theorem g71 : Go (table none) 195 f71 f72 := by
  unfold Go
  decide +kernel
private def f73 : Tape 17 := R 15 (one 15 (zero 1 (one 4 (zero 9 [])))) (one 7 (zero 6 []))
private theorem g72 : Go (table none) 4 f72 f73 := by
  unfold Go
  decide +kernel
private def f74 : Tape 17 := R 6 (zero 6 (one 1 (zero 2 (one 1 (zero 1 (one 3 (zero 9 []))))))) (zero 1 (one 9 (zero 1 (one 2 (zero 6 [])))))
private theorem g73 : Go (table none) 300 f73 f74 := by
  unfold Go
  decide +kernel
private def f75 : Tape 17 := R 7 (one 2 (zero 1 (one 3 (zero 9 [])))) (one 3 (zero 1 (one 14 (zero 1 (one 2 (zero 6 []))))))
private theorem g74 : Go (table none) 300 f74 f75 := by
  unfold Go
  decide +kernel
private def f76 : Tape 17 := R 6 (zero 5 (one 1 (zero 1 (one 3 (zero 9 []))))) (one 11 (zero 1 (one 5 (zero 6 []))))
private theorem g75 : Go (table none) 300 f75 f76 := by
  unfold Go
  decide +kernel
private def f77 : Tape 17 := R 8 (one 6 (zero 1 (one 3 (zero 9 [])))) (one 2 (zero 1 (one 13 (zero 7 []))))
private theorem g76 : Go (table none) 300 f76 f77 := by
  unfold Go
  decide +kernel
private def f78 : Tape 17 := R 7 (one 8 (zero 1 (one 3 (zero 9 [])))) (zero 2 (one 11 (zero 1 (one 1 (zero 6 [])))))
private theorem g77 : Go (table none) 300 f77 f78 := by
  unfold Go
  decide +kernel
private def f79 : Tape 17 := R 5 (zero 9 (one 1 (zero 2 (one 8 (zero 1 (one 3 (zero 9 []))))))) (one 1 (zero 1 (one 1 (zero 6 []))))
private theorem g78 : Go (table none) 300 f78 f79 := by
  unfold Go
  decide +kernel
private def f80 : Tape 17 := R 6 (zero 6 (one 1 (zero 2 (one 9 (zero 1 (one 3 (zero 9 []))))))) (zero 1 (one 1 (zero 1 (one 2 (zero 6 [])))))
private theorem g79 : Go (table none) 300 f79 f80 := by
  unfold Go
  decide +kernel
private def f81 : Tape 17 := R 4 (one 1 (zero 9 [])) (one 1 (zero 1 (one 24 (zero 6 []))))
private theorem g80 : Go (table none) 269 f80 f81 := by
  unfold Go
  decide +kernel

theorem safe0RG : Safe (some (false,true,6)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (false,true,6))) (x := f0) (y := f45) rfl (-6) (by decide))
  apply ahead (quiet (some (false,true,6)) g45)
  apply ahead (quiet (some (false,true,6)) g46)
  apply ahead (quiet (some (false,true,6)) g47)
  apply ahead (quiet (some (false,true,6)) g48)
  apply ahead (quiet (some (false,true,6)) g49)
  apply ahead (quiet (some (false,true,6)) g50)
  apply ahead (quiet (some (false,true,6)) g51)
  apply ahead (atom (o := (some (false,true,6))) (x := f52) (y := f53) rfl (-6) (by decide))
  apply ahead (quiet (some (false,true,6)) g53)
  apply ahead (quiet (some (false,true,6)) g54)
  apply ahead (quiet (some (false,true,6)) g55)
  apply ahead (quiet (some (false,true,6)) g56)
  apply ahead (quiet (some (false,true,6)) g57)
  apply ahead (quiet (some (false,true,6)) g58)
  apply ahead (quiet (some (false,true,6)) g59)
  apply ahead (quiet (some (false,true,6)) g60)
  apply ahead (quiet (some (false,true,6)) g61)
  apply ahead (quiet (some (false,true,6)) g62)
  apply ahead (quiet (some (false,true,6)) g63)
  apply ahead (quiet (some (false,true,6)) g64)
  apply ahead (quiet (some (false,true,6)) g65)
  apply ahead (quiet (some (false,true,6)) g66)
  apply ahead (atom (o := (some (false,true,6))) (x := f67) (y := f68) rfl (-6) (by decide))
  apply ahead (quiet (some (false,true,6)) g68)
  apply ahead (quiet (some (false,true,6)) g69)
  apply ahead (quiet (some (false,true,6)) g70)
  apply ahead (quiet (some (false,true,6)) g71)
  apply ahead (quiet (some (false,true,6)) g72)
  apply ahead (quiet (some (false,true,6)) g73)
  apply ahead (quiet (some (false,true,6)) g74)
  apply ahead (quiet (some (false,true,6)) g75)
  apply ahead (quiet (some (false,true,6)) g76)
  apply ahead (quiet (some (false,true,6)) g77)
  apply ahead (quiet (some (false,true,6)) g78)
  apply ahead (quiet (some (false,true,6)) g79)
  apply ahead (quiet (some (false,true,6)) g80)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))
private def f82 : Tape 17 := R 9 (zero 2 (one 6 (zero 1 (one 8 (zero 9 []))))) (zero 16 [])

theorem safe0RJ : Safe (some (false,true,9)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (false,true,9))) (x := f0) (y := f82) rfl (-6) (by decide))
  exact drift _ rfl rfl (allZero_zero 15 allZero_nil)
private def f83 : Tape 17 := R 12 (zero 2 (one 6 (zero 1 (one 8 (zero 9 []))))) (zero 16 [])
private theorem g83 : Go (table none) 1 f83 f24 := by
  unfold Go
  decide +kernel
private def f84 : Tape 17 := R 12 (zero 2 (one 14 (zero 1 (one 3 (zero 9 []))))) (zero 13 [])
private theorem g84 : Go (table none) 1 f84 f38 := by
  unfold Go
  decide +kernel

theorem safe0RM : Safe (some (false,true,12)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (false,true,12))) (x := f0) (y := f83) rfl (-6) (by decide))
  apply ahead (quiet (some (false,true,12)) g83)
  apply ahead (quiet (some (false,true,12)) g24)
  apply ahead (quiet (some (false,true,12)) g25)
  apply ahead (quiet (some (false,true,12)) g26)
  apply ahead (quiet (some (false,true,12)) g27)
  apply ahead (quiet (some (false,true,12)) g28)
  apply ahead (quiet (some (false,true,12)) g29)
  apply ahead (quiet (some (false,true,12)) g30)
  apply ahead (quiet (some (false,true,12)) g31)
  apply ahead (quiet (some (false,true,12)) g32)
  apply ahead (quiet (some (false,true,12)) g33)
  apply ahead (quiet (some (false,true,12)) g34)
  apply ahead (quiet (some (false,true,12)) g35)
  apply ahead (atom (o := (some (false,true,12))) (x := f36) (y := f84) rfl (-6) (by decide))
  apply ahead (quiet (some (false,true,12)) g84)
  apply ahead (quiet (some (false,true,12)) g38)
  apply ahead (quiet (some (false,true,12)) g39)
  apply ahead (quiet (some (false,true,12)) g40)
  apply ahead (quiet (some (false,true,12)) g41)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))
private def f85 : Tape 17 := R 13 (zero 2 (one 6 (zero 1 (one 8 (zero 9 []))))) (zero 16 [])
private def f86 : Tape 17 := R 1 (zero 3 (one 6 (zero 1 (one 8 (zero 9 []))))) (zero 15 [])
private theorem g85 : Go (table none) 1 f85 f86 := by
  unfold Go
  decide +kernel
private theorem g86 : Go (table none) 1 f86 f23 := by
  unfold Go
  decide +kernel
private def f87 : Tape 17 := R 13 (zero 2 (one 14 (zero 1 (one 3 (zero 9 []))))) (zero 13 [])
private def f88 : Tape 17 := R 1 (zero 3 (one 14 (zero 1 (one 3 (zero 9 []))))) (zero 12 [])
private theorem g87 : Go (table none) 1 f87 f88 := by
  unfold Go
  decide +kernel
private theorem g88 : Go (table none) 1 f88 f37 := by
  unfold Go
  decide +kernel

theorem safe0RN : Safe (some (false,true,13)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (false,true,13))) (x := f0) (y := f85) rfl (-6) (by decide))
  apply ahead (quiet (some (false,true,13)) g85)
  apply ahead (quiet (some (false,true,13)) g86)
  apply ahead (quiet (some (false,true,13)) g23)
  apply ahead (quiet (some (false,true,13)) g24)
  apply ahead (quiet (some (false,true,13)) g25)
  apply ahead (quiet (some (false,true,13)) g26)
  apply ahead (quiet (some (false,true,13)) g27)
  apply ahead (quiet (some (false,true,13)) g28)
  apply ahead (quiet (some (false,true,13)) g29)
  apply ahead (quiet (some (false,true,13)) g30)
  apply ahead (quiet (some (false,true,13)) g31)
  apply ahead (quiet (some (false,true,13)) g32)
  apply ahead (quiet (some (false,true,13)) g33)
  apply ahead (quiet (some (false,true,13)) g34)
  apply ahead (quiet (some (false,true,13)) g35)
  apply ahead (atom (o := (some (false,true,13))) (x := f36) (y := f87) rfl (-6) (by decide))
  apply ahead (quiet (some (false,true,13)) g87)
  apply ahead (quiet (some (false,true,13)) g88)
  apply ahead (quiet (some (false,true,13)) g37)
  apply ahead (quiet (some (false,true,13)) g38)
  apply ahead (quiet (some (false,true,13)) g39)
  apply ahead (quiet (some (false,true,13)) g40)
  apply ahead (quiet (some (false,true,13)) g41)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))
private def f89 : Tape 17 := R 15 (zero 2 (one 6 (zero 1 (one 8 (zero 9 []))))) (zero 16 [])
private def f90 : Tape 17 := R 9 (zero 1 (one 6 (zero 1 (one 8 (zero 9 []))))) (zero 17 [])
private theorem g89 : Go (table none) 1 f89 f90 := by
  unfold Go
  decide +kernel

theorem safe0RP : Safe (some (false,true,15)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (false,true,15))) (x := f0) (y := f89) rfl (-6) (by decide))
  apply ahead (quiet (some (false,true,15)) g89)
  exact drift _ rfl rfl (allZero_zero 16 allZero_nil)
private def f91 : Tape 17 := R 16 (zero 2 (one 6 (zero 1 (one 8 (zero 9 []))))) (zero 16 [])
private theorem g91 : Go (table none) 2 f91 f13 := by
  unfold Go
  decide +kernel

theorem safe0RQ : Safe (some (false,true,16)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (false,true,16))) (x := f0) (y := f91) rfl (-6) (by decide))
  apply ahead (quiet (some (false,true,16)) g91)
  exact drift _ rfl rfl (allZero_zero 17 allZero_nil)
private def f92 : Tape 17 := R 1 (one 6 (zero 1 (one 8 (zero 9 [])))) (zero 1 (one 1 (zero 16 [])))
private def f93 : Tape 17 := R 4 (one 5 (zero 1 (one 8 (zero 9 [])))) (one 1 (zero 1 (one 1 (zero 16 []))))
private theorem g92 : Go (table none) 1 f92 f93 := by
  unfold Go
  decide +kernel

theorem safe1LB : Safe (some (true,false,1)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (true,false,1))) (x := f0) (y := f92) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,1)) g92)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))
private def f94 : Tape 17 := R 2 (one 6 (zero 1 (one 8 (zero 9 [])))) (zero 1 (one 1 (zero 16 [])))
private def f95 : Tape 17 := R 14 (zero 1 (one 8 (zero 1 (one 8 (zero 9 []))))) (zero 15 [])
private theorem g94 : Go (table none) 219 f94 f95 := by
  unfold Go
  decide +kernel
private def f96 : Tape 17 := R 2 (one 8 (zero 1 (one 8 (zero 9 [])))) (zero 1 (one 1 (zero 14 [])))
private theorem g96 : Go (table none) 4 f96 f46 := by
  unfold Go
  decide +kernel
private def f97 : Tape 17 := R 2 (one 12 (zero 1 (one 6 (zero 9 [])))) (zero 1 (one 1 (zero 12 [])))
private def f98 : Tape 17 := R 1 (zero 3 (one 11 (zero 1 (one 6 (zero 9 []))))) (zero 12 [])
private theorem g97 : Go (table none) 4 f97 f98 := by
  unfold Go
  decide +kernel
private def f99 : Tape 17 := R 11 (one 4 (zero 1 (one 6 (zero 9 [])))) (one 7 (zero 1 (one 1 (zero 13 []))))
private theorem g98 : Go (table none) 300 f98 f99 := by
  unfold Go
  decide +kernel
private def f100 : Tape 17 := R 11 (zero 6 (one 2 (zero 1 (one 6 (zero 9 []))))) (one 4 (zero 14 []))
private theorem g99 : Go (table none) 300 f99 f100 := by
  unfold Go
  decide +kernel
private def f101 : Tape 17 := R 14 (zero 1 (one 14 (zero 1 (one 6 (zero 9 []))))) (zero 11 [])
private theorem g100 : Go (table none) 69 f100 f101 := by
  unfold Go
  decide +kernel
private def f102 : Tape 17 := R 2 (one 14 (zero 1 (one 6 (zero 9 [])))) (zero 1 (one 1 (zero 10 [])))
private theorem g102 : Go (table none) 2 f102 f54 := by
  unfold Go
  decide +kernel
private def f103 : Tape 17 := R 2 (one 18 (zero 1 (one 4 (zero 9 [])))) (zero 1 (one 1 (zero 8 [])))
private def f104 : Tape 17 := R 12 (zero 1 (one 1 (zero 13 (one 3 (zero 1 (one 4 (zero 9 []))))))) (zero 1 (one 1 (zero 8 [])))
private theorem g103 : Go (table none) 300 f103 f104 := by
  unfold Go
  decide +kernel
private def f105 : Tape 17 := R 11 (zero 9 (one 7 (zero 1 (one 4 (zero 9 []))))) (one 1 (zero 2 (one 1 (zero 8 []))))
private theorem g104 : Go (table none) 300 f104 f105 := by
  unfold Go
  decide +kernel
private def f106 : Tape 17 := R 7 (one 14 (zero 1 (one 4 (zero 9 [])))) (one 4 (zero 10 []))
private theorem g105 : Go (table none) 300 f105 f106 := by
  unfold Go
  decide +kernel
private def f107 : Tape 17 := R 11 (zero 1 (one 3 (zero 1 (one 4 (zero 9 []))))) (one 14 (zero 10 []))
private theorem g106 : Go (table none) 300 f106 f107 := by
  unfold Go
  decide +kernel
private def f108 : Tape 17 := R 14 (zero 1 (one 20 (zero 1 (one 4 (zero 9 []))))) (zero 7 [])
private theorem g107 : Go (table none) 143 f107 f108 := by
  unfold Go
  decide +kernel
private def f109 : Tape 17 := R 2 (one 20 (zero 1 (one 4 (zero 9 [])))) (zero 1 (one 1 (zero 6 [])))
private theorem g109 : Go (table none) 4 f109 f70 := by
  unfold Go
  decide +kernel

theorem safe1LC : Safe (some (true,false,2)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (true,false,2))) (x := f0) (y := f94) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,2)) g94)
  apply ahead (atom (o := (some (true,false,2))) (x := f95) (y := f96) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,2)) g96)
  apply ahead (quiet (some (true,false,2)) g46)
  apply ahead (quiet (some (true,false,2)) g47)
  apply ahead (quiet (some (true,false,2)) g48)
  apply ahead (quiet (some (true,false,2)) g49)
  apply ahead (quiet (some (true,false,2)) g50)
  apply ahead (quiet (some (true,false,2)) g51)
  apply ahead (atom (o := (some (true,false,2))) (x := f52) (y := f97) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,2)) g97)
  apply ahead (quiet (some (true,false,2)) g98)
  apply ahead (quiet (some (true,false,2)) g99)
  apply ahead (quiet (some (true,false,2)) g100)
  apply ahead (atom (o := (some (true,false,2))) (x := f101) (y := f102) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,2)) g102)
  apply ahead (quiet (some (true,false,2)) g54)
  apply ahead (quiet (some (true,false,2)) g55)
  apply ahead (quiet (some (true,false,2)) g56)
  apply ahead (quiet (some (true,false,2)) g57)
  apply ahead (quiet (some (true,false,2)) g58)
  apply ahead (quiet (some (true,false,2)) g59)
  apply ahead (quiet (some (true,false,2)) g60)
  apply ahead (quiet (some (true,false,2)) g61)
  apply ahead (quiet (some (true,false,2)) g62)
  apply ahead (quiet (some (true,false,2)) g63)
  apply ahead (quiet (some (true,false,2)) g64)
  apply ahead (quiet (some (true,false,2)) g65)
  apply ahead (quiet (some (true,false,2)) g66)
  apply ahead (atom (o := (some (true,false,2))) (x := f67) (y := f103) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,2)) g103)
  apply ahead (quiet (some (true,false,2)) g104)
  apply ahead (quiet (some (true,false,2)) g105)
  apply ahead (quiet (some (true,false,2)) g106)
  apply ahead (quiet (some (true,false,2)) g107)
  apply ahead (atom (o := (some (true,false,2))) (x := f108) (y := f109) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,2)) g109)
  apply ahead (quiet (some (true,false,2)) g70)
  apply ahead (quiet (some (true,false,2)) g71)
  apply ahead (quiet (some (true,false,2)) g72)
  apply ahead (quiet (some (true,false,2)) g73)
  apply ahead (quiet (some (true,false,2)) g74)
  apply ahead (quiet (some (true,false,2)) g75)
  apply ahead (quiet (some (true,false,2)) g76)
  apply ahead (quiet (some (true,false,2)) g77)
  apply ahead (quiet (some (true,false,2)) g78)
  apply ahead (quiet (some (true,false,2)) g79)
  apply ahead (quiet (some (true,false,2)) g80)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))
private def f110 : Tape 17 := R 4 (one 6 (zero 1 (one 8 (zero 9 [])))) (zero 1 (one 1 (zero 16 [])))
private def f111 : Tape 17 := R 6 (one 5 (zero 1 (one 8 (zero 9 [])))) (one 1 (zero 1 (one 1 (zero 16 []))))
private theorem g110 : Go (table none) 1 f110 f111 := by
  unfold Go
  decide +kernel
private def f112 : Tape 17 := R 10 (one 6 (zero 1 (one 8 (zero 9 [])))) (zero 1 (one 1 (zero 16 [])))
private theorem g111 : Go (table none) 65 f111 f112 := by
  unfold Go
  decide +kernel
private def f113 : Tape 17 := R 5 (zero 3 (one 1 (zero 1 (one 1 (zero 1 (one 6 (zero 9 []))))))) (one 3 (zero 17 []))
private theorem g112 : Go (table none) 300 f112 f113 := by
  unfold Go
  decide +kernel
private def f114 : Tape 17 := R 7 (zero 1 (one 1 (zero 1 (one 6 (zero 9 []))))) (zero 1 (one 3 (zero 2 (one 2 (zero 16 [])))))
private theorem g113 : Go (table none) 300 f113 f114 := by
  unfold Go
  decide +kernel
private def f115 : Tape 17 := R 11 (zero 2 (one 2 (zero 1 (one 4 (zero 9 []))))) (zero 1 (one 5 (zero 1 (one 1 (zero 16 [])))))
private theorem g114 : Go (table none) 300 f114 f115 := by
  unfold Go
  decide +kernel
private def f116 : Tape 17 := R 1 (one 1 (zero 4 (one 3 (zero 1 (one 4 (zero 9 [])))))) (one 4 (zero 16 []))
private theorem g115 : Go (table none) 300 f115 f116 := by
  unfold Go
  decide +kernel
private def f117 : Tape 17 := R 1 (one 1 (zero 6 (one 3 (zero 1 (one 4 (zero 9 [])))))) (one 2 (zero 16 []))
private theorem g116 : Go (table none) 300 f116 f117 := by
  unfold Go
  decide +kernel
private def f118 : Tape 17 := R 14 (zero 1 (one 12 (zero 1 (one 4 (zero 9 []))))) (zero 15 [])
private theorem g117 : Go (table none) 263 f117 f118 := by
  unfold Go
  decide +kernel
private def f119 : Tape 17 := R 4 (one 12 (zero 1 (one 4 (zero 9 [])))) (zero 1 (one 1 (zero 14 [])))
private def f120 : Tape 17 := R 6 (one 11 (zero 1 (one 4 (zero 9 [])))) (one 1 (zero 1 (one 1 (zero 14 []))))
private theorem g119 : Go (table none) 1 f119 f120 := by
  unfold Go
  decide +kernel
private def f121 : Tape 17 := R 10 (one 12 (zero 1 (one 4 (zero 9 [])))) (zero 1 (one 1 (zero 14 [])))
private theorem g120 : Go (table none) 215 f120 f121 := by
  unfold Go
  decide +kernel
private def f122 : Tape 17 := R 5 (zero 2 (one 1 (zero 3 (one 1 (zero 1 (one 3 (zero 9 []))))))) (one 5 (zero 1 (one 2 (zero 14 []))))
private theorem g121 : Go (table none) 300 f121 f122 := by
  unfold Go
  decide +kernel
private def f123 : Tape 17 := R 5 (zero 1 (one 1 (zero 1 (one 6 (zero 1 (one 3 (zero 9 []))))))) (one 5 (zero 15 []))
private theorem g122 : Go (table none) 300 f122 f123 := by
  unfold Go
  decide +kernel
private def f124 : Tape 17 := R 4 (one 1 (zero 9 [])) (one 1 (zero 1 (one 16 (zero 14 []))))
private theorem g123 : Go (table none) 144 f123 f124 := by
  unfold Go
  decide +kernel

theorem safe1LE : Safe (some (true,false,4)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (true,false,4))) (x := f0) (y := f110) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,4)) g110)
  apply ahead (quiet (some (true,false,4)) g111)
  apply ahead (quiet (some (true,false,4)) g112)
  apply ahead (quiet (some (true,false,4)) g113)
  apply ahead (quiet (some (true,false,4)) g114)
  apply ahead (quiet (some (true,false,4)) g115)
  apply ahead (quiet (some (true,false,4)) g116)
  apply ahead (quiet (some (true,false,4)) g117)
  apply ahead (atom (o := (some (true,false,4))) (x := f118) (y := f119) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,4)) g119)
  apply ahead (quiet (some (true,false,4)) g120)
  apply ahead (quiet (some (true,false,4)) g121)
  apply ahead (quiet (some (true,false,4)) g122)
  apply ahead (quiet (some (true,false,4)) g123)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))

theorem safe1LG : Safe (some (true,false,6)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (true,false,6))) (x := f0) (y := f25) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,6)) g25)
  apply ahead (quiet (some (true,false,6)) g26)
  apply ahead (quiet (some (true,false,6)) g27)
  apply ahead (quiet (some (true,false,6)) g28)
  apply ahead (quiet (some (true,false,6)) g29)
  apply ahead (quiet (some (true,false,6)) g30)
  apply ahead (quiet (some (true,false,6)) g31)
  apply ahead (quiet (some (true,false,6)) g32)
  apply ahead (quiet (some (true,false,6)) g33)
  apply ahead (quiet (some (true,false,6)) g34)
  apply ahead (quiet (some (true,false,6)) g35)
  apply ahead (atom (o := (some (true,false,6))) (x := f36) (y := f39) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,6)) g39)
  apply ahead (quiet (some (true,false,6)) g40)
  apply ahead (quiet (some (true,false,6)) g41)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))
private def f125 : Tape 17 := R 9 (one 6 (zero 1 (one 8 (zero 9 [])))) (zero 1 (one 1 (zero 16 [])))
private def f126 : Tape 17 := R 9 (zero 1 (one 6 (zero 1 (one 8 (zero 9 []))))) (one 1 (zero 16 []))
private theorem g125 : Go (table none) 1 f125 f126 := by
  unfold Go
  decide +kernel
private def f127 : Tape 17 := R 16 (one 1 (zero 1 (one 6 (zero 1 (one 8 (zero 9 [])))))) (zero 16 [])
private theorem g126 : Go (table none) 1 f126 f127 := by
  unfold Go
  decide +kernel
private def f128 : Tape 17 := R 15 (one 6 (zero 1 (one 8 (zero 9 [])))) (zero 1 (one 1 (zero 16 [])))
private theorem g127 : Go (table none) 2 f127 f128 := by
  unfold Go
  decide +kernel
private def f129 : Tape 17 := R 16 (one 6 (zero 1 (one 8 (zero 9 [])))) (zero 1 (one 1 (zero 16 [])))
private theorem g128 : Go (table none) 2 f128 f129 := by
  unfold Go
  decide +kernel
private def f130 : Tape 17 := R 0 (zero 1 (one 6 (zero 9 []))) (one 2 (zero 1 (one 3 (zero 1 (one 1 (zero 1 (one 1 (zero 16 []))))))))
private theorem g129 : Go (table none) 300 f129 f130 := by
  unfold Go
  decide +kernel
private def f131 : Tape 17 := R 11 (zero 1 (one 5 (zero 1 (one 6 (zero 9 []))))) (one 3 (zero 17 []))
private theorem g130 : Go (table none) 300 f130 f131 := by
  unfold Go
  decide +kernel
private def f132 : Tape 17 := R 14 (zero 1 (one 11 (zero 1 (one 6 (zero 9 []))))) (zero 14 [])
private theorem g131 : Go (table none) 116 f131 f132 := by
  unfold Go
  decide +kernel
private def f133 : Tape 17 := R 9 (one 11 (zero 1 (one 6 (zero 9 [])))) (zero 1 (one 1 (zero 13 [])))
private def f134 : Tape 17 := R 9 (zero 1 (one 11 (zero 1 (one 6 (zero 9 []))))) (one 1 (zero 13 []))
private theorem g133 : Go (table none) 1 f133 f134 := by
  unfold Go
  decide +kernel
private def f135 : Tape 17 := R 16 (one 1 (zero 1 (one 11 (zero 1 (one 6 (zero 9 [])))))) (zero 13 [])
private theorem g134 : Go (table none) 1 f134 f135 := by
  unfold Go
  decide +kernel
private def f136 : Tape 17 := R 15 (one 11 (zero 1 (one 6 (zero 9 [])))) (zero 1 (one 1 (zero 13 [])))
private theorem g135 : Go (table none) 2 f135 f136 := by
  unfold Go
  decide +kernel
private def f137 : Tape 17 := R 16 (one 11 (zero 1 (one 6 (zero 9 [])))) (zero 1 (one 1 (zero 13 [])))
private theorem g136 : Go (table none) 2 f136 f137 := by
  unfold Go
  decide +kernel
private def f138 : Tape 17 := R 6 (one 1 (zero 1 (one 3 (zero 1 (one 4 (zero 9 [])))))) (zero 1 (one 5 (zero 1 (one 1 (zero 1 (one 1 (zero 13 [])))))))
private theorem g137 : Go (table none) 300 f137 f138 := by
  unfold Go
  decide +kernel
private def f139 : Tape 17 := R 1 (zero 2 (one 2 (zero 1 (one 3 (zero 9 []))))) (one 10 (zero 1 (one 1 (zero 13 []))))
private theorem g138 : Go (table none) 300 f138 f139 := by
  unfold Go
  decide +kernel
private def f140 : Tape 17 := R 7 (one 4 (zero 1 (one 3 (zero 9 [])))) (zero 2 (one 6 (zero 1 (one 1 (zero 1 (one 1 (zero 13 [])))))))
private theorem g139 : Go (table none) 300 f139 f140 := by
  unfold Go
  decide +kernel
private def f141 : Tape 17 := R 11 (zero 5 (one 1 (zero 1 (one 3 (zero 9 []))))) (one 1 (zero 2 (one 5 (zero 1 (one 1 (zero 13 []))))))
private theorem g140 : Go (table none) 300 f140 f141 := by
  unfold Go
  decide +kernel
private def f142 : Tape 17 := R 5 (zero 2 (one 1 (zero 6 (one 3 (zero 1 (one 3 (zero 9 []))))))) (zero 1 (one 1 (zero 1 (one 1 (zero 13 [])))))
private theorem g141 : Go (table none) 300 f141 f142 := by
  unfold Go
  decide +kernel
private def f143 : Tape 17 := R 6 (one 1 (zero 2 (one 9 (zero 1 (one 3 (zero 9 [])))))) (zero 3 (one 1 (zero 13 [])))
private theorem g142 : Go (table none) 300 f142 f143 := by
  unfold Go
  decide +kernel
private def f144 : Tape 17 := R 11 (zero 3 (one 5 (zero 1 (one 3 (zero 9 []))))) (one 4 (zero 3 (one 1 (zero 13 []))))
private theorem g143 : Go (table none) 300 f143 f144 := by
  unfold Go
  decide +kernel
private def f145 : Tape 17 := R 4 (one 1 (zero 9 (one 6 (zero 1 (one 3 (zero 9 [])))))) (zero 13 [])
private theorem g144 : Go (table none) 300 f144 f145 := by
  unfold Go
  decide +kernel
private def f146 : Tape 17 := R 14 (zero 1 (one 17 (zero 1 (one 3 (zero 9 []))))) (zero 11 [])
private theorem g145 : Go (table none) 196 f145 f146 := by
  unfold Go
  decide +kernel
private def f147 : Tape 17 := R 9 (one 17 (zero 1 (one 3 (zero 9 [])))) (zero 1 (one 1 (zero 10 [])))
private def f148 : Tape 17 := R 9 (zero 1 (one 17 (zero 1 (one 3 (zero 9 []))))) (one 1 (zero 10 []))
private theorem g147 : Go (table none) 1 f147 f148 := by
  unfold Go
  decide +kernel
private def f149 : Tape 17 := R 16 (one 1 (zero 1 (one 17 (zero 1 (one 3 (zero 9 [])))))) (zero 10 [])
private theorem g148 : Go (table none) 1 f148 f149 := by
  unfold Go
  decide +kernel
private def f150 : Tape 17 := R 15 (one 17 (zero 1 (one 3 (zero 9 [])))) (zero 1 (one 1 (zero 10 [])))
private theorem g149 : Go (table none) 2 f149 f150 := by
  unfold Go
  decide +kernel
private def f151 : Tape 17 := R 16 (one 17 (zero 1 (one 3 (zero 9 [])))) (zero 1 (one 1 (zero 10 [])))
private theorem g150 : Go (table none) 2 f150 f151 := by
  unfold Go
  decide +kernel
private def f152 : Tape 17 := R 4 (one 1 (zero 9 [])) (one 1 (zero 1 (one 18 (zero 1 (one 1 (zero 10 []))))))
private theorem g151 : Go (table none) 32 f151 f152 := by
  unfold Go
  decide +kernel

theorem safe1LJ : Safe (some (true,false,9)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (true,false,9))) (x := f0) (y := f125) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,9)) g125)
  apply ahead (quiet (some (true,false,9)) g126)
  apply ahead (quiet (some (true,false,9)) g127)
  apply ahead (quiet (some (true,false,9)) g128)
  apply ahead (quiet (some (true,false,9)) g129)
  apply ahead (quiet (some (true,false,9)) g130)
  apply ahead (quiet (some (true,false,9)) g131)
  apply ahead (atom (o := (some (true,false,9))) (x := f132) (y := f133) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,9)) g133)
  apply ahead (quiet (some (true,false,9)) g134)
  apply ahead (quiet (some (true,false,9)) g135)
  apply ahead (quiet (some (true,false,9)) g136)
  apply ahead (quiet (some (true,false,9)) g137)
  apply ahead (quiet (some (true,false,9)) g138)
  apply ahead (quiet (some (true,false,9)) g139)
  apply ahead (quiet (some (true,false,9)) g140)
  apply ahead (quiet (some (true,false,9)) g141)
  apply ahead (quiet (some (true,false,9)) g142)
  apply ahead (quiet (some (true,false,9)) g143)
  apply ahead (quiet (some (true,false,9)) g144)
  apply ahead (quiet (some (true,false,9)) g145)
  apply ahead (atom (o := (some (true,false,9))) (x := f146) (y := f147) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,9)) g147)
  apply ahead (quiet (some (true,false,9)) g148)
  apply ahead (quiet (some (true,false,9)) g149)
  apply ahead (quiet (some (true,false,9)) g150)
  apply ahead (quiet (some (true,false,9)) g151)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))

theorem safe1LK : Safe (some (true,false,10)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (true,false,10))) (x := f0) (y := f112) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,10)) g112)
  apply ahead (quiet (some (true,false,10)) g113)
  apply ahead (quiet (some (true,false,10)) g114)
  apply ahead (quiet (some (true,false,10)) g115)
  apply ahead (quiet (some (true,false,10)) g116)
  apply ahead (quiet (some (true,false,10)) g117)
  apply ahead (atom (o := (some (true,false,10))) (x := f118) (y := f121) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,10)) g121)
  apply ahead (quiet (some (true,false,10)) g122)
  apply ahead (quiet (some (true,false,10)) g123)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))
private def f153 : Tape 17 := R 11 (one 6 (zero 1 (one 8 (zero 9 [])))) (zero 1 (one 1 (zero 16 [])))
private def f154 : Tape 17 := R 14 (zero 1 (one 9 (zero 1 (one 8 (zero 9 []))))) (zero 14 [])
private theorem g153 : Go (table none) 204 f153 f154 := by
  unfold Go
  decide +kernel
private def f155 : Tape 17 := R 11 (one 9 (zero 1 (one 8 (zero 9 [])))) (zero 1 (one 1 (zero 13 [])))
private def f156 : Tape 17 := R 0 (zero 9 []) (one 1 (zero 1 (one 3 (zero 2 (one 14 (zero 12 []))))))
private theorem g155 : Go (table none) 300 f155 f156 := by
  unfold Go
  decide +kernel
private def f157 : Tape 17 := R 6 (zero 4 (one 5 (zero 1 (one 6 (zero 9 []))))) (zero 1 (one 3 (zero 13 [])))
private theorem g156 : Go (table none) 300 f156 f157 := by
  unfold Go
  decide +kernel
private def f158 : Tape 17 := R 7 (zero 4 (one 1 (zero 1 (one 6 (zero 9 []))))) (zero 2 (one 1 (zero 1 (one 5 (zero 12 [])))))
private theorem g157 : Go (table none) 300 f157 f158 := by
  unfold Go
  decide +kernel
private def f159 : Tape 17 := R 7 (zero 4 (one 1 (zero 1 (one 6 (zero 9 []))))) (zero 1 (one 2 (zero 1 (one 2 (zero 1 (one 2 (zero 12 [])))))))
private theorem g158 : Go (table none) 300 f158 f159 := by
  unfold Go
  decide +kernel
private theorem g159 : Go (table none) 199 f159 f98 := by
  unfold Go
  decide +kernel
private def f160 : Tape 17 := R 11 (one 14 (zero 1 (one 6 (zero 9 [])))) (zero 1 (one 1 (zero 10 [])))
private def f161 : Tape 17 := R 7 (zero 5 (one 1 (zero 1 (one 6 (zero 9 []))))) (zero 1 (one 7 (zero 1 (one 1 (zero 10 [])))))
private theorem g160 : Go (table none) 300 f160 f161 := by
  unfold Go
  decide +kernel
private def f162 : Tape 17 := R 11 (zero 6 (one 2 (zero 1 (one 6 (zero 9 []))))) (one 7 (zero 11 []))
private theorem g161 : Go (table none) 300 f161 f162 := by
  unfold Go
  decide +kernel
private def f163 : Tape 17 := R 14 (zero 1 (one 17 (zero 1 (one 6 (zero 9 []))))) (zero 8 [])
private theorem g162 : Go (table none) 84 f162 f163 := by
  unfold Go
  decide +kernel
private def f164 : Tape 17 := R 11 (one 17 (zero 1 (one 6 (zero 9 [])))) (zero 1 (one 1 (zero 7 [])))
private def f165 : Tape 17 := R 7 (zero 5 (one 4 (zero 1 (one 6 (zero 9 []))))) (zero 1 (one 7 (zero 1 (one 1 (zero 7 [])))))
private theorem g164 : Go (table none) 300 f164 f165 := by
  unfold Go
  decide +kernel
private def f166 : Tape 17 := R 6 (one 1 (zero 1 (one 4 (zero 9 [])))) (one 20 (zero 7 []))
private theorem g165 : Go (table none) 300 f165 f166 := by
  unfold Go
  decide +kernel
private def f167 : Tape 17 := R 11 (zero 1 (one 2 (zero 1 (one 4 (zero 9 []))))) (one 1 (zero 1 (one 15 (zero 1 (one 1 (zero 6 []))))))
private theorem g166 : Go (table none) 300 f166 f167 := by
  unfold Go
  decide +kernel
private def f168 : Tape 17 := R 6 (zero 4 (one 7 (zero 1 (one 4 (zero 9 []))))) (zero 1 (one 9 (zero 7 [])))
private theorem g167 : Go (table none) 300 f167 f168 := by
  unfold Go
  decide +kernel
private def f169 : Tape 17 := R 5 (zero 7 (one 1 (zero 3 (one 4 (zero 1 (one 4 (zero 9 []))))))) (one 4 (zero 1 (one 2 (zero 6 []))))
private theorem g168 : Go (table none) 300 f168 f169 := by
  unfold Go
  decide +kernel
private def f170 : Tape 17 := R 6 (zero 6 (one 1 (zero 5 (one 3 (zero 1 (one 4 (zero 9 []))))))) (zero 2 (one 5 (zero 6 [])))
private theorem g169 : Go (table none) 300 f169 f170 := by
  unfold Go
  decide +kernel
private def f171 : Tape 17 := R 5 (zero 3 (one 1 (zero 7 (one 2 (zero 1 (one 4 (zero 9 []))))))) (one 2 (zero 1 (one 6 (zero 6 []))))
private theorem g170 : Go (table none) 300 f170 f171 := by
  unfold Go
  decide +kernel
private def f172 : Tape 17 := R 11 (one 1 (zero 1 (one 4 (zero 9 [])))) (one 9 (zero 1 (one 2 (zero 1 (one 8 (zero 6 []))))))
private theorem g171 : Go (table none) 300 f171 f172 := by
  unfold Go
  decide +kernel
private def f173 : Tape 17 := R 12 (zero 10 (one 1 (zero 1 (one 4 (zero 9 []))))) (one 11 (zero 6 []))
private theorem g172 : Go (table none) 300 f172 f173 := by
  unfold Go
  decide +kernel
private def f174 : Tape 17 := R 11 (zero 3 (one 2 (zero 1 (one 4 (zero 9 []))))) (one 7 (zero 1 (one 8 (zero 7 []))))
private theorem g173 : Go (table none) 300 f173 f174 := by
  unfold Go
  decide +kernel
private def f175 : Tape 17 := R 11 (zero 1 (one 4 (zero 1 (one 4 (zero 9 []))))) (one 8 (zero 1 (one 7 (zero 7 []))))
private theorem g174 : Go (table none) 300 f174 f175 := by
  unfold Go
  decide +kernel
private def f176 : Tape 17 := R 11 (zero 6 (one 7 (zero 1 (one 4 (zero 9 []))))) (one 1 (zero 2 (one 6 (zero 6 []))))
private theorem g175 : Go (table none) 300 f175 f176 := by
  unfold Go
  decide +kernel
private theorem g176 : Go (table none) 244 f176 f73 := by
  unfold Go
  decide +kernel

theorem safe1LL : Safe (some (true,false,11)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (true,false,11))) (x := f0) (y := f153) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,11)) g153)
  apply ahead (atom (o := (some (true,false,11))) (x := f154) (y := f155) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,11)) g155)
  apply ahead (quiet (some (true,false,11)) g156)
  apply ahead (quiet (some (true,false,11)) g157)
  apply ahead (quiet (some (true,false,11)) g158)
  apply ahead (quiet (some (true,false,11)) g159)
  apply ahead (quiet (some (true,false,11)) g98)
  apply ahead (quiet (some (true,false,11)) g99)
  apply ahead (quiet (some (true,false,11)) g100)
  apply ahead (atom (o := (some (true,false,11))) (x := f101) (y := f160) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,11)) g160)
  apply ahead (quiet (some (true,false,11)) g161)
  apply ahead (quiet (some (true,false,11)) g162)
  apply ahead (atom (o := (some (true,false,11))) (x := f163) (y := f164) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,11)) g164)
  apply ahead (quiet (some (true,false,11)) g165)
  apply ahead (quiet (some (true,false,11)) g166)
  apply ahead (quiet (some (true,false,11)) g167)
  apply ahead (quiet (some (true,false,11)) g168)
  apply ahead (quiet (some (true,false,11)) g169)
  apply ahead (quiet (some (true,false,11)) g170)
  apply ahead (quiet (some (true,false,11)) g171)
  apply ahead (quiet (some (true,false,11)) g172)
  apply ahead (quiet (some (true,false,11)) g173)
  apply ahead (quiet (some (true,false,11)) g174)
  apply ahead (quiet (some (true,false,11)) g175)
  apply ahead (quiet (some (true,false,11)) g176)
  apply ahead (quiet (some (true,false,11)) g73)
  apply ahead (quiet (some (true,false,11)) g74)
  apply ahead (quiet (some (true,false,11)) g75)
  apply ahead (quiet (some (true,false,11)) g76)
  apply ahead (quiet (some (true,false,11)) g77)
  apply ahead (quiet (some (true,false,11)) g78)
  apply ahead (quiet (some (true,false,11)) g79)
  apply ahead (quiet (some (true,false,11)) g80)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))
private def f177 : Tape 17 := R 12 (one 6 (zero 1 (one 8 (zero 9 [])))) (zero 1 (one 1 (zero 16 [])))
private theorem g177 : Go (table none) 1 f177 f111 := by
  unfold Go
  decide +kernel
private def f178 : Tape 17 := R 12 (one 12 (zero 1 (one 4 (zero 9 [])))) (zero 1 (one 1 (zero 14 [])))
private theorem g178 : Go (table none) 1 f178 f120 := by
  unfold Go
  decide +kernel

theorem safe1LM : Safe (some (true,false,12)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (true,false,12))) (x := f0) (y := f177) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,12)) g177)
  apply ahead (quiet (some (true,false,12)) g111)
  apply ahead (quiet (some (true,false,12)) g112)
  apply ahead (quiet (some (true,false,12)) g113)
  apply ahead (quiet (some (true,false,12)) g114)
  apply ahead (quiet (some (true,false,12)) g115)
  apply ahead (quiet (some (true,false,12)) g116)
  apply ahead (quiet (some (true,false,12)) g117)
  apply ahead (atom (o := (some (true,false,12))) (x := f118) (y := f178) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,12)) g178)
  apply ahead (quiet (some (true,false,12)) g120)
  apply ahead (quiet (some (true,false,12)) g121)
  apply ahead (quiet (some (true,false,12)) g122)
  apply ahead (quiet (some (true,false,12)) g123)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))

theorem safe1LP : Safe (some (true,false,15)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (true,false,15))) (x := f0) (y := f128) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,15)) g128)
  apply ahead (quiet (some (true,false,15)) g129)
  apply ahead (quiet (some (true,false,15)) g130)
  apply ahead (quiet (some (true,false,15)) g131)
  apply ahead (atom (o := (some (true,false,15))) (x := f132) (y := f136) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,15)) g136)
  apply ahead (quiet (some (true,false,15)) g137)
  apply ahead (quiet (some (true,false,15)) g138)
  apply ahead (quiet (some (true,false,15)) g139)
  apply ahead (quiet (some (true,false,15)) g140)
  apply ahead (quiet (some (true,false,15)) g141)
  apply ahead (quiet (some (true,false,15)) g142)
  apply ahead (quiet (some (true,false,15)) g143)
  apply ahead (quiet (some (true,false,15)) g144)
  apply ahead (quiet (some (true,false,15)) g145)
  apply ahead (atom (o := (some (true,false,15))) (x := f146) (y := f150) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,15)) g150)
  apply ahead (quiet (some (true,false,15)) g151)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))

theorem safe1LQ : Safe (some (true,false,16)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (true,false,16))) (x := f0) (y := f129) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,16)) g129)
  apply ahead (quiet (some (true,false,16)) g130)
  apply ahead (quiet (some (true,false,16)) g131)
  apply ahead (atom (o := (some (true,false,16))) (x := f132) (y := f137) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,16)) g137)
  apply ahead (quiet (some (true,false,16)) g138)
  apply ahead (quiet (some (true,false,16)) g139)
  apply ahead (quiet (some (true,false,16)) g140)
  apply ahead (quiet (some (true,false,16)) g141)
  apply ahead (quiet (some (true,false,16)) g142)
  apply ahead (quiet (some (true,false,16)) g143)
  apply ahead (quiet (some (true,false,16)) g144)
  apply ahead (quiet (some (true,false,16)) g145)
  apply ahead (atom (o := (some (true,false,16))) (x := f146) (y := f151) rfl (-6) (by decide))
  apply ahead (quiet (some (true,false,16)) g151)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))
private def f179 : Tape 17 := R 1 (one 1 (zero 1 (one 6 (zero 1 (one 8 (zero 9 [])))))) (zero 16 [])
private def f180 : Tape 17 := R 4 (zero 1 (one 6 (zero 1 (one 8 (zero 9 []))))) (one 1 (zero 16 []))
private theorem g179 : Go (table none) 1 f179 f180 := by
  unfold Go
  decide +kernel

theorem safe1RB : Safe (some (true,true,1)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (true,true,1))) (x := f0) (y := f179) rfl (-6) (by decide))
  apply ahead (quiet (some (true,true,1)) g179)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))
private def f181 : Tape 17 := R 2 (one 1 (zero 1 (one 6 (zero 1 (one 8 (zero 9 [])))))) (zero 16 [])
private theorem g181 : Go (table none) 3 f181 f86 := by
  unfold Go
  decide +kernel
private def f182 : Tape 17 := R 2 (one 1 (zero 1 (one 14 (zero 1 (one 3 (zero 9 [])))))) (zero 13 [])
private theorem g182 : Go (table none) 3 f182 f88 := by
  unfold Go
  decide +kernel

theorem safe1RC : Safe (some (true,true,2)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (true,true,2))) (x := f0) (y := f181) rfl (-6) (by decide))
  apply ahead (quiet (some (true,true,2)) g181)
  apply ahead (quiet (some (true,true,2)) g86)
  apply ahead (quiet (some (true,true,2)) g23)
  apply ahead (quiet (some (true,true,2)) g24)
  apply ahead (quiet (some (true,true,2)) g25)
  apply ahead (quiet (some (true,true,2)) g26)
  apply ahead (quiet (some (true,true,2)) g27)
  apply ahead (quiet (some (true,true,2)) g28)
  apply ahead (quiet (some (true,true,2)) g29)
  apply ahead (quiet (some (true,true,2)) g30)
  apply ahead (quiet (some (true,true,2)) g31)
  apply ahead (quiet (some (true,true,2)) g32)
  apply ahead (quiet (some (true,true,2)) g33)
  apply ahead (quiet (some (true,true,2)) g34)
  apply ahead (quiet (some (true,true,2)) g35)
  apply ahead (atom (o := (some (true,true,2))) (x := f36) (y := f182) rfl (-6) (by decide))
  apply ahead (quiet (some (true,true,2)) g182)
  apply ahead (quiet (some (true,true,2)) g88)
  apply ahead (quiet (some (true,true,2)) g37)
  apply ahead (quiet (some (true,true,2)) g38)
  apply ahead (quiet (some (true,true,2)) g39)
  apply ahead (quiet (some (true,true,2)) g40)
  apply ahead (quiet (some (true,true,2)) g41)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))
private def f183 : Tape 17 := R 6 (one 1 (zero 1 (one 6 (zero 1 (one 8 (zero 9 [])))))) (zero 16 [])
private theorem g183 : Go (table none) 99 f183 f47 := by
  unfold Go
  decide +kernel
private def f184 : Tape 17 := R 6 (one 1 (zero 1 (one 12 (zero 1 (one 6 (zero 9 [])))))) (zero 12 [])
private theorem g184 : Go (table none) 273 f184 f55 := by
  unfold Go
  decide +kernel
private def f185 : Tape 17 := R 6 (one 1 (zero 1 (one 18 (zero 1 (one 4 (zero 9 [])))))) (zero 8 [])
private def f186 : Tape 17 := R 11 (zero 7 (one 5 (zero 1 (one 4 (zero 9 []))))) (one 7 (zero 1 (one 1 (zero 7 []))))
private theorem g185 : Go (table none) 300 f185 f186 := by
  unfold Go
  decide +kernel
private theorem g186 : Go (table none) 219 f186 f72 := by
  unfold Go
  decide +kernel

theorem safe1RG : Safe (some (true,true,6)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (true,true,6))) (x := f0) (y := f183) rfl (-6) (by decide))
  apply ahead (quiet (some (true,true,6)) g183)
  apply ahead (quiet (some (true,true,6)) g47)
  apply ahead (quiet (some (true,true,6)) g48)
  apply ahead (quiet (some (true,true,6)) g49)
  apply ahead (quiet (some (true,true,6)) g50)
  apply ahead (quiet (some (true,true,6)) g51)
  apply ahead (atom (o := (some (true,true,6))) (x := f52) (y := f184) rfl (-6) (by decide))
  apply ahead (quiet (some (true,true,6)) g184)
  apply ahead (quiet (some (true,true,6)) g55)
  apply ahead (quiet (some (true,true,6)) g56)
  apply ahead (quiet (some (true,true,6)) g57)
  apply ahead (quiet (some (true,true,6)) g58)
  apply ahead (quiet (some (true,true,6)) g59)
  apply ahead (quiet (some (true,true,6)) g60)
  apply ahead (quiet (some (true,true,6)) g61)
  apply ahead (quiet (some (true,true,6)) g62)
  apply ahead (quiet (some (true,true,6)) g63)
  apply ahead (quiet (some (true,true,6)) g64)
  apply ahead (quiet (some (true,true,6)) g65)
  apply ahead (quiet (some (true,true,6)) g66)
  apply ahead (atom (o := (some (true,true,6))) (x := f67) (y := f185) rfl (-6) (by decide))
  apply ahead (quiet (some (true,true,6)) g185)
  apply ahead (quiet (some (true,true,6)) g186)
  apply ahead (quiet (some (true,true,6)) g72)
  apply ahead (quiet (some (true,true,6)) g73)
  apply ahead (quiet (some (true,true,6)) g74)
  apply ahead (quiet (some (true,true,6)) g75)
  apply ahead (quiet (some (true,true,6)) g76)
  apply ahead (quiet (some (true,true,6)) g77)
  apply ahead (quiet (some (true,true,6)) g78)
  apply ahead (quiet (some (true,true,6)) g79)
  apply ahead (quiet (some (true,true,6)) g80)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))
private def f187 : Tape 17 := R 9 (one 1 (zero 1 (one 6 (zero 1 (one 8 (zero 9 [])))))) (zero 16 [])

theorem safe1RJ : Safe (some (true,true,9)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (true,true,9))) (x := f0) (y := f187) rfl (-6) (by decide))
  exact drift _ rfl rfl (allZero_zero 15 allZero_nil)
private def f188 : Tape 17 := R 15 (one 1 (zero 1 (one 6 (zero 1 (one 8 (zero 9 [])))))) (zero 16 [])
private theorem g188 : Go (table none) 1 f188 f126 := by
  unfold Go
  decide +kernel
private def f189 : Tape 17 := R 15 (one 1 (zero 1 (one 11 (zero 1 (one 6 (zero 9 [])))))) (zero 13 [])
private theorem g189 : Go (table none) 1 f189 f134 := by
  unfold Go
  decide +kernel
private def f190 : Tape 17 := R 15 (one 1 (zero 1 (one 17 (zero 1 (one 3 (zero 9 [])))))) (zero 10 [])
private theorem g190 : Go (table none) 1 f190 f148 := by
  unfold Go
  decide +kernel

theorem safe1RP : Safe (some (true,true,15)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (true,true,15))) (x := f0) (y := f188) rfl (-6) (by decide))
  apply ahead (quiet (some (true,true,15)) g188)
  apply ahead (quiet (some (true,true,15)) g126)
  apply ahead (quiet (some (true,true,15)) g127)
  apply ahead (quiet (some (true,true,15)) g128)
  apply ahead (quiet (some (true,true,15)) g129)
  apply ahead (quiet (some (true,true,15)) g130)
  apply ahead (quiet (some (true,true,15)) g131)
  apply ahead (atom (o := (some (true,true,15))) (x := f132) (y := f189) rfl (-6) (by decide))
  apply ahead (quiet (some (true,true,15)) g189)
  apply ahead (quiet (some (true,true,15)) g134)
  apply ahead (quiet (some (true,true,15)) g135)
  apply ahead (quiet (some (true,true,15)) g136)
  apply ahead (quiet (some (true,true,15)) g137)
  apply ahead (quiet (some (true,true,15)) g138)
  apply ahead (quiet (some (true,true,15)) g139)
  apply ahead (quiet (some (true,true,15)) g140)
  apply ahead (quiet (some (true,true,15)) g141)
  apply ahead (quiet (some (true,true,15)) g142)
  apply ahead (quiet (some (true,true,15)) g143)
  apply ahead (quiet (some (true,true,15)) g144)
  apply ahead (quiet (some (true,true,15)) g145)
  apply ahead (atom (o := (some (true,true,15))) (x := f146) (y := f190) rfl (-6) (by decide))
  apply ahead (quiet (some (true,true,15)) g190)
  apply ahead (quiet (some (true,true,15)) g148)
  apply ahead (quiet (some (true,true,15)) g149)
  apply ahead (quiet (some (true,true,15)) g150)
  apply ahead (quiet (some (true,true,15)) g151)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))

theorem safe1RQ : Safe (some (true,true,16)) (signal 7 5) := by
  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)
  rw [←eq]
  apply ahead (atom (o := (some (true,true,16))) (x := f0) (y := f127) rfl (-6) (by decide))
  apply ahead (quiet (some (true,true,16)) g127)
  apply ahead (quiet (some (true,true,16)) g128)
  apply ahead (quiet (some (true,true,16)) g129)
  apply ahead (quiet (some (true,true,16)) g130)
  apply ahead (quiet (some (true,true,16)) g131)
  apply ahead (atom (o := (some (true,true,16))) (x := f132) (y := f135) rfl (-6) (by decide))
  apply ahead (quiet (some (true,true,16)) g135)
  apply ahead (quiet (some (true,true,16)) g136)
  apply ahead (quiet (some (true,true,16)) g137)
  apply ahead (quiet (some (true,true,16)) g138)
  apply ahead (quiet (some (true,true,16)) g139)
  apply ahead (quiet (some (true,true,16)) g140)
  apply ahead (quiet (some (true,true,16)) g141)
  apply ahead (quiet (some (true,true,16)) g142)
  apply ahead (quiet (some (true,true,16)) g143)
  apply ahead (quiet (some (true,true,16)) g144)
  apply ahead (quiet (some (true,true,16)) g145)
  apply ahead (atom (o := (some (true,true,16))) (x := f146) (y := f149) rfl (-6) (by decide))
  apply ahead (quiet (some (true,true,16)) g149)
  apply ahead (quiet (some (true,true,16)) g150)
  apply ahead (quiet (some (true,true,16)) g151)
  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))

end TM17.Split.Orbit
#print axioms TM17.Split.Orbit.safe1LC
#print axioms TM17.Split.Orbit.safe0RQ

