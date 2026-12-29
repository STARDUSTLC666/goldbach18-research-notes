import AscentRows
/-!
All macro times through the first right-composite branch and the
subsequent rightward escape are checked by the kernel. The large
iteration theorem follows by composition of the general transitions.
-/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
namespace TM17.Ascent

theorem firstRows : ∀ i, i<23 → Good (6+4*i) := by
  have h : ∀ i : Fin 23, Good (6+4*i.val) := by decide +kernel
  exact fun i b => h ⟨i,b⟩

theorem firstMiss : pick 95=89 ∧ ¬Good 98 ∧ 98=79+19 ∧
    Nat.Prime 79 ∧ Nat.Prime 19 := by decide +kernel

theorem through98 (i : ℕ) (hi : i≤23) :
    run board (blank 0) (46+blockTime 6 i)=some (view (pair (3+4*i) 3)) := by
  have g := blankRows (k:=i) (fun j hj => firstRows j (by omega))
  unfold row at g
  rw [show 6+4*i-3=3+4*i by omega] at g
  exact g

theorem row10 : Go board 144 (vacant 0) (pair 7 3) :=
  (boot.plus (cross (by decide : Nat.Prime 3) (by decide : Nat.Prime 3))).time (by decide +kernel)

theorem row98 : Go board 4350616 (vacant 0) (pair 95 3) :=
  (boot.plus (rows (by decide : 6≤6) firstRows)).time (by decide +kernel)

theorem attempt98 : Go board 5669798 (vacant 0) (pair 89 9) := by
  have g := arrives (by decide : 6≤98)
  unfold attempt at g
  rw [firstMiss.1] at g
  exact (row98.plus g).time (by decide +kernel)

theorem lost98 : Go board 6077080 (vacant 0) (pair 99 0) :=
  (attempt98.plus (rightComposite (by decide) (by decide) (by decide))).time (by decide +kernel)

theorem stray99 : Go board 6521190 (vacant 0) (pair 97 2) := by
  have g := lost98.plus (leftComposite (by decide : 3≤99) (by decide) 0)
  exact (g.plus (leftComposite (by decide : 3≤98) (by decide) 1)).time (by decide +kernel)

theorem row103 : Go board 7045807 (vacant 0) (pair 100 3) :=
  (stray99.plus (cross (by decide) (by decide))).time (by decide +kernel)

theorem attempt103 : Go board 7666924 (vacant 0) (pair 97 6) := by
  have g := row103.plus (leftComposite (by decide : 3≤100) (by decide) 3)
  have h := g.plus (leftComposite (by decide : 3≤99) (by decide) 4)
  exact (h.plus (leftComposite (by decide : 3≤98) (by decide) 5)).time (by decide +kernel)

theorem lost103 : Go board 8191617 (vacant 0) (pair 104 0) :=
  (attempt103.plus (rightComposite (by decide) (by decide) (by decide))).time (by decide +kernel)

theorem stray104 : Go board 8390264 (vacant 0) (pair 103 1) :=
  (lost103.plus (leftComposite (by decide : 3≤104) (by decide) 0)).time (by decide +kernel)

theorem escape : Go board 9016449 (vacant 0) (endOne 103) :=
  (stray104.plus (oneExit (by decide))).time (by decide +kernel)

theorem forever (i : ℕ) : run board (blank 0) (9016449+i) =
    some (view (R 5 (one i (false::true::false::west 103)) [])) := by
  rw [← view_vacant]
  exact iterate_sound (escape.plus (rayOne 103 i))

theorem total (c : Config 17) : step board c≠none := by
  have h : ∀ s, ∀ b, act board s b≠none := by decide +kernel
  intro e
  exact h c.1 (c.2 0) (Option.map_eq_none_iff.mp e)

end TM17.Ascent
#print axioms TM17.Ascent.firstRows
#print axioms TM17.Ascent.firstMiss
#print axioms TM17.Ascent.through98
#print axioms TM17.Ascent.row10
#print axioms TM17.Ascent.row98
#print axioms TM17.Ascent.attempt98
#print axioms TM17.Ascent.lost98
#print axioms TM17.Ascent.stray99
#print axioms TM17.Ascent.row103
#print axioms TM17.Ascent.attempt103
#print axioms TM17.Ascent.lost103
#print axioms TM17.Ascent.stray104
#print axioms TM17.Ascent.escape
#print axioms TM17.Ascent.forever
#print axioms TM17.Ascent.total
