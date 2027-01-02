import Links106
/-! The two connected components of the read/write graph leave
exactly two independent bit choices for either genuine direction. -/
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000
namespace R106
def Normal (u : Log) := Agrees u full right ∨ Agrees u full left
def root (j : ℕ) := if j=1 ∨ j=11 ∨ j=28 ∨ j=30 ∨ j=31 then 1 else 0
def offset (j : ℕ) := if j<16 then false else bit ink (j-16)
def color (a b : Bool) (j : ℕ) := if j=1 ∨ j=11 then b else a
def put (a b : Bool) (j : ℕ) :=
  (if j=12 ∨ j=14 ∨ j=15 then b else a) ^^ bit ink j

private theorem both {u : Log} (h : Normal u) (i n a b : ℕ) (p : Bool)
    (ok : (link full right i n a b p && link full left i n a b p)=true) :
    Eqn u a b p := by
  rw [Bool.and_eq_true] at ok
  exact h.elim (fun g => arc g i n a b p ok.1) (fun g => arc g i n a b p ok.2)

theorem tree {u : Log} (h : Normal u) :
    ∀ j, j<48 → j≠42 → Eqn u j (root j) (offset j) := by
  have a0 : Eqn u 0 0 false := by simp [Eqn]
  have a1 : Eqn u 1 1 false := by simp [Eqn]
  have a29 : Eqn u 29 0 false := append (both h 15 7 29 0 false (by decide +kernel)) a0
  have a41 : Eqn u 41 0 true := append (both h 1209 7 41 0 true (by decide +kernel)) a0
  have a44 : Eqn u 44 0 true := append (both h 1205 33 44 0 true (by decide +kernel)) a0
  have a30 : Eqn u 30 1 true := append (both h 18 1 30 1 true (by decide +kernel)) a1
  have a28 : Eqn u 28 1 false := append (both h 17 3 28 1 false (by decide +kernel)) a1
  have a31 : Eqn u 31 1 true := append (both h 57 3 31 1 true (by decide +kernel)) a1
  have a10 : Eqn u 10 0 false := append (both h 16 5 10 29 false (by decide +kernel)) a29
  have a5 : Eqn u 5 0 false := append (both h 37 5 5 29 false (by decide +kernel)) a29
  have a9 : Eqn u 9 0 false := append (both h 377 5 9 44 true (by decide +kernel)) a44
  have a14 : Eqn u 14 0 false := append (both h 374 9 14 44 true (by decide +kernel)) a44
  have a2 : Eqn u 2 0 false := append (both h 1182 57 2 44 true (by decide +kernel)) a44
  have a11 : Eqn u 11 1 false := append (both h 39 1 11 30 true (by decide +kernel)) a30
  have a24 : Eqn u 24 0 false := append (both h 379 1 24 9 false (by decide +kernel)) a9
  have a46 : Eqn u 46 0 false := append (both h 378 3 46 9 false (by decide +kernel)) a9
  have a19 : Eqn u 19 0 true := append (both h 885 47 19 9 true (by decide +kernel)) a9
  have a34 : Eqn u 34 0 false := append (both h 380 187 34 9 false (by decide +kernel)) a9
  have a37 : Eqn u 37 0 false := append (both h 357 1 37 14 false (by decide +kernel)) a14
  have a23 : Eqn u 23 0 true := append (both h 552 23 23 14 true (by decide +kernel)) a14
  have a27 : Eqn u 27 0 true := append (both h 525 51 27 14 true (by decide +kernel)) a14
  have a20 : Eqn u 20 0 false := append (both h 499 79 20 14 false (by decide +kernel)) a14
  have a47 : Eqn u 47 0 false := append (both h 393 1 47 2 false (by decide +kernel)) a2
  have a4 : Eqn u 4 0 false := append (both h 355 5 4 19 true (by decide +kernel)) a19
  have a8 : Eqn u 8 0 false := append (both h 796 7 8 19 true (by decide +kernel)) a19
  have a7 : Eqn u 7 0 false := append (both h 1200 11 7 34 false (by decide +kernel)) a34
  have a3 : Eqn u 3 0 false := append (both h 913 9 3 27 true (by decide +kernel)) a27
  have a32 : Eqn u 32 0 false := append (both h 918 13 32 4 false (by decide +kernel)) a4
  have a18 : Eqn u 18 0 false := append (both h 886 11 18 8 false (by decide +kernel)) a8
  have a39 : Eqn u 39 0 true := append (both h 224 5 39 7 true (by decide +kernel)) a7
  have a33 : Eqn u 33 0 false := append (both h 735 7 33 7 false (by decide +kernel)) a7
  have a15 : Eqn u 15 0 false := append (both h 356 3 15 18 false (by decide +kernel)) a18
  have a25 : Eqn u 25 0 false := append (both h 361 1 25 15 false (by decide +kernel)) a15
  have a45 : Eqn u 45 0 true := append (both h 391 1 45 15 true (by decide +kernel)) a15
  have a35 : Eqn u 35 0 false := append (both h 933 1 35 15 false (by decide +kernel)) a15
  have a13 : Eqn u 13 0 false := append (both h 390 3 13 45 true (by decide +kernel)) a45
  have a6 : Eqn u 6 0 false := append (both h 389 7 6 45 true (by decide +kernel)) a45
  have a16 : Eqn u 16 0 true := append (both h 6 3 16 6 true (by decide +kernel)) a6
  have a26 : Eqn u 26 0 true := append (both h 47 3 26 6 true (by decide +kernel)) a6
  have a17 : Eqn u 17 0 true := append (both h 68 3 17 6 true (by decide +kernel)) a6
  have a21 : Eqn u 21 0 true := append (both h 122 3 21 6 true (by decide +kernel)) a6
  have a38 : Eqn u 38 0 false := append (both h 225 3 38 6 false (by decide +kernel)) a6
  have a36 : Eqn u 36 0 false := append (both h 798 3 36 6 false (by decide +kernel)) a6
  have a40 : Eqn u 40 0 false := append (both h 808 3 40 6 false (by decide +kernel)) a6
  have a22 : Eqn u 22 0 false := append (both h 888 7 22 6 false (by decide +kernel)) a6
  have a12 : Eqn u 12 0 false := append (both h 48 1 12 26 true (by decide +kernel)) a26
  have a43 : Eqn u 43 0 true := append (both h 394 1 43 12 true (by decide +kernel)) a12
  intro j l ne
  interval_cases j
  · exact a0
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact a5
  · exact a6
  · exact a7
  · exact a8
  · exact a9
  · exact a10
  · exact a11
  · exact a12
  · exact a13
  · exact a14
  · exact a15
  · exact a16
  · exact a17
  · exact a18
  · exact a19
  · exact a20
  · exact a21
  · exact a22
  · exact a23
  · exact a24
  · exact a25
  · exact a26
  · exact a27
  · exact a28
  · exact a29
  · exact a30
  · exact a31
  · exact a32
  · exact a33
  · exact a34
  · exact a35
  · exact a36
  · exact a37
  · exact a38
  · exact a39
  · exact a40
  · exact a41
  · contradiction
  · exact a43
  · exact a44
  · exact a45
  · exact a46
  · exact a47

theorem palette {u : Log} (h : Normal u) (s : ℕ) (l : s<16) :
    u.color s=color (u.color 0) (u.color 1) s := by
  have a := tree h s (by omega) (by omega)
  unfold Eqn offset at a
  rw [ite_eq_left l,Bool.xor_false] at a
  have b : root s=if s=1 ∨ s=11 then 1 else 0 := by
    unfold root;split_ifs <;> omega
  rw [b,value,ite_eq_left l] at a
  unfold color
  split <;> rename_i k
  · rw [ite_eq_left k] at a;exact a
  · rw [ite_eq_right k] at a;exact a

theorem output {u : Log} (h : Normal u) (s : ℕ) (l : s<32) (ne : s≠26) :
    u.put s=put (u.color 0) (u.color 1) s := by
  have a := tree h (16+s) (by omega) (by omega)
  have b : root (16+s)=if s=12 ∨ s=14 ∨ s=15 then 1 else 0 := by
    unfold root;split_ifs <;> omega
  unfold Eqn offset at a
  rw [b,value,ite_eq_right (by omega : ¬16+s<16),ite_eq_right (by omega : ¬16+s<16),
      Nat.add_sub_cancel_left] at a
  unfold put
  split <;> rename_i k
  · rw [ite_eq_left k] at a;exact a
  · rw [ite_eq_right k] at a;exact a
end R106
#print axioms R106.palette
#print axioms R106.output
