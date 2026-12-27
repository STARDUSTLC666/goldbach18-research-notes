import TimeBound

/-!
The full tape has one Boolean cell at each integer relative to the head.
This module connects it to the lists used in the arithmetic simulation.
The step correspondence is unconditional. Its converse on equality uses the
canonical form of both half-tapes, which is preserved from the blank start.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace New18

abbrev FullConf := State × (ℤ → Bool)

def fullBlank : FullConf := (.R,fun _ => false)

/-- Read the current cell, write the chosen bit, and move the origin one cell. -/
def fullStep (c : FullConf) : FullConf :=
  let (bit,right,s) := action c.1 (c.2 0)
  let dx : ℤ := if right then 1 else -1
  (s,fun i => let j := i+dx
              if j = 0 then bit else c.2 j)

def fullPair (p q : ℕ) : FullConf :=
  (.O,fun i => decide ((0 ≤ i ∧ i ≤ (p:ℤ)) ∨
     ((p:ℤ)+2 ≤ i ∧ i ≤ (p:ℤ)+(q:ℤ)+2)))

def halfRead (l : Tape) (n : ℕ) : Bool := l[n]?.getD false

def cell (x : Conf) (i : ℤ) : Bool :=
  if i=0 then x.h else if i<0 then halfRead x.l (-i-1).toNat else halfRead x.r (i-1).toNat

def readout (x : Conf) : FullConf := (x.s,cell x)

theorem cell_middle (x : Conf) : cell x 0 = x.h := rfl

theorem cell_right (x : Conf) (n : ℕ) : cell x ((n:ℤ)+1) = halfRead x.r n := by
  unfold cell
  rw [ite_eq_right (by omega),ite_eq_right (by omega), show ((n:ℤ)+1-1).toNat=n from by omega]

theorem cell_left (x : Conf) (n : ℕ) : cell x (-(n:ℤ)-1) = halfRead x.l n := by
  unfold cell
  rw [ite_eq_right (by omega),ite_eq_left (by omega), show (-(-(n:ℤ)-1)-1).toNat=n from by omega]

private theorem directions (i : ℤ) :
    i=0 ∨ (∃ n : ℕ, i=(n:ℤ)+1) ∨ (∃ n : ℕ, i= -(n:ℤ)-1) := by
  rcases lt_trichotomy i 0 with lt|eq|gt
  · exact .inr (.inr ⟨(-i-1).toNat,by omega⟩)
  · exact .inl eq
  · exact .inr (.inl ⟨(i-1).toNat,by omega⟩)

private theorem half_zero (l : Tape) : halfRead l 0 = l.headD false := by
  cases l <;> rfl

private theorem half_succ (l : Tape) (n : ℕ) : halfRead l (n+1) = halfRead l.tail n := by
  cases l <;> simp [halfRead]

private theorem half_push (b : Bool) (l : Tape) : halfRead (push b l) 0 = b := by
  cases b <;> cases l <;> rfl

private theorem half_push_succ (b : Bool) (l : Tape) (n : ℕ) :
    halfRead (push b l) (n+1) = halfRead l n := by
  rw [half_succ]
  cases b <;> cases l <;> rfl

theorem readout_blank : readout blank = fullBlank := by
  refine Prod.ext rfl ?_
  funext i
  change cell blank i = false
  rcases directions i with rfl|⟨n,rfl⟩|⟨n,rfl⟩
  · rfl
  · rw [cell_right]; simp [blank,halfRead]
  · rw [cell_left]; simp [blank,halfRead]

theorem readout_pair (p q : ℕ) : readout (pair p q) = fullPair p q := by
  refine Prod.ext rfl ?_
  funext i
  change cell (pair p q) i = decide _
  rcases directions i with rfl|⟨n,rfl⟩|⟨n,rfl⟩
  · simp [pair,cell]
  · rw [cell_right]
    simp only [pair,halfRead,w]
    by_cases h : n<p
    · rw [List.getElem?_append_left (by simp;omega),List.getElem?_replicate]
      simp [h]
      omega
    · rw [List.getElem?_append_right (by simp;omega),List.length_replicate]
      generalize hx : n-p=k
      cases k with
      | zero => simp; omega
      | succ k =>
        simp only [List.getElem?_cons_succ,List.getElem?_replicate]
        split <;> simp <;> omega
  · rw [cell_left]
    simp [pair,halfRead];omega

private theorem right_move (x : Conf) (b : Bool) (s : State) :
    cell ⟨s,push b x.l,x.r.headD false,x.r.tail⟩ =
    fun i => if i+1=0 then b else cell x (i+1) := by
  funext i
  rcases directions i with rfl|⟨n,rfl⟩|⟨n,rfl⟩
  · rw [cell_middle,ite_eq_right (by decide),show (0:ℤ)+1=((0:ℕ):ℤ)+1 from rfl,cell_right,half_zero]
  · rw [cell_right,ite_eq_right (by omega),show (n:ℤ)+1+1=((n+1:ℕ):ℤ)+1 by omega,cell_right,half_succ]
  · rw [cell_left]
    cases n with
    | zero => exact half_push b x.l
    | succ n =>
      rw [ite_eq_right (by omega),show -((n+1:ℕ):ℤ)-1+1= -(n:ℤ)-1 by omega,cell_left]
      exact half_push_succ b x.l n

private theorem left_move (x : Conf) (b : Bool) (s : State) :
    cell ⟨s,x.l.tail,x.l.headD false,push b x.r⟩ =
    fun i => if i+ -1=0 then b else cell x (i+ -1) := by
  funext i
  rcases directions i with rfl|⟨n,rfl⟩|⟨n,rfl⟩
  · rw [cell_middle,ite_eq_right (by decide),show (0:ℤ)+ -1= -((0:ℕ):ℤ)-1 from rfl,cell_left,half_zero]
  · rw [cell_right]
    cases n with
    | zero => exact half_push b x.r
    | succ n =>
      rw [ite_eq_right (by omega),show ((n+1:ℕ):ℤ)+1+ -1=(n:ℤ)+1 by omega,cell_right]
      exact half_push_succ b x.r n
  · rw [cell_left,ite_eq_right (by omega),show -(n:ℤ)-1+ -1= -((n+1:ℕ):ℤ)-1 by omega,
        cell_left,half_succ]

/-- Both machines agree after a single step for every list representation,
including noncanonical tapes. -/
theorem readout_step (x : Conf) : readout (step x) = fullStep (readout x) := by
  unfold fullStep readout step
  simp only [cell_middle]
  by_cases hd : (action x.s x.h).2.1 = true
  · simp only [hd,↓reduceIte]
    exact Prod.ext rfl (right_move _ _ _)
  · simp only [hd]
    exact Prod.ext rfl (left_move _ _ _)

theorem readout_run (x : Conf) (t : ℕ) :
    readout (run step x t) = run fullStep (readout x) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,readout_step,ih,run]

theorem full_run (t : ℕ) : run fullStep fullBlank t = readout (run step blank t) := by
  rw [readout_run,readout_blank]

/-- Canonical halves have no surplus zeros at their outer ends. -/
def Canonical (x : Conf) := norm x.l = x.l ∧ norm x.r = x.r

private theorem norm_push {l : Tape} (h : norm l = l) (b : Bool) :
    norm (push b l) = push b l := by
  have h1 : norm (b::l) = push b l := by
    change push b (norm l) = _
    rw [h]
  cases b <;> cases l <;> exact h1

private theorem norm_tail {l : Tape} (h : norm l = l) : norm l.tail = l.tail := by
  rw [← nt,h]

theorem canonical_step {x : Conf} (h : Canonical x) : Canonical (step x) := by
  unfold step
  cases action x.s x.h with
  | mk b a =>
    cases a with
    | mk d s =>
      cases d
      · exact ⟨norm_tail h.1,norm_push h.2 b⟩
      · exact ⟨norm_push h.1 b,norm_tail h.2⟩

theorem canonical_blank_run (t : ℕ) : Canonical (run step blank t) := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih => exact canonical_step ih

private theorem norm_nil_of_zero (l : Tape) (h : ∀ n, halfRead l n = false) :
    norm l = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : a = false := h 0
    have hl : norm l = [] := ih (fun n => h (n+1))
    change push a (norm l) = []
    rw [ha,hl]
    rfl

private theorem norm_ext (l r : Tape) (h : ∀ n, halfRead l n = halfRead r n) :
    norm l = norm r := by
  induction l generalizing r with
  | nil =>
    symm
    apply norm_nil_of_zero
    intro n
    rw [← h]
    simp [halfRead]
  | cons a l ih =>
    cases r with
    | nil =>
      apply norm_nil_of_zero
      intro n
      rw [h]
      simp [halfRead]
    | cons b r =>
      have e : a = b := h 0
      have eq := ih r (fun n => h (n+1))
      change push a (norm l) = push b (norm r)
      rw [e,eq]

theorem readout_injective {x y : Conf} (hx : Canonical x) (hy : Canonical y)
    (h : readout x = readout y) : x=y := by
  have es : x.s = y.s := congrArg Prod.fst h
  have eq : ∀ i, cell x i = cell y i := congrFun (congrArg Prod.snd h)
  have eh : x.h = y.h := eq 0
  have el : norm x.l = norm y.l := by
    apply norm_ext
    intro i
    rw [←cell_left,←cell_left,eq]
  have er : norm x.r = norm y.r := by
    apply norm_ext
    intro i
    rw [←cell_right,←cell_right,eq]
  rw [hx.1,hy.1] at el
  rw [hx.2,hy.2] at er
  cases x
  cases y
  exact Conf.mk.injEq .. |>.mpr ⟨es,el,eh,er⟩

theorem readout_reachable {x y : Conf} (hx : Go blank x) (hy : Go blank y) :
    readout x = readout y ↔ x=y := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact ⟨readout_injective (canonical_blank_run i) (canonical_blank_run j),congrArg readout⟩

theorem full_repeat_iff (i j : ℕ) :
    run fullStep fullBlank i = run fullStep fullBlank j ↔
    run step blank i = run step blank j := by
  rw [full_run,full_run]
  exact ⟨readout_injective (canonical_blank_run i) (canonical_blank_run j),congrArg readout⟩

def FullNoRepeat :=
  ∀ i j : ℕ, i < j → run fullStep fullBlank i ≠ run fullStep fullBlank j

theorem full_no_repeat_iff : FullNoRepeat ↔ NoRepeat := by
  exact ⟨fun h i j lt e => h i j lt ((full_repeat_iff i j).mpr e),
    fun h i j lt e => h i j lt ((full_repeat_iff i j).mp e)⟩

/-- Equality compares the state and all integer-indexed bits. -/
theorem full_equivalence : FullNoRepeat ↔ GB := full_no_repeat_iff.trans actual_equivalence

theorem full_boot : run fullStep fullBlank 26 = fullPair 2 2 := by
  rw [full_run,boot,readout_pair]

private theorem squeezed (p q : ℕ) : norm (w p ++ false :: w (q+1)) = w p ++ false :: w (q+1) := by
  have ones (n : ℕ) : norm (w n) = w n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change push true (norm (w n)) = true :: w n
      rw [ih]
      rfl
  induction p with
  | zero =>
    change push false (norm (w (q+1))) = false :: w (q+1)
    rw [ones]
    rfl
  | succ p ih =>
    change push true (norm (w p ++ false :: w (q+1))) = true :: (w p ++ false :: w (q+1))
    rw [ih]
    rfl

theorem full_pair_iff (t p q : ℕ) :
    run fullStep fullBlank t = fullPair p q ↔ run step blank t = pair p q := by
  rw [full_run,←readout_pair]
  exact ⟨readout_injective (canonical_blank_run t) ⟨rfl,squeezed p q⟩,congrArg readout⟩

theorem full_unit_iff_first_bad (q : ℕ) :
    (∃ t, run fullStep fullBlank t = fullPair 1 q) ↔ FirstBad (q+1) := by
  simp only [full_pair_iff]
  exact unit_iff_first_bad ordinary_checked q

theorem full_first_repeat_at_unit {t q : ℕ} (u : run fullStep fullBlank t = fullPair 1 q) :
    run fullStep fullBlank (t+1) = run fullStep fullBlank (t+3) ∧
    ∀ i j, i<j → j<t+3 → run fullStep fullBlank i ≠ run fullStep fullBlank j := by
  obtain ⟨e,prev⟩ := first_repeat_at_unit ordinary_checked ((full_pair_iff t 1 q).mp u)
  exact ⟨(full_repeat_iff _ _).mpr e,
    fun i j lt bound h => prev i j lt bound ((full_repeat_iff _ _).mp h)⟩

theorem full_any_repeat {i j : ℕ} (lt : i < j)
    (e : run fullStep fullBlank i = run fullStep fullBlank j) :
    ∃ k, 90000000 ≤ k ∧ FirstBad (2*k+4) ∧ clock k + 3 ≤ 3*i ∧ clock k + 9 ≤ 3*j :=
  any_repeat lt ((full_repeat_iff i j).mp e)

theorem full_distinct {i j : ℕ} (lt : i<j) (b : j≤87480001944000043200000360000030) :
    run fullStep fullBlank i ≠ run fullStep fullBlank j :=
  fun e => distinct lt b ((full_repeat_iff i j).mp e)

theorem full_never_revisited {i j : ℕ} (lt : i<j) (b : i≤87480001944000043200000360000028) :
    run fullStep fullBlank i ≠ run fullStep fullBlank j :=
  fun e => never_revisited lt b ((full_repeat_iff i j).mp e)
end New18

#print axioms New18.readout_step
#print axioms New18.readout_reachable
#print axioms New18.full_boot
#print axioms New18.full_equivalence
#print axioms New18.full_unit_iff_first_bad
#print axioms New18.full_first_repeat_at_unit
#print axioms New18.full_any_repeat
#print axioms New18.full_distinct
#print axioms New18.full_never_revisited
