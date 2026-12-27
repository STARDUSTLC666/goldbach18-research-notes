import TickLayer
/-! Detection on a single neighboring cell at specified integer times. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
namespace New18.Tick
variable {t q k n i j : ℕ}

def bit (t : ℕ) : Bool := (run fullStep fullBlank t).2 (-1)
def probe (k : ℕ) := schedule (k+1) + 3

lemma from_unit (h : run step blank t = pair 1 q) (lt : t<i) : bit i = true := by
  rw [bit,full_run,show i=t+(i-t-1+1) by omega,run_add,h]
  rcases unit_tail q (i-t-1) with u|u <;> rw [u] <;> rfl

lemma from_top (h : Prior k) : bit (schedule k + 3) = false := by
  have e : run step blank (schedule k) = pair (2*k+2) 2 := arrive h
  rw [bit,full_run,run_add,e]
  rfl

theorem bad_before (ng : ¬Prior k) : ∃ r, r<k ∧ FirstBad (2*r+4) := by
  by_contra h
  apply ng
  intro n lt ev ge
  by_contra no
  obtain ⟨m,g⟩ := first_bad_of_failure ev ge no
  have le : m ≤ n := le_of_not_gt (fun b => no (g.2.2.2 _ b ev ge))
  have := g.1
  have := g.2.1
  exact h ⟨(m-4)/2,by omega,by rwa [show 2*((m-4)/2)+4=m by omega]⟩

theorem probe_iff (k : ℕ) :
    bit (probe k) = false ↔ ∀ n, n%2=0 → 4≤n → n≤2*k+4 → Represents n := by
  have a : bit (probe k) = false ↔ Prior (k+1) := by
    refine ⟨fun z => ?_,from_top⟩
    by_contra h
    obtain ⟨r,l,b⟩ := bad_before h
    have u := increasing.monotone (show r+1 ≤ k+1 by omega)
    have y := from_unit (at_bad b) (show schedule (r+1)<probe k by unfold probe;omega)
    rw [y] at z
    contradiction
  rw [a]
  exact ⟨fun f n e l u => f n (by omega) e l,fun f n h e l => f n e l (by omega)⟩

theorem left_forever : FullNoRepeat ↔ ∀ m, ∃ t, m≤t ∧ bit t=false := by
  constructor
  · intro nr m
    have h := (probe_iff m).mpr (fun n e l _ => full_equivalence.mp nr n e l)
    have a : m+1 ≤ schedule (m+1) := increasing.id_le (m+1)
    exact ⟨probe m, by unfold probe;omega,h⟩
  intro h
  rw [full_equivalence]
  by_contra ng
  obtain ⟨n,t,_,u,_⟩ := forced_cycle ordinary_checked ng
  obtain ⟨i,l,b⟩ := h (t+1)
  rw [from_unit u l] at b
  contradiction

theorem left_schedule : FullNoRepeat ↔ ∀ k, bit (probe k)=false := by
  rw [full_equivalence]
  exact ⟨fun h k => (probe_iff k).mpr (fun n e l _ => h n e l),
    fun h n e l => (probe_iff n).mp (h n) n e l (by omega)⟩

theorem first_repeat (h : FirstBad (2*k+4)) :
    run fullStep fullBlank (schedule (k+1)+1) = run fullStep fullBlank (probe k) ∧
      ∀ i j, i<j → j<probe k → run fullStep fullBlank i ≠ run fullStep fullBlank j :=
  full_first_repeat_at_unit ((full_pair_iff _ _ _).mpr (at_bad h))

lemma unit_collide (h : run step blank t = pair 1 q) (lt : i<j) :
    run step blank i = run step blank j ↔ t<i ∧ i%2=j%2 := by
  have eq : ∀ m, t<m → run step blank m =
      if m%2=t%2 then unitF q else unitM q := by
    intro m l
    by_cases b : m%2=t%2
    · rw [ite_eq_left b,show m=t+(2*((m-t-2)/2)+2) by omega,run_add,h]
      exact (unit_cycle _ _).2
    rw [ite_eq_right b,show m=t+(2*((m-t-1)/2)+1) by omega,run_add,h]
    exact (unit_cycle _ _).1
  constructor
  · intro e
    have f : t<i := by
      by_contra no
      exact safe_before_O ordinary_checked lt (by omega : i≤t) (by rw [h];rfl) e
    refine ⟨f,?_⟩
    rw [eq i f,eq j (by omega)] at e
    split at e <;> split at e <;> first | omega | cases congrArg Conf.s e
  rintro ⟨a,b⟩
  rw [eq i a,eq j (by omega),b]

theorem collision_iff (lt : i<j) :
    run fullStep fullBlank i = run fullStep fullBlank j ↔
      ∃ k, FirstBad (2*k+4) ∧ schedule (k+1)<i ∧ i%2=j%2 := by
  rw [full_repeat_iff]
  constructor
  · intro e
    obtain ⟨k,_,h,_⟩ := any_repeat lt e
    exact ⟨k,h,(unit_collide (at_bad h) lt).mp e⟩
  rintro ⟨k,h,u⟩
  exact (unit_collide (at_bad h) lt).mpr u

end New18.Tick
#print axioms New18.Tick.probe_iff
#print axioms New18.Tick.left_forever
#print axioms New18.Tick.left_schedule
#print axioms New18.Tick.first_repeat
#print axioms New18.Tick.collision_iff
