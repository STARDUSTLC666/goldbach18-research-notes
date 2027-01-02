import StreamRows
/-! An exact signal contract for a half-open interval between consecutive cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace QuickStream
open ZeroStart ZeroStart.Glory ZeroStart.Ascent ZeroStart.Ascent.S

/- At least the first sweep is unavoidable on every row. -/
theorem gWalk (e t : Nat) (le : t ≤ e) (l r : Bits) :
    run (pic (Lpos G (pad true e l) r)) t =
      pic (Lpos G (pad true (e-t) l) (pad false t r)) := by
  induction t generalizing e r with
  | zero =>
    rw [Nat.sub_zero]
    rfl
  | succ t ih =>
    obtain ⟨e,rfl⟩ : ∃ k, e=k+1 := ⟨e-1,by omega⟩
    rw [pad_s,Nat.succ_sub_succ_eq_sub,←pad_append]
    have m : go (pic (Lpos G (true :: pad true e l) r)) =
        pic (Lpos G (pad true e l) (false::r)) :=
      move G (pad true e l) (true::r) (false,false,G) rfl
    change run (go _) t=_
    rw [m]
    exact ih _ (by omega) _

theorem sweeping (n t : Nat) (big : 8≤n) (le : t≤n-4) :
    (run (line n) t).1=6 ∧ (0<t → (run (line n) t).2 1=false) := by
  have e : line n=pic (Lpos G (pad true (n-4) (pad false 4 []))
      [true,false,true,false]) := by
    rw [show n-4=n-5+1 by omega,pad_s]
    rfl
  rw [e,gWalk _ _ le]
  refine ⟨rfl,?_⟩
  cases t with
  | zero => omega
  | succ t =>
    rw [pad_s false]
    exact fun _ => rfl

theorem duration {n t : Nat} (big : 8≤n) (e : run (line n) t = line (n+2)) :
    n≤t+3 := by
  cases t with
  | zero => exact False.elim (distinctLine _ big e)
  | succ t =>
    by_contra! h
    have v := (sweeping n (t+1) big (by omega)).2 (by omega)
    rw [e] at v
    exact (by decide : ¬ true=false) v

theorem delay {n t : Nat} (big : 8≤n) (e : alarm (run (line n) t)) : n≤t+3 := by
  by_contra! h
  have v := (sweeping n t big (by omega)).1
  exact (by decide : (6:Fin 16)≠12) (v.symm.trans e.1)

structure Window (n d a : Nat) : Prop where
  reached : run (line n) d=line (n+2)
  interior : a<d
  exactTime : ∀ i, i<d → (alarm (run (line n) i) ↔ BadEven n ∧ i=a)
  readout : BadEven n → run (line n) a=report n

theorem splitBad {n a u : Nat} (bad : BadEven n)
    (q : Quiet (line n) (report n) a)
    (r : Quiet (go (report n)) (line (n+2)) u) : Window n (a+1+u) a := by
  have eq : run (line n) (a+1) = go (report n) := by
    rw [runAdd,q.1]
    rfl
  refine ⟨by rw [runAdd,eq,r.1],by omega,?_,fun _ => q.1⟩
  intro i hi
  rcases lt_trichotomy i a with h|h|h
  · exact iff_of_false (q.2 i h) (by omega)
  · subst i
    rw [q.1]
    exact iff_of_true (reportAlarm n) ⟨bad,rfl⟩
  obtain ⟨j,hj⟩ : ∃ j, i=a+1+j := ⟨i-(a+1),by omega⟩
  subst i
  rw [runAdd,eq]
  exact iff_of_false (r.2 j (by omega)) (by omega)

theorem windows (n : Nat) (big : 8≤n) (ev : Even n) : ∃ d a, Window n d a := by
  rcases row n [] [] big ev with ⟨miss,p⟩|⟨pair,p⟩
  · obtain ⟨a,q⟩ := exhausted n big p
    obtain ⟨u,r⟩ := resume n big ev
    have bad : BadEven n := ⟨by omega,ev,fun i j ip jp e => miss ⟨i,j,ip,jp,e⟩⟩
    exact ⟨_,_,splitBad bad q r⟩
  obtain ⟨d,q⟩ := succeed n big p
  have t := duration big q.1
  obtain ⟨i,j,ip,jp,h⟩ := pair
  have good : ¬BadEven n := fun w => w.2.2 i j ip jp h
  exact ⟨d,0,q.1,by omega,
    fun k l => iff_of_false (q.2 k l) (fun e => good e.1),fun b => False.elim (good b)⟩

end QuickStream
#print axioms QuickStream.windows
#print axioms QuickStream.duration
