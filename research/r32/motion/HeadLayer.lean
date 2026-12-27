import HeadTurn
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace New18.Head
open Orbit
open Tick (turn layer width)
variable {p q m n i j t k : ℕ} {x : Conf}

theorem layer_pass (hq : 2≤q) (ok : Winning p q) :
    Closes (pair p q) (p+q) (layer p q) := by
  induction p generalizing q with
  | zero => have := Tick.witness ok;omega
  | succ p ih =>
    cases p with
    | zero => have := Tick.witness ok;omega
    | succ p =>
      rw [layer]
      by_cases w : (p+2).Prime ∧ q.Prime
      · rw [ite_eq_left w,Nat.add_zero]
        exact turn_pass w.1 w.2
      rw [ite_eq_right w]
      have h := ih (q:=q+1) (by omega) (Tick.beyond ok w)
      rw [show p+1+(q+1)=p+2+q by omega] at h
      have b := turn_fail (by omega : 2≤p+2) hq w
      exact h.prepend (b.pad rfl (by intros;exact ⟨by omega,by omega⟩))

def Stops (x : Conf) (n t : ℕ) :=
  Box x (pair 1 (n-1)) t 0 (-2) (n+3:ℤ) ∧ ∃ i≤t, shift x i=(n+3:ℤ)

theorem layer_fail (hp : 2≤p) (hq : 2≤q) (bad : ¬Winning p q) :
    Stops (pair p q) (p+q) (layer p q) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero => omega
    | succ p =>
      have w : ¬((p+2).Prime ∧ q.Prime) := fun z => bad ⟨_,_,z.1,z.2,rfl,le_rfl⟩
      rw [layer,ite_eq_right w]
      have b := turn_fail hp hq w
      by_cases z : p=0
      · subst p
        rw [layer,Nat.add_zero,Stops,show 2+q-1=q+1 by omega]
        obtain ⟨i,l,v⟩ := trial_edge Nat.prime_two hq
        exact ⟨b.pad rfl (by intros;exact ⟨by omega,by omega⟩),i,l,by omega⟩
      have no : ¬ Winning (p+1) (q+1) := by
        rintro ⟨a,b,c,d,e,f⟩
        exact bad ⟨a,b,c,d,by omega,by omega⟩
      have f := ih (by omega) (by omega) no
      rw [show p+1+(q+1)=p+2+q by omega] at f
      obtain ⟨c,i,l,v⟩ := f
      refine ⟨(b.next c).pad (by omega) (by intros;repeat' apply And.intro;all_goals omega),
        turn (p+2) q+i,by omega,?_⟩
      rw [b.later,zero_add]
      exact v

theorem successful (h : Represents (2*k+4)) :
    Closes (pair (2*k+2) 2) (2*k+4) (width k) := by
  obtain ⟨a,b,u,v,w⟩ := h
  have := v.two_le
  exact layer_pass (by decide) ⟨a,b,u,v,by omega,by omega⟩

theorem failed (h : ¬Represents (2*k+4)) :
    Stops (pair (2*k+2) 2) (2*k+4) (width k) :=
  layer_fail (by omega) (by decide) (fun v => h (represented (p:=2*k+2) (q:=2) v))

/-- The last two new sites first visited in the layer are reached on
successive steps, exactly n+11 and n+10 steps before its end. -/
theorem Closes.peak (v : Closes x n t) :
    ∃ s, t=s+(n+12) ∧ (∀ i≤s, shift x i≤(n+3:ℤ)) ∧
    shift x s=(n+3:ℤ) ∧ shift x (s+1)=(n+4:ℤ) ∧ shift x (s+2)=(n+5:ℤ) ∧
    ∀ i, s≤i → i≤t → -1≤shift x i := by
  obtain ⟨s,y,rfl,a,b,c,d⟩ := v
  refine ⟨s,rfl,fun _ h => (a.fits h).2,a.net,by rw [a.later,c];omega,
    by rw [a.later,d];omega,?_⟩
  intro i l h
  have w := (b.fits (m:=i-s) (by omega)).1
  rw [show i=s+(i-s) by omega,a.later]
  omega

theorem Closes.retreat (v : Closes x n t) (l : i≤j) (h : j≤t) :
    shift x i≤(n+9:ℤ)+3*shift x j := by
  have w := v.box.fits (l.trans h)
  have z := v.box.fits h
  obtain ⟨s,_,c,_,_,_,d⟩ := v.peak
  by_cases e : i≤s
  · have := c _ e;omega
  have := d j (by omega) h
  omega

end New18.Head
#print axioms New18.Head.successful
#print axioms New18.Head.failed
#print axioms New18.Head.Closes.peak
#print axioms New18.Head.Closes.retreat
