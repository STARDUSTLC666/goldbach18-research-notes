import MoveTriples
/-! All unsuccessful turns take even time, all mergers take odd time.
A first failure in layer k leaves the unit input at time k modulo two. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace New18.Motion
open Tick Orbit
variable {p q k n t d : ℕ}

lemma inside_parity (u s a b : ℕ) : inside u s a b%2=u%2 := by
  induction u generalizing s a b with
  | zero => rfl
  | succ u ih =>
    cases b with
    | zero =>
      rw [inside]
      have := ih (s+1) 0 a
      omega
    | succ b =>
      rw [inside]
      have := ih (s+1) (a+1) b
      omega

lemma part_parity (n t d : ℕ) :
    part n t d%2 = if d ∣ n then (d+1)%2 else 0 := by
  unfold part
  have := inside_parity t 1 0 (d-1)
  split <;> omega

lemma scan_parity (e : t+d+1=n) (hd : 0<d) :
    ((1+n)+(scan n t d).2)%2=(scan n t d).1%2 := by
  induction d generalizing t with
  | zero => omega
  | succ d ih =>
    have u := part_parity n t (d+1)
    by_cases v : d+1 ∣ n
    · simp only [scan,ite_eq_left v] at u ⊢
      omega
    have d0 : 0<d := by
      by_contra! h
      rw [show d=0 by omega] at v
      exact v (one_dvd _)
    have x := ih (t:=t+1) (by omega) d0
    simp only [scan,ite_eq_right v] at u ⊢
    omega

lemma block_parity (h : 2≤n) : blockCost n%2=key n%2 :=
  scan_parity (by omega : 0+(n-1)+1=n) (by omega)

lemma key_prime (h : n.Prime) : key n=n+1 := by
  have l := h.two_le
  obtain ⟨a,_,lt,dv,_,m,_⟩ := scanned [] [] n 0 (n-1) (by omega) (by omega)
    (by intro b p q;omega)
  have z := (h.eq_one_or_self_of_dvd a dv).resolve_right (by omega)
  unfold key
  omega

theorem turn_parity (hp : 2≤p) (hq : 2≤q) :
    turn p q%2=1 ↔ p.Prime ∧ q.Prime := by
  have a := block_parity hp
  have b := block_parity hq
  unfold turn
  by_cases h : p.Prime
  · rw [key_prime h] at a
    rw [ite_eq_left h,and_iff_right h]
    by_cases f : q.Prime
    · rw [key_prime f] at b
      rw [ite_eq_left f]
      exact iff_of_true (by omega) f
    rw [ite_eq_right f]
    exact iff_of_false (by omega) f
  rw [ite_eq_right h]
  exact iff_of_false (by omega) (fun z => h z.1)

lemma layer_parity (hp : 1≤p) (hq : 2≤q) :
    layer p q%2=1 ↔ Winning p q := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero => exact iff_of_false (by rw [layer];decide) (fun w => by have := Tick.witness w; omega)
    | succ p =>
      have l : 2≤p+2 := by omega
      have h := turn_parity l hq
      rw [layer]
      by_cases ok : (p+2).Prime ∧ q.Prime
      · rw [ite_eq_left ok,Nat.add_zero]
        exact iff_of_true (h.mpr ok) ⟨_,_,ok.1,ok.2,rfl,le_rfl⟩
      rw [ite_eq_right ok]
      have z := mt h.mp ok
      have step : Winning (p+2) q ↔ Winning (p+1) (q+1) := by
        refine ⟨fun v => beyond v ok,?_⟩
        rintro ⟨a,b,x,y,c,d⟩
        exact ⟨a,b,x,y,by omega,by omega⟩
      rw [step,← ih (q:=q+1) (by omega) (by omega)]
      omega

theorem width_parity (k : ℕ) :
    width k%2=1 ↔ Represents (2*k+4) := by
  rw [width,layer_parity (by omega) (by decide)]
  refine ⟨fun h => represented (p:=2*k+2) (q:=2) h,?_⟩
  rintro ⟨a,b,x,y,c⟩
  have := y.two_le
  exact ⟨a,b,x,y,by omega,by omega⟩

theorem clock_parity (h : Prior k) : schedule k%2=k%2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have z := ih (fun n l => h n (by omega))
    have b := (width_parity k).mpr (h _ (by omega) (by omega) (by omega))
    rw [schedule]
    omega

theorem bad_parity (h : FirstBad (2*k+4)) : schedule (k+1)%2=k%2 := by
  have z := clock_parity (k:=k) h.2.2.2
  have b := mt (width_parity k).mp h.2.2.1
  rw [schedule]
  omega
end New18.Motion
#print axioms New18.Motion.turn_parity
#print axioms New18.Motion.width_parity
#print axioms New18.Motion.bad_parity
