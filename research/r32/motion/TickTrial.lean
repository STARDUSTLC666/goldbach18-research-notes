import Delay
/-! Exact arithmetic cost of one block of the R-start machine. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
namespace New18.Tick
variable {x y z' : Conf} {u v : ℕ}

def At (x y : Conf) (u : ℕ) := run step x u = y
theorem join (a : At x y u) (b : At y z' v) : At x z' (u+v) := by
  unfold At at *
  rw [run_add,a,b]

def inside : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | u+1, s, a, 0 => 2*s+2*a+9 + inside u (s+1) 0 a
  | u+1, s, a, b+1 => 2*s+2*b+7 + inside u (s+1) (a+1) b

theorem inner_time (l r : Tape) (d u s a b : ℕ) (hd : a+b+1=d) :
    Track (inner l r u s a b)
      (inner l r 0 (u+s) ((a+u)%d) (d-1-(a+u)%d)) (inside u s a b) := by
  induction u generalizing s a b with
  | zero =>
    rw [Nat.zero_add,Nat.add_zero,Nat.mod_eq_of_lt (by omega : a < d),
      show d-1-a = b by omega]
    rfl
  | succ u ih =>
    rw [show u+1+s = u+(s+1) by omega]
    cases b with
    | zero =>
      rw [show a+(u+1) = u+d by omega,Nat.add_mod_right,inside]
      have rest := ih (s+1) 0 a (by omega)
      rw [Nat.zero_add] at rest
      apply join_trace (wrapTrace l r u s a) rest
      omega
    | succ b =>
      rw [show a+(u+1) = a+1+u by omega,inside]
      apply join_trace (advance l r u s a b) (ih (s+1) (a+1) b (by omega))
      omega
where
  join_trace {x y z : Conf} {i j k : ℕ} (h : Track x y i) (g : Track y z j)
      (m : i+j=k) : Track x z k := m ▸ h.next g

def part (n t d : ℕ) :=
  d+3 + inside t 1 0 (d-1) + (if d ∣ n then t+4 else t+d+3)

theorem part_time (l r : Tape) (n t d : ℕ) (hd : 0<d) (e : t+d+1=n) :
    Track (trial l r t d)
      (if d ∣ n then finish l r (t+3) (d-1) else trial l r (t+1) (d-1)) (part n t d) := by
  have h := startTrace l r t (d-1)
  rw [Nat.sub_add_cancel hd] at h
  have g := inner_time l r d t 1 0 (d-1) (by omega)
  rw [Nat.zero_add] at g
  have w := h.next g
  have lt := Nat.mod_lt t hd
  unfold part
  by_cases v : d ∣ n
  · have hz := (counter_zero hd e).mpr v
    rw [hz,show t%d=d-1 by omega] at w
    rw [ite_eq_left v,ite_eq_left v]
    convert w.next (doneTrace l r t (d-1)) using 1
    omega
  have hz := mt (counter_zero hd e).mp v
  obtain ⟨b,hb⟩ : ∃ b, d-1-t%d=b+1 := ⟨d-1-t%d-1,by omega⟩
  rw [hb] at w
  have j := w.next (failTrace l r t (t%d) b)
  rw [show t%d+(b+1)=d-1 by omega] at j
  rw [ite_eq_right v,ite_eq_right v]
  convert j using 1
  omega

def scan (n : ℕ) : ℕ → ℕ → ℕ × ℕ
  | _, 0 => (0,0)
  | t, d+1 =>
    let a := part n t (d+1)
    if (d+1) ∣ n then (t+3,a)
    else
      let b := scan n (t+1) d
      (b.1,a+b.2)

theorem scanned (l r : Tape) (n t d : ℕ) (hd : 0<d) (e : t+d+1=n)
    (past : ∀ k, d < k → k < n → ¬ k ∣ n) :
    ∃ f, 0 < f ∧ f < n ∧ f ∣ n ∧ (∀ k, f < k → k < n → ¬ k ∣ n) ∧
    (scan n t d).1 + f = n+2 ∧
    Track (trial l r t d) (finish l r (scan n t d).1 (f-1)) (scan n t d).2 := by
  induction d generalizing t with
  | zero => omega
  | succ d ih =>
    have h := part_time l r n t (d+1) hd e
    by_cases v : (d+1) ∣ n
    · simp only [scan,ite_eq_left v] at h ⊢
      exact ⟨d+1,hd,by omega,v,past,by omega,h⟩
    have h' : 0<d := by
      by_contra! no
      rw [show d=0 by omega] at v
      exact v (one_dvd n)
    obtain ⟨f,a,b,c,u,w,g⟩ := ih (t+1) h' (by omega) (by
      intro k lk kn
      by_cases eq : k=d+1
      · exact eq.symm ▸ v
      exact past k (by omega) kn)
    simp only [scan,ite_eq_right v,Nat.add_sub_cancel] at h ⊢
    exact ⟨f,a,b,c,u,w,h.next g⟩

def key (n : ℕ) := (scan n 0 (n-1)).1
def blockCost (n : ℕ) := 1+n+(scan n 0 (n-1)).2

theorem block_time (l r : Tape) (n : ℕ) (hn : 2≤n) :
    (n.Prime → At (entry l r n) (finish l r (n+1) 0) (blockCost n)) ∧
    (¬n.Prime → ∃ b, key n + b = n ∧
      At (entry l r n) (finish l r (key n) (b+1)) (blockCost n)) := by
  obtain ⟨d,a,b,c,v,e,h⟩ := scanned l r n 0 (n-1) (by omega) (by omega) (by intro k l u;omega)
  have f := ((initTrace l r n hn).next h).erase (by intro e;cases e)
  have u : At (entry l r n) (finish l r (key n) (d-1)) (blockCost n) := by
    unfold At blockCost
    rw [Nat.add_assoc,run_add]
    exact f.1
  change key n+d=n+2 at e
  constructor
  · intro pr
    have eq := (pr.eq_one_or_self_of_dvd d c).resolve_right (by omega)
    rwa [show key n=n+1 by omega,show d-1=0 by omega] at u
  intro np
  have l : 2≤d := by
    by_contra no
    exact np (Nat.prime_def_lt'.mpr ⟨hn,fun k hk hkn => v k (by omega) hkn⟩)
  exact ⟨d-2,by omega,by rw [show d-2+1=d-1 by omega];exact u⟩
end New18.Tick
#print axioms New18.Tick.inner_time
#print axioms New18.Tick.part_time
#print axioms New18.Tick.block_time
