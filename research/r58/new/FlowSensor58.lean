import FlowSilent58
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow58
open Head Rotor34 Flow41 Orbit31 Control Contact36
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}


variable {r : ℕ}

/-- The observer uses just one fixed physical tape square. No head
position, states, visits or clock function enter its definition. -/
def pulse (c : ℤ) (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pulse c t n + if Flow41.square (t+n) c=false ∧ Flow41.square (t+n+1) c=true then 1 else 0

lemma pulse_add (c : ℤ) (t n m : ℕ) :
    pulse c t (n+m)=pulse c t n+pulse c (t+n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [←Nat.add_assoc,pulse,ih,pulse,←Nat.add_assoc t,Nat.add_assoc]

lemma pulse_mono (c : ℤ) (t : ℕ) (e : i≤j) : pulse c t i ≤ pulse c t j := by
  rw [show j=i+(j-i) by omega,pulse_add];omega

theorem sensor (g : Reached t X c) (l : ℤ) (n : ℕ) :
    pulse l t n = spark (journal X (l-c) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := Span47.follow g n
    rw [pulse,ih,Contact36.journal,spark_add]
    congr 1
    unfold Flow41.square
    rw [Contact36.by_write]
    by_cases v : l=pos (t+n)
    · rw [ite_eq_left v,ite_eq_left (show shift X n=l-c by omega),v,Contact36.by_head]
      have y : mark (t+n)=token (run step X n) := by rw [mark,run_add,g.config]
      rw [←y]
      simp only [spark,List.filter_cons,lights]
      have eq (d : Bool) : ((!d)=true) ↔ d=false := by cases d <;> decide
      simp only [Bool.and_eq_true,eq]
      split <;> rfl
    rw [ite_eq_right v,ite_eq_right (show shift X n≠l-c by omega)]
    simp [spark]

def Lifetime (k t r : ℕ) := (∀ n, pulse ((k:ℤ)-1) t n ≤ r) ∧
  ∃ N, ∀ n, N≤n → pulse ((k:ℤ)-1) t n=r

theorem lifetime (g : Good k) (u : Limit k r) (v : r≤2*k+2) :
    Lifetime k (Flow54.start k) (2*k+2-r) := by
  let N := Flow40.march (2*k+2) 2
  have f (n : ℕ) (e : N≤n) : pulse ((k:ℤ)-1) (Flow54.start k) n=2*k+2-r := by
    rw [sensor (Flow54.beginning g),show (k:ℤ)-1-k= -1 by omega,
      stable (by omega) (by decide) e,ledger u v (by omega) (by decide),exact_spark]
  refine ⟨?_,N,f⟩
  intro n
  exact (pulse_mono _ _ (le_max_left n N)).trans_eq (f _ (le_max_right _ _))

theorem successful (g : Good (k+1)) :
    ∃ r, k+2 ≤ r ∧ r≤2*k+2 ∧ Limit k r ∧ Lifetime k (Flow54.start k) (2*k+2-r) := by
  obtain ⟨r,h,l,v⟩ := first_success g
  exact ⟨r,h,l,v,lifetime g.prev v l⟩

theorem failed (b : Broken k) : Lifetime k (Flow54.start k) (2*k+1) := by
  simpa only [show 2*k+2-1=2*k+1 by omega] using lifetime b.1 (first_failed b) (by omega)

end New18.Room.Flow58
#print axioms New18.Room.Flow58.sensor
#print axioms New18.Room.Flow58.lifetime
#print axioms New18.Room.Flow58.successful
#print axioms New18.Room.Flow58.failed
