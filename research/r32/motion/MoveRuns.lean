import MoveWords
/-! Exact initial sweeps of an even layer. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace New18.Motion
variable {x y v : Conf} {m n : ℕ} {d : Bool}

def goDir (x : Conf) := (action x.s x.h).2.1
def Sweep (d : Bool) (x y : Conf) (n : ℕ) : Prop :=
  run step x n=y ∧ ∀ i, i<n → goDir (run step x i)=d

theorem Sweep.next (a : Sweep d x y m) (b : Sweep d y v n) : Sweep d x v (m+n) := by
  refine ⟨by rw [run_add,a.1,b.1],fun i l => ?_⟩
  by_cases h : i<m
  · exact a.2 i h
  rw [show i=m+(i-m) by omega,run_add,a.1]
  exact b.2 _ (by omega)

theorem right1 {s t : State} {a b : Bool} (h : action s a = (b,true,t)) (l r : Tape) :
    Sweep true (R s l (a::r)) (R t (b::l) r) 1 := by
  refine ⟨rstep h l r,fun i e => ?_⟩
  rw [show i=0 by omega]
  change (action s a).2.1=true
  rw [h]

theorem left1 {s t : State} {a b : Bool} (h : action s a = (b,false,t)) (l r : Tape) :
    Sweep false (L s (a::l) r) (L t l (b::r)) 1 := by
  refine ⟨lstep h l r,fun i e => ?_⟩
  rw [show i=0 by omega]
  change (action s a).2.1=false
  rw [h]

theorem rights {s : State} {a b : Bool}
    (h : action s a = (b,true,s)) (n : ℕ) (l r : Tape) :
    Sweep true (R s l (List.replicate n a ++ r)) (R s (List.replicate n b ++ l) r) n := by
  induction n generalizing l with
  | zero => exact ⟨rfl,fun _ e => by omega⟩
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    have z := (right1 h l (List.replicate n a ++ r)).next (ih (b::l))
    rw [Nat.add_comm 1] at z
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    exact z

theorem lefts {s : State} {a b : Bool}
    (h : action s a = (b,false,s)) (n : ℕ) (l r : Tape) :
    Sweep false (L s (List.replicate n a ++ l) r) (L s l (List.replicate n b ++ r)) n := by
  induction n generalizing r with
  | zero => exact ⟨rfl,fun _ e => by omega⟩
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    have z := (left1 h (List.replicate n a ++ l) r).next (ih (b::r))
    rw [Nat.add_comm 1] at z
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    exact z

theorem initialRight (l r : Tape) (hn : 2≤n) :
    Sweep true (entry l r n) (trial l r 0 (n-1)) (n+1) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
  unfold entry trial
  simp only [List.append_assoc]
  rw [ws,List.cons_append,ws,List.cons_append]
  have a := right1 (show action .O true=(true,true,.M) from rfl) (false::l)
    (true::(w (k+1) ++ false::r))
  have b := right1 (show action .M true=(true,true,.F) from rfl) (true::false::l)
    (w (k+1) ++ false::r)
  have c := rights (show action .F true=(false,true,.F) from rfl) (k+1)
    (true::true::false::l) (false::r)
  have v := (a.next b).next c
  rw [show 1+1+(k+1)=k+2+1 by omega] at v
  exact v

theorem initialLeft (l r : Tape) (t b : ℕ) :
    Sweep false (trial l r t (b+1)) (inner l r t 1 0 b) (b+4) := by
  unfold trial inner
  simp only [List.append_assoc]
  rw [flipR,show b+4=1+(1+(b+(1+1))) by omega]
  refine Sweep.next (left1 (show action .F false=(false,false,.M) from rfl) _ _) ?_
  rw [zs,List.cons_append]
  refine Sweep.next (left1 (show action .M false=(true,false,.G) from rfl) _ _) ?_
  refine Sweep.next (lefts (show action .G false=(false,false,.G) from rfl) b _ _) ?_
  rw [ws,List.cons_append]
  refine Sweep.next (left1 (show action .G true=(true,false,.H) from rfl) _ _) ?_
  rw [ws,List.cons_append]
  exact left1 (show action .H true=(false,false,.I) from rfl) _ _

theorem retryRight (l r : Tape) (b : ℕ) :
    Sweep true (inner l r 0 1 0 (b+1)) (trial l r 1 (b+1)) (b+5) := by
  unfold inner trial
  simp only [List.append_assoc,List.cons_append,List.nil_append,w0]
  rw [flipL,show b+5=1+(1+(1+(1+(b+1)))) by omega]
  refine Sweep.next (right1 (show action .I false=(false,true,.A) from rfl) _ _) ?_
  refine Sweep.next (right1 (show action .A false=(true,true,.A) from rfl) _ _) ?_
  refine Sweep.next (right1 (show action .A true=(true,true,.K) from rfl) _ _) ?_
  rw [zs,List.cons_append]
  refine Sweep.next (right1 (show action .K false=(true,true,.N) from rfl) _ _) ?_
  refine Sweep.next (rights (show action .N false=(false,true,.N) from rfl) b _ _) ?_
  rw [ws,List.cons_append]
  exact right1 (show action .N true=(false,true,.F) from rfl) _ _
end New18.Motion
#print axioms New18.Motion.initialRight
#print axioms New18.Motion.initialLeft
#print axioms New18.Motion.retryRight
