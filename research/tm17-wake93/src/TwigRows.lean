import TwigSeed
/-! An explicit branch after the greedy decomposition of 27.
The finite certificate is checked on candidate pairs. The transition
bounds do not enter the computation of the certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000
namespace TM17.Twig

theorem gap27 : Nearest 23 27 := by
  refine ⟨by decide +kernel,by decide,?_⟩
  intro j lo hi
  have : j=24 ∨ j=25 ∨ j=26 ∨ j=27 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> decide +kernel

theorem enter (l r : Bits) :
    Run1 machine (front 27 l (zero 4 r)) (point 25 3 l r) := by
  have a := push gap27 (show 27=23+3+1 by rfl) l (zero 3 r)
  have b : Run1 machine (front 3 (frame 23 l) (zero 3 r)) (accepted 23 3 l (more r)) :=
    lastPrime Nat.prime_three (frame 23 l) (zero 3 r)
  obtain ⟨x,_,_,_,_,g⟩ := restore 23 (q:=3) (by decide) (by decide) l
  have c := (reload 23 (q:=3) (by decide) l r).plus (g r)
  exact (a.trans_run b.run).trans_run (Run.ofGo c)

def check : ℕ → ℕ → ℕ → Bool
  | 0,p,q => decide (p=89 ∧ q=9)
  | i+1,p,q =>
      if p.Prime then decide (q.Prime ∧ 3≤q ∧ 2∣p+q) && check i (p+q-1) 3
      else decide (2≤p) && check i (p-1) (q+1)

theorem accepts : check 97 25 3=true := by decide +kernel

theorem follow {p q k : ℕ} (h : check k p q=true) (l : Bits) :
    ∃ d, Run machine (point p q l (zero d [false,false])) (point 89 9 l [false,false]) := by
  induction k generalizing p q with
  | zero =>
    rw [check,decide_eq_true_eq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨0,Run.refl _⟩
  | succ i ih =>
    rw [check] at h
    split at h
    · rename_i hp
      rw [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨hq,ge,ev⟩,hg⟩ := h
      obtain ⟨d,b⟩ := ih hg
      obtain ⟨t,_,a⟩ := success hp hq ge ev l
      exact ⟨d+2,(Run.ofGo (a (zero d [false,false]))).trans b⟩
    · rename_i bad
      rw [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨d,b⟩ := ih h.2
      exact ⟨d,(Run.ofGo (leftComposite h.1 bad q l (zero d [false,false]))).trans b⟩

def finalState (l : Bits) := finish (frame 7 (frame 89 l)) []

theorem end98 (l : Bits) :
    Run1 machine (point 89 9 l [false,false]) (finalState l) := by
  have near : Nearest 7 9 := by
    refine ⟨by decide +kernel,by decide,?_⟩
    intro j lo hi
    have : j=8 ∨ j=9 := by omega
    rcases this with rfl|rfl <;> decide +kernel
  exact alarm (by decide +kernel : Nat.Prime 89) near rfl l []

theorem represented : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=98 :=
  ⟨79,19,by decide +kernel,by decide +kernel,rfl⟩

theorem trace {n : ℕ} {ps : List ℕ} (h : Chain n ps 27) :
    ∃ u v w d, n+3<u ∧ u≤v ∧ v<w ∧
      run machine (seed n) u=some (view (point 25 3 (save ps []) (zero d [false,false]))) ∧
      run machine (seed n) v=some (view (point 89 9 (save ps []) [false,false])) ∧
      run machine (seed n) w=some (view (finalState (save ps []))) ∧
      step machine (view (finalState (save ps [])))=none ∧
      run machine (seed n) (w+1)=none := by
  let l := save ps []
  obtain ⟨d,j,hj⟩ := follow accepts l
  obtain ⟨i,hi,gi⟩ := enter l (zero d [false,false])
  obtain ⟨k,hk,gk⟩ := end98 l
  obtain ⟨t,ht,top⟩ := h.launch (allZero_zero 4 (allZero_zero d (allZero_zero 2 allZero_nil)))
  have a : run machine (seed n) (t+i)=some (view (point 25 3 l (zero d [false,false]))) := by
    rw [run_add,top]
    exact iterate_sound gi
  have b : run machine (seed n) (t+i+j)=some (view (point 89 9 l [false,false])) := by
    rw [run_add,a]
    exact iterate_sound hj
  have c : run machine (seed n) (t+i+j+k)=some (view (finalState l)) := by
    rw [run_add,b]
    exact iterate_sound gk
  refine ⟨t+i,t+i+j,t+i+j+k,d,by omega,by omega,by omega,a,b,c,stopped _ _,?_⟩
  rw [run_add,c]
  rfl

theorem deepAlarm (k : ℕ) :
    ∃ n ps u, n%2=1 ∧ ps.length=k ∧ Chain n ps 27 ∧ n+3<u ∧
      run machine (seed n) u=some (view (finalState (save ps []))) ∧
      run machine (seed n) (u+1)=none := by
  obtain ⟨n,ps,odd,hk,h⟩ := towers k 27 (by decide)
  obtain ⟨i,j,u,_,hi,hj,hu,_,_,endState,_,gone⟩ := trace h
  exact ⟨n,ps,u,odd,hk,h,by omega,endState,gone⟩

theorem sample :
    ∃ u, 30<u ∧ run machine (seed 27) u=some (view (finalState [])) ∧
      run machine (seed 27) (u+1)=none := by
  obtain ⟨i,j,u,_,hi,hj,hu,_,_,endState,_,gone⟩ := trace (Chain.done 27)
  exact ⟨u,by omega,endState,gone⟩

end TM17.Twig
#print axioms TM17.Twig.enter
#print axioms TM17.Twig.accepts
#print axioms TM17.Twig.follow
#print axioms TM17.Twig.represented
#print axioms TM17.Twig.trace
#print axioms TM17.Twig.deepAlarm
#print axioms TM17.Twig.sample
