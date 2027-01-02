import SwitchTape
/-! Changing only the start state cannot turn any of the five tables
into a blank search. Every true stop from a blank tape is at time 0 or 1. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM104.Switch
open ZeroStart S
variable {m : Mode}

def Safe (m : Mode) (s : S) (l r : Bits) :=
  ∀ t, ¬Stops (step m) (view m ⟨s,l,r⟩) t

private theorem pull {s u : S} {l r a b : Bits} {t : ℕ}
    (h : iter (tick prog) ⟨s,l,r⟩ t = some ⟨u,a,b⟩) (ok : Safe m u a b) :
    Safe m s l r := fun _ hit => ok _ (stop_split (project m h) hit).2

private theorem clear {s : S} {w : Bool} (h : prog s false=some (w,true,s))
    (m : Mode) (l : Bits) : Safe m s l [] := by
  have d : ∀ i, iter (tick prog) ⟨s,l,[]⟩ i=some ⟨s,pad w i l,[]⟩ := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      change (iter _ _ i).bind _ = _
      rw [ih,pad_s]
      change tick prog _ = _
      simp only [tick,show front []=false by rfl,h,Option.map_some]
      rfl
  rintro t ⟨x,g,k⟩
  have z := project m (d (t+1))
  change (iter _ _ t).bind _ = _ at z
  rw [g] at z
  change step m x=some _ at z
  rw [k] at z
  contradiction

private theorem zeroes (s : S) (m : Mode) (a b : ℕ) :
    view m ⟨s,pad false a [],pad false b []⟩ = view m (seed s) := by
  have e (k i : ℕ) : (pad false k []).getD i false=false := by
    induction k generalizing i with
    | zero => simp [pad]
    | succ k ih =>
      rw [pad_s]
      cases i with
      | zero => rfl
      | succ i => simpa using ih i
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | negSucc j => exact (e a j).trans (e 0 j).symm
  | ofNat j => exact (e b j).trans (e 0 j).symm

private theorem fixed {s : S} {k : ℕ} (pos : 0 < k) (a b : ℕ)
    (h : iter (tick prog) (seed s) k=some ⟨s,pad false a [],pad false b []⟩)
    (m : Mode) : Safe m s [] [] := by
  have g := project m h
  rw [zeroes] at g
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro hit
    obtain ⟨v,w⟩ := stop_split g hit
    exact ih (t-k) (by omega) w

theorem ordinary (s : S) (m : Mode) (d : s≠D) (x : s≠X) (o : s≠O) :
    Safe m s [] [] := by
  have j (k : ℕ) : Safe m J [] (pad false k []) := by
    unfold Safe
    rw [show view m ⟨J,[],pad false k []⟩=view m (seed J) from zeroes J m 0 k]
    exact clear (show prog J false=some (false,true,J) by rfl) m []
  have n := clear (show prog N false=some (true,true,N) by rfl) m
  have f := clear (show prog F false=some (true,true,F) by rfl) m
  cases s with
  | N => exact n []
  | A => exact pull (t:=2) rfl (n [false,false])
  | B => exact fixed (k:=2) (by decide) 1 1 rfl m
  | D => contradiction
  | E => exact pull (t:=1) rfl (j 2)
  | F => exact f []
  | G => exact pull (t:=6) rfl (n [false,false,true,false])
  | H => exact pull (t:=5) rfl (n [false,false,true,false])
  | I => exact pull (t:=3) rfl (n [false,false,false])
  | J => exact j 0
  | K => exact pull (t:=1) rfl (n [false])
  | L => exact pull (t:=1) rfl (f [false])
  | M => exact fixed (k:=2) (by decide) 0 2 rfl m
  | P => exact fixed (k:=7) (by decide) 4 0 rfl m
  | Q => exact pull (t:=2) rfl (j 3)
  | X => contradiction
  | O => contradiction


private theorem branch (m : Mode) (t : ℕ)
    (h : Stops (step m) (view m (seed D)) t) : t ≤ 1 := by
  have u : iter (tick prog) (seed D) 1=some ⟨X,pad false 1 [],pad false 0 []⟩ := rfl
  have y := project m u
  rw [zeroes] at y
  obtain ⟨_,k⟩ := stop_split y h
  cases c : m.halt true with
  | false =>
    have en : number m X=number m B := by
      apply Fin.ext
      change idCode m X = 2
      simp [idCode,c]
    rw [show view m (seed X)=view m (seed B) from Prod.ext en rfl] at k
    exact (ordinary B m (by decide) (by decide) (by decide) _ k).elim
  | true =>
    have w : step m (view m (seed X))=none := by
      cases m with
      | small => contradiction
      | control a b =>
        change a=true at c
        subst a
        cases b <;> rfl
    have z : Stops (step m) (view m (seed D)) 1 := ⟨_,y,w⟩
    exact (stop_split h.choose_spec.1 z).1

theorem anyStart (m : Mode) (q : Fin m.size) (t : ℕ)
    (h : Stops (step m) (q,fun _ => false) t) : t ≤ 1 := by
  by_cases endState : q.val=15
  · have z : step m (q,fun _ => false)=none := by
      cases m with
      | small =>
        have v : q.val<15 := q.isLt
        omega
      | control a b =>
        have e : q=(15 : Fin (Mode.control a b).size) := Fin.ext endState
        subst q
        rfl
    have hit : Stops (step m) (q,fun _ => false) 0 := ⟨_,rfl,z⟩
    have := (stop_split h.choose_spec.1 hit).1
    omega
  have lt : q.val<15 := by
    have v := q.isLt
    cases m <;> simp only [Mode.size] at v <;> omega
  let i : Fin 15 := ⟨q.val,lt⟩
  have e : number m (key i)=q := by
    have c : ∀ j : Fin 15, idCode m (key j)=j.val := by
      intro j
      fin_cases j <;> rfl
    exact Fin.ext (c i)
  have y : (q,(fun _ : ℤ => false))=view m (seed (key i)) := by
    refine Prod.ext e.symm (funext fun j => ?_)
    cases j <;> simp [view,seed,cells]
  rw [y] at h
  by_cases d : key i=D
  · rw [d] at h
    exact branch _ _ h
  have v : ∀ j, key j≠X ∧ key j≠O := by decide +kernel
  exact (ordinary (key i) m d (v i).1 (v i).2 _ h).elim

end TM104.Switch
#print axioms TM104.Switch.anyStart
