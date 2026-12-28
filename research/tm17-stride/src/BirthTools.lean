import BirthGrow
/-! Lift finite certificates to all observation times. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace TM17.Stride.Birth
open Dual (Slot signal terminal pair')
variable {o : Slot} {x y : Config 17} {n t p q : ℕ}

theorem leftForever (s : Fin 17) (b : Bool) (k : ℕ) (r : Bits)
    (g : act (board o) s false=some (b,false,s))
    (ok : ∀ w, clear (view (R s [] (false::w))) = true) :
    Result o (view (R s (zero k []) (false::r))) none := by
  have e : view (R (k:=17) s (zero k []) (false::r))=view (R s [] (false::r)) := by
    refine Prod.ext rfl ?_
    funext i
    cases i with
    | negSucc j => exact (allZero_zero k allZero_nil j).trans (allZero_nil j).symm
    | ofNat j => cases j <;> rfl
  rw [e]
  apply forever (P:=fun c => ∃ z,c=view (R s [] (false::z))) _ ⟨r,rfl⟩
  rintro _ ⟨z,rfl⟩
  have f : Go (board o) 1 (R s [] (false::z)) (R s [] (false::b::z)) := by
    change ((board o s).1).map _ = _
    change (board o s).1=_ at g
    rw [g]
    rfl
  refine ⟨_,1,by decide,⟨iterate_sound f,?_⟩,_,rfl⟩
  intro i less
  rw [show i=0 by omega]
  exact ⟨_,rfl,.inl (ok _)⟩

theorem loop (path : Path o n x x) (pos : 0<n) : Result o x none :=
  forever (P:=fun c => c=x) (fun _ e => by subst e; exact ⟨_,n,pos,path,rfl⟩) rfl

theorem Path.prefixDone (path : Path o n x y) {a : Option ℕ} (r : Result o y a) :
    Result o x (a.map (n+·)) := by
  cases a with
  | none => exact path.lift r
  | some k =>
    obtain ⟨z,h,end0,last⟩ := r
    exact ⟨z,path.join h,end0,last⟩

theorem cleanSignal (hp : 3≤p) (hq : 3≤q) (qodd : q%2=1) : ¬Clean (signal p q) := by
  rintro (h | ⟨_,mono⟩)
  · have neg : clear (signal p q)=false := by
      simp [clear,signal]
      omega
    exact Bool.false_ne_true (neg.symm.trans h)
  have marked : (signal p q).2 (-(↑(q+5):ℤ))=true := by apply decide_eq_true;omega
  have blank0 : (signal p q).2 (-(↑(q+4):ℤ))=false := by apply decide_eq_false;omega
  exact Bool.false_ne_true (blank0.symm.trans (mono (q+4) (q+5) (by omega) (by omega) marked))

theorem cleanStop (hn : 6≤n) : ¬Clean (terminal n) := by
  rintro (h | ⟨eq,_⟩)
  · have neg : clear (terminal n)=false := by
      simp [clear,terminal]
      omega
    exact Bool.false_ne_true (neg.symm.trans h)
  exact (by decide : (4:Fin 17)≠9) eq

theorem noInput {a : Option ℕ} (r : Result o x a) (hp : 3≤p) (oddp : p%2=1)
    (hq : 3≤q) (oddq : q%2=1) :
    run (board o) x t ≠ some (pair' p q) := by
  intro e
  have noSmall (b : ℕ) (prime : b.Prime) (eq : b+2=p+q) : False := by
    have div : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp div
    omega
  rcases lineAlternative o oddp hq oddq with ⟨u,v,win,g⟩|⟨_,g⟩
  · have h := win.1
    obtain ⟨pu,pv,sum,le⟩ := h
    have u3 : 3≤u := by
      have := pu.two_le
      by_contra! h2
      exact noSmall v pv (by omega)
    have vodd : v%2=1 := by
      by_contra! h2
      have div : 2 ∣ v := Nat.dvd_of_mod_eq_zero (by omega)
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pv).mp div
      omega
    apply cleanSignal u3 (show 3≤v by omega) vodd
    apply r.clearAll (n:=t+lineTime p q)
    rw [run_add,e]
    exact g.path
  apply cleanStop (show 6≤p+q by omega)
  apply r.clearAll (n:=t+lineTime p q)
  rw [run_add,e]
  exact g.path

end TM17.Stride.Birth
#print axioms TM17.Stride.Birth.noInput
