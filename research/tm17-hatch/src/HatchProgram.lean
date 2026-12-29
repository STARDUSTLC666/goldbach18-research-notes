import HatchLive
/-! An arbitrary finite queue of rows, each with its own delay.
The accumulated left tape records the first decomposition of each
successful row, with no interaction between later tests and the log. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Hatch

abbrev Jobs := List (ℕ × ℕ)
def input : Jobs → Bits → Bits
  | [],r => r
  | (k,n)::xs,r => packet k n (input xs r)
def valid (xs : Jobs) := ∀ x ∈ xs, 4≤x.2
def good (xs : Jobs) := ∀ x ∈ xs, Has x.2

inductive Log : Bits → Jobs → Bits → Prop
  | nil (l : Bits) : Log l [] l
  | cons {l y : Bits} {xs : Jobs} {k n a b : ℕ} (f : First n 2 a b)
      (next : Log (record a b (pad k l)) xs y) : Log l ((k,n)::xs) y

variable {xs : Jobs} {n : ℕ}

theorem inputAppend (xs ys : Jobs) (r : Bits) :
    input (xs++ys) r = input xs (input ys r) := by
  induction xs with
  | nil => rfl
  | cons head xs ih =>
    obtain ⟨k,m⟩ := head
    rw [List.cons_append,input,input,ih]

theorem accepted (v : valid xs) (h : good xs) (l : Bits) :
    ∃ t y, Log l xs y ∧ ∀ r, Go machine t (dock l (input xs r)) (dock y r) := by
  induction xs generalizing l with
  | nil => exact ⟨0,l,.nil _,fun _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨k,n⟩ := x
    have hn := v (k,n) (by simp)
    obtain ⟨a,b,t,f,_,g⟩ := row hn (h _ (by simp))
    obtain ⟨i,y,m,rest⟩ := ih (fun x hx => v x (by simp [hx]))
      (fun x hx => h x (by simp [hx])) (record a b (pad k l))
    refine ⟨launchTime k n + (t+(b-2)*delay k)+i,y,.cons f m,fun r => ?_⟩
    exact ((dispatch hn k l (input xs r)).plus (g k l _)).plus (rest r)

theorem firstFailure (v : valid xs) (h : good xs) (hn : 4≤n) (bad : ¬Has n)
    (k : ℕ) (l : Bits) :
    ∃ t y, Log l xs y ∧ ∀ r,
      Go machine t (dock l (input xs (packet k n r))) (point 1 (n-1) (pad k y) r) := by
  obtain ⟨t,y,m,g⟩ := accepted v h l
  obtain ⟨i,_,f⟩ := failure hn bad
  refine ⟨t+launchTime k n+(i+(n-3)*delay k),y,m,fun r => ?_⟩
  exact ((g _).plus (dispatch hn k y r)).plus (f k y r)

theorem queueLive (v : valid xs) (h : good xs) (l : Bits) :
    Live (view (dock l (input xs []))) := by
  obtain ⟨_,y,_,g⟩ := accepted v h l
  exact (fresh y).before (iterate_sound (g []))

theorem queueStop (v : valid xs) (h : ¬good xs) (l : Bits) :
    Halts (view (dock l (input xs []))) := by
  induction xs generalizing l with
  | nil => exact False.elim (h (by simp [good]))
  | cons x xs ih =>
    obtain ⟨k,n⟩ := x
    have hn := v (k,n) (by simp)
    by_cases yes : Has n
    · obtain ⟨a,b,t,_,_,g⟩ := row hn yes
      have rest : ¬good xs := by
        intro gg
        apply h
        intro x hx
        rcases List.mem_cons.mp hx with e|h'
        · exact e.symm ▸ yes
        exact gg _ h'
      obtain ⟨i,z,path,stop⟩ := ih (fun x hx => v x (by simp [hx])) rest
        (record a b (pad k l))
      have u := iterate_sound ((dispatch hn k l (input xs [])).plus (g k l _))
      refine ⟨launchTime k n+(t+(b-2)*delay k)+i,z,?_,stop⟩
      rw [input,run_add,u]
      exact path
    obtain ⟨i,_,g⟩ := failure hn yes
    exact ⟨_,pointStop ((dispatch hn k l (input xs [])).plus (g k l _))⟩

theorem queue (v : valid xs) (l : Bits) :
    Halts (view (dock l (input xs []))) ↔ ∃ x ∈ xs, ¬Has x.2 := by
  constructor
  · intro h
    by_contra! all
    exact (queueLive v all l).never h
  rintro ⟨x,hx,bad⟩
  exact queueStop v (fun g => bad (g x hx)) l

theorem three (hn : 4≤n) :
    (Halts (view (sparse n [] [])) ↔ ¬ Has n) ∧
    (Live (view (sparse n [] [])) ↔ Has n) := by
  by_cases yes : Has n
  · obtain ⟨a,b,t,_,pos,g⟩ := row hn yes
    have live := (fresh _).before (iterate_sound (sparseStart hn (by omega) (g 0 [] [])))
    exact ⟨iff_of_false live.never (not_not.mpr yes),iff_of_true live yes⟩
  obtain ⟨i,pos,g⟩ := failure hn yes
  have stop : Halts (view (sparse n [] [])) :=
    ⟨_,pointStop (sparseStart hn (by omega) (g 0 [] []))⟩
  exact ⟨iff_of_true stop yes,iff_of_false (fun live => live.never stop) yes⟩

theorem oneTime (k : ℕ) :
    Stops (view (dock [] (alarm k []))) (24*2^k-4*k-9) := by
  rw [show 24*2^k-4*k-9=alarmTime k by have := alarmExact k;omega]
  exact pointStop (alarmStop k [] [])

end TM17.Hatch
#print axioms TM17.Hatch.accepted
#print axioms TM17.Hatch.firstFailure
#print axioms TM17.Hatch.queue
#print axioms TM17.Hatch.three
#print axioms TM17.Hatch.oneTime
