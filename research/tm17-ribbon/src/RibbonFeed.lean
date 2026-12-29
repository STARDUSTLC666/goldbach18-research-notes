import RibbonAuto
/-! The same start state and table handle prewritten input.
The three leading zeroes are also used on the blank orbit. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace TM17.Ribbon.Auto

def setup (r : Bits) := R (k:=16) 0 [] (false::false::false::r)
def finite (xs : List ℕ) := view (setup (stream xs))
def infiniteTape : Config 16 := (0, fun i => if i<3 then false else sparse.2 (i-3))

theorem enter (r : Bits) : Go machine 3 (setup r) (liftT (pre 2 [true,true,true] r)) := rfl

variable {xs : List ℕ} {n t j : ℕ}

theorem handled (v : valid xs) (good : clean xs) (t : ℕ) :
    run machine (finite xs) t ≠ none := by
  obtain ⟨a,h,g⟩ := passed (s:=2) (.inl rfl) v good
  have finish : Reads a openRow 13 0 := by
    rcases h with rfl|rfl
    · exact openRowC
    exact openRowD
  obtain ⟨i,l,_,e⟩ := g.thenDo finish (a:=0) (by omega) [true,true,true]
  have p := includeGo ((e []).plus (drift l t))
  have h1 : run machine (finite xs) (3+(i+t))≠none := by
    unfold finite stream
    rw [run_add,iterate_sound (enter _),Option.bind_some,p]
    simp
  intro a
  apply h1
  rw [show 3+(i+t)=t+(3+i) by omega,run_add,a];rfl

theorem fails (v : valid xs) (good : clean xs) (hn : 4≤n) (bad : ¬Has n) :
    ∃ t, xs.sum+n+10≤t ∧ ∀ ys u, run machine (finite (xs++n::ys)) u=none ↔ t<u := by
  obtain ⟨i,l,le,g⟩ := rejected v good hn bad [true,true,true]
  refine ⟨3+i+7,by omega,?_⟩
  intro ys u
  obtain ⟨r,e⟩ : ∃ r, stream ys=openRow r := by
    cases ys with
    | nil => exact ⟨[],rfl⟩
    | cons k ys => exact ⟨scan (k-4) 2 (stream ys),rfl⟩
  have a : run machine (finite (xs++n::ys)) (3+i)=
      some (view (liftT (pre 9 l (openRow r)))) := by
    unfold finite stream
    rw [run_add,iterate_sound (enter _),Option.bind_some,append]
    change run machine (view (liftT (pre 2 [true,true,true] (feed xs (row n (stream ys))))) ) i=_
    rw [e]
    have k := includeGo (g (openRow r))
    rwa [append] at k
  have live : run machine (finite (xs++n::ys)) (3+i+7)≠none := by
    rw [run_add,a,Option.bind_some]
    exact Option.some_ne_none _
  have dead : run machine (finite (xs++n::ys)) (3+i+8)=none := by
    rw [run_add,a];rfl
  constructor
  · intro h
    by_contra! low
    apply live
    rw [show 3+i+7=u+(3+i+7-u) by omega,run_add,h];rfl
  intro lt
  rw [show u=3+i+8+(u-(3+i+8)) by omega,run_add,dead];rfl

theorem sequence16 (v : valid xs) :
    (∃ t, HaltAt machine (finite xs) t) ↔ ∃ n∈xs, ¬Has n := by
  rw [haltExists]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨ys,n,zs,rfl,_,bad⟩ := earliest (xs:=xs) (fun c => handled v c t h)
    exact ⟨n,by simp,bad⟩
  rintro ⟨n,hn,bad⟩
  obtain ⟨ys,m,zs,rfl,c,b⟩ := earliest (xs:=xs) (fun h => bad (h n hn))
  have vy : valid ys := fun k hk => v k (List.mem_append.mpr (Or.inl hk))
  have hm : 4≤m := v m (by simp)
  obtain ⟨i,_,g⟩ := fails vy c hm b
  exact ⟨i+1,(g zs _).mpr (by omega)⟩

theorem agree16 (k t : ℕ) (ht : t≤base k) :
    Near infiniteTape (finite (batches k)) t := by
  refine ⟨rfl,?_⟩
  intro i hi
  cases i with
  | negSucc j => cases j <;> rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j =>
          change ((j+3:ℕ):ℤ)<(t:ℤ) at hi
          change (if ((j+3:ℕ):ℤ)<3 then false
            else sparse.2 (((j+3:ℕ):ℤ)-3))=_
          rw [ite_eq_right (by omega),show ((j+3:ℕ):ℤ)-3=(j:ℤ) by omega,
            agree k _ (by omega)]
          cases j with
          | zero => rfl
          | succ j =>
            change (stream (batches k)).tail[j]?.getD false=(stream (batches k))[j+1]?.getD false
            rw [List.getElem?_tail]

theorem transfer16 {k : ℕ} (h : t≤base k) :
    run machine infiniteTape t=none ↔ run machine (finite (batches k)) t=none :=
  agreesUntil _ (agree16 _ _ h)

theorem output16 (h : First j) :
    ∃ t, j*j+5*j+14≤t ∧ ∀ u, run machine infiniteTape u=none ↔ t<u := by
  obtain ⟨i,le,path⟩ := fails (blockValid j) (cleanBefore h)
    (show 4≤target j by unfold target;omega) h.1
  rw [blockSum] at le
  unfold target at le
  refine ⟨i,by omega,?_⟩
  intro u
  obtain ⟨ys,e⟩ := partialBatches (j+1) u
  have lim := (show u≤j+1+u by omega).trans (baseLarge _)
  rw [transfer16 lim,e,batches,List.append_assoc]
  exact path ys u

theorem full16 : (∃ t, HaltAt machine infiniteTape t) ↔ ∃ n, Bad n := by
  rw [haltExists]
  constructor
  · rintro ⟨t,h⟩
    have d := (transfer16 (baseLarge t)).mp h
    obtain ⟨n,mem,b⟩ := (sequence16 (blockValid t)).mp
      ((haltExists _ _).mpr ⟨t,d⟩)
    obtain ⟨k,_,rfl⟩ := (blockMember t n).mp mem
    exact ⟨_,isBad b⟩
  intro b
  obtain ⟨k,h⟩ := firstOf b
  obtain ⟨i,_,when⟩ := output16 h
  exact ⟨i+1,(when _).mpr (by omega)⟩

theorem time16 (h : HaltAt machine infiniteTape t) :
    ∃ k, First k ∧ Bad (target k) ∧ (∀ n, Bad n → target k≤n) ∧
      k*k+5*k+14≤t ∧ target k<t := by
  obtain ⟨k,a⟩ := firstOf (full16.mp ⟨t,h⟩)
  obtain ⟨i,le,when⟩ := output16 a
  have lt := (when (t+1)).mp ((haltStep _ _ _).mp h).2
  exact ⟨k,a,isBad a.1,fun _ => minimal a,by omega,by unfold target;omega⟩

end TM17.Ribbon.Auto
#print axioms TM17.Ribbon.Auto.sequence16
#print axioms TM17.Ribbon.Auto.full16
#print axioms TM17.Ribbon.Auto.time16
