import Run105
/-! From a blank tape, check either an early stop, an exact cycle
within the finite representation or a permanent right-going scan. -/
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000
namespace Infer105
open ZeroStart

def cycle14 (v : ℕ) (z : Zip) : Bool :=
  match iter (tick (table v)) z 14 with
  | none => false
  | some u => u.state == z.state && u.back == z.back && u.fore == z.fore

def drift (v : ℕ) (z : Zip) : Bool :=
  z.fore == [] && (table v z.state false == some (true,true,z.state) ||
    table v z.state false == some (false,true,z.state))

def check (v : ℕ) (s : Fin 16) : Bool :=
  let run := iter (tick (table v)) (seed s)
  (run 4).isNone || match run 7 with
  | none => false
  | some z => drift v z || cycle14 v z

theorem allChecked : (digits.all (fun v => decide (∀ s : Fin 16, s≠14 → check v s=true)))=true := by
  decide +kernel

theorem recurring {v : ℕ} {z : Zip} (h : cycle14 v z=true) (t : ℕ) :
    ¬Stops (tick (table v)) z t := by
  have rep : iter (tick (table v)) z 14=some z := by
    unfold cycle14 at h
    cases e : iter (tick (table v)) z 14 with
    | none => simp [e] at h
    | some u =>
      simp only [e,Bool.and_eq_true,beq_iff_eq] at h
      rcases z with ⟨s,l,r⟩
      rcases u with ⟨a,b,c⟩
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ : (a=s ∧ b=l) ∧ c=r := h
      rfl
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro hit
    obtain ⟨a,b⟩ := stop_split rep hit
    exact ih (t-14) (by omega) b

theorem drifting {v : ℕ} {z : Zip} (h : drift v z=true) (t : ℕ) :
    ¬Stops (tick (table v)) z t := by
  obtain ⟨s,l,r⟩ := z
  simp only [drift,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨rfl,k⟩ := h
  have : ∃ w, table v s false=some (w,true,s) := by
    rcases k with k|k
    · exact ⟨_,k⟩
    · exact ⟨_,k⟩
  obtain ⟨w,f⟩ := this
  have go (i : ℕ) : iter (tick (table v)) ⟨s,l,[]⟩ i=some ⟨s,pad w i l,[]⟩ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change (iter _ _ i).bind _ = _
      rw [ih,pad_s]
      change tick _ _ = _
      simp only [tick,show front []=false by rfl,f,Option.map_some]
      rfl
  rintro ⟨u,k,g⟩
  have a := go (t+1)
  change (iter _ _ t).bind _ = _ at a
  rw [k] at a
  change tick _ u = _ at a
  rw [g] at a
  contradiction

theorem cap {v : ℕ} (hv : v ∈ digits) (s : Fin 16) {t : ℕ}
    (h : Stops (tick (table v)) (seed s) t) : t≤3 := by
  by_cases l : s=14
  · subst s
    have c : iter (tick (table v)) (seed (14:Fin 16)) 7 = some ⟨14,[false,false,false,false],[]⟩ := by
      simp [digits] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    have p := runMap (linkSelf v) (seed (14:Fin 16)) 7
    rw [c,Option.map_some] at p
    have eq : image ix ⟨14,[false,false,false,false],[]⟩=image ix (seed 14) := by
      refine Prod.ext rfl (funext fun i => ?_)
      cases i with
      | ofNat j => rfl
      | negSucc j =>
        change [false,false,false,false].getD j false=[].getD j false
        iterate 4
          cases j
          · rfl
          rename_i j
        rfl
    rw [eq] at p
    have never (k : ℕ) : ¬Stops (step (table v)) (image ix (seed 14)) k := by
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro st
        obtain ⟨a,b⟩ := stop_split p st
        exact ih (k-7) (by omega) b
    exact (never t ((stopsMap (linkSelf v) _ _).mpr h)).elim
  have a := of_decide_eq_true (List.all_eq_true.mp allChecked v hv) s l
  rw [check,Bool.or_eq_true] at a
  rcases a with l|r
  · have e := Option.isNone_iff_eq_none.mp l
    by_contra g
    obtain ⟨u,r,_⟩ := h
    rw [show t=4+(t-4) by omega,iter_add,e] at r
    contradiction
  · cases e : iter (tick (table v)) (seed s) 7 with
    | none => simp [e] at r
    | some z =>
      simp only [e,Bool.or_eq_true] at r
      have hit := (stop_split e h).2
      exact (r.elim (fun d => drifting d _ hit) (fun c => recurring c _ hit)).elim

theorem blankCap {m : Table} (h : Classified m) (s : Fin 16) {t : ℕ}
    (die : Stops (step m) (s,zero) t) : t≤3 := by
  obtain ⟨v,e,hv,num,r⟩ := classLink h
  obtain ⟨i,l,rfl⟩ := num.2 s
  have a := stopsMap r (seed ⟨i,l⟩) t
  rw [blankView] at a
  exact cap hv _ (a.mp die)

theorem sharp : Stops (step (table 210)) (3,zero) 3 := by
  have h : Stops (tick (table 210)) (seed (3:Fin 16)) 3 := ⟨_,rfl,rfl⟩
  have g := (stopsMap (linkSelf 210) _ _).mpr h
  rw [blankView] at g
  exact g
end Infer105
#print axioms Infer105.blankCap
#print axioms Infer105.sharp
