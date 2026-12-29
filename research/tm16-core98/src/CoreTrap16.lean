import CoreSize16
/-! Routing restrictions for implementations of the 20 equations of Core. -/
set_option autoImplicit false
namespace TM16.CoreSize
open ZeroStart
variable {σ : Type} {P : Rules σ} {q : Labels σ} {c : Code}

theorem openCells (s : Gate) (t : Bool) (e : spec c s t = none) :
    (s = .entry ∧ t = c.w) ∨ (s = .k ∧ t = !c.v) := by
  cases s <;> simp [spec] at e ⊢
  case entry => exact e
  case k => cases v : c.v <;> cases t <;> simp_all
  all_goals split at e <;> cases e

theorem locked (h : Core P q c) (id : q.entry = q.k)
    (s : Gate) (t : Bool) : ∃ w d j, P (port q s) t = some (w,d,port q j) := by
  have forcedCmd := forced h s t
  cases e : spec c s t with
  | some a => exact ⟨a.1,a.2.1,a.2.2,by simpa [e,conforms] using forcedCmd⟩
  | none =>
    have he : c.w = c.v := by
      have hc := aliases h 10 6 id
      simpa [partner] using hc
    rcases openCells s t e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨c.w,true,.n,?_⟩
      change P q.entry c.w = some (c.w,true,q.n)
      rw [id]
      conv => lhs; arg 2; rw [he]
      exact h.enterNext
    · refine ⟨!c.v,false,.g,?_⟩
      change P q.k (!c.v) = some (!c.v,false,q.g)
      rw [←id]
      conv => lhs; arg 2; rw [←he]
      exact h.first

/-- Identifying C with K makes the core closed on arbitrary tapes and
independently of every other state in the surrounding machine. -/
theorem noStop (h : Core P q c) (id : q.entry = q.k)
    (s : Gate) (l r : Bits) (n : Nat) :
    ¬ Stops (tick P) ⟨port q s,l,r⟩ n := by
  induction n generalizing s l r with
  | zero =>
    obtain ⟨w,d,j,hw⟩ := locked h id s (front r)
    rintro ⟨b,hb,hn⟩
    have eq : b = ⟨port q s,l,r⟩ := (Option.some.inj hb).symm
    rw [eq] at hn
    simp [tick,hw] at hn
  | succ n ih =>
    obtain ⟨w,d,j,hw⟩ := locked h id s (front r)
    have step : iter (tick P) ⟨port q s,l,r⟩ 1 = some (swing l r (w,d,port q j)) := by
      change tick P _ = _
      simp [tick,hw]
    intro hz
    have rest := (stop_split step hz).2
    rw [Nat.add_sub_cancel] at rest
    cases d
    · exact ih j l.tail (front l :: w :: r.tail) rest
    · exact ih j (w :: l) r.tail rest

/-- If the free K cell halts, any complete trial halts, including a prime. -/
theorem stopAny (h : Core P q c) (halt : P q.k (!c.v) = none) (e t : Nat) (l r : Bits)
    (ht : t ≤ e+1) : ∃ n, Stops (tick P) (trial q c e t l r) n := by
  obtain ⟨a,s,_,_,n,hn⟩ := fullTrial h (e+t+2) e t l r rfl (by omega)
  exact ⟨n,_,hn,by simp [tick, atK, pad, front, halt]⟩

theorem singleHole [Fintype σ] (h : Core P q c) (sz : Fintype.card σ = 10)
    (s : σ) (t : Bool) (halt : P s t = none) :
    s = q.k ∧ t = !c.v := by
  let f := fun i : Fin 10 => port q (ix i.castSucc)
  have inj : Function.Injective f := by
    intro i j eq
    rcases aliases h i.castSucc j.castSucc eq with e | ⟨e,_⟩ | ⟨e,_⟩
    · exact Fin.ext (congrArg (@Fin.val 11) e)
    · have : i.val = 10 := congrArg (@Fin.val 11) e
      omega
    · have : j.val = 10 := congrArg (@Fin.val 11) e
      omega
  have surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [sz]⟩ |>.2
  obtain ⟨i,rfl⟩ := surj s
  have hf := forced h (ix i.castSucc) t
  change P (port q (ix i.castSucc)) t = none at halt
  rw [halt] at hf
  cases e : spec c (ix i.castSucc) t with
  | some a => simp [e,conforms] at hf
  | none =>
    rcases openCells _ _ e with ⟨en,_⟩ | ⟨en,eq⟩
    · have : ∀ k : Fin 10, ix k.castSucc ≠ .entry := by decide +kernel
      exact False.elim (this i en)
    · exact ⟨by rw [show f i = port q (ix i.castSucc) from rfl,en]; rfl,eq⟩

/-- A ten-state core with a missing command stops after every full trial.
In particular, it cannot continue on prime inputs while still having a halt. -/
theorem tenStops [Fintype σ] (h : Core P q c) (sz : Fintype.card σ = 10)
    (hole : ∃ s t, P s t = none) (e t : Nat) (l r : Bits) (ht : t ≤ e+1) :
    ∃ n, Stops (tick P) (trial q c e t l r) n := by
  obtain ⟨s,b,hs⟩ := hole
  obtain ⟨rfl,rfl⟩ := singleHole h sz s b hs
  exact stopAny h hs _ _ _ _ ht

end TM16.CoreSize
#print axioms TM16.CoreSize.noStop
#print axioms TM16.CoreSize.stopAny
#print axioms TM16.CoreSize.tenStops
