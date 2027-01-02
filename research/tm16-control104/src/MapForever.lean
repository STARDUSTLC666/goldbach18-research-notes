import MapExamples
/-! A finite observation forces an infinite consequence. From any initial
tape, 186 tracked steps exclude all later halts. From a blank tape,
192 tracked steps force the whole future control and movement stream. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace QuickMap
open ZeroStart QuickStream

abbrev Physical (σ : Type) := σ × (Int → Bool)
variable {σ : Type} {p : Rules σ} {f : Q16 → σ} {k : ℕ}
def physicalStep (p : Rules σ) (x : Physical σ) : Option (Physical σ) :=
  (p x.1 (x.2 0)).map fun (w,d,q) =>
    let shift : Int := if d then 1 else -1
    (q,fun i => if i+shift=0 then w else x.2 (i+shift))

def view (f : Q16 → σ) (x : X) : Physical σ := (f x.1,x.2)

theorem closed (a : Track p f k) (h : 186≤k) (x : X) (t : ℕ) :
    ∃ y, iter (physicalStep p) (view f x) t=some (view f y) := by
  induction t with
  | zero => exact ⟨x,rfl⟩
  | succ t ih =>
    obtain ⟨y,g⟩ := ih
    obtain ⟨w,d,q',b⟩ := (rigidity a h).2.1 y.1 (y.2 0)
    let shift : Int := if d then 1 else -1
    refine ⟨(q',fun i => if i+shift=0 then w else y.2 (i+shift)),?_⟩
    change (iter _ _ t).bind _ = _
    rw [g]
    change physicalStep p (view f y) = _
    unfold physicalStep view
    simp only [b]
    rfl

theorem never (a : Track p f k) (h : 186≤k) (x : X) (t : ℕ) :
    ¬Stops (physicalStep p) (view f x) t := by
  intro s
  obtain ⟨_,e⟩ := closed a h x (t+1)
  have := (stop_split e s).1
  omega

theorem mirrorLaw (x : X) :
    ((∀ q b, p (f q) b=some (lift f (table q b))) →
        physicalStep p (view f x)=some (view f (go x))) ∧
    ((∀ q b, p (f q) b=some (lift f (alt q b))) →
        physicalStep p (view f x)=some (view f (advance x))) := by
  constructor <;> intro e <;> simp only [physicalStep,view,e] <;> rfl

theorem fixedFuture (a : Track p f k) (h : 192≤k) (blank : ∀ x, a.tape 0 x=false) :
    (∀ t, iter (physicalStep p) (view f start) t=some (view f (trace t)) ∧
        ∀ q b, p (f q) b=some (lift f (table q b))) ∨
    (∀ t, iter (physicalStep p) (view f start) t=some (view f (recolored t)) ∧
        ∀ q b, p (f q) b=some (lift f (alt q b))) := by
  obtain ⟨b,e⟩ := two a h blank
  cases b
  · left
    have v : ∀ q b, p (f q) b=some (lift f (table q b)) := by
      intro q b
      have u : recolor false false false q b=table q b := Option.some.inj (sameTable q b)
      rw [e,u]
    intro t
    refine ⟨?_,v⟩
    induction t with
    | zero => rfl
    | succ t ih =>
      change (iter _ _ t).bind _ = _
      rw [ih,show trace (t+1)=go (trace t) from runAdd start t 1]
      exact (mirrorLaw _).1 v
  · right
    intro t
    refine ⟨?_,e⟩
    induction t with
    | zero => rfl
    | succ t ih =>
      change (iter _ _ t).bind _ = _
      rw [ih,show recolored (t+1)=advance (recolored t) from Function.iterate_succ_apply' _ _ _]
      exact (mirrorLaw _).2 e

theorem forever (a : Track p f k) (h : 192≤k) (blank : ∀ x, a.tape 0 x=false)
    (t : ℕ) :
    ∃ tape w, iter (physicalStep p) (view f start) t=some (f (trace t).1,tape) ∧
      p (f (trace t).1) (tape 0) =
        some (w,(table (trace t).1 ((trace t).2 0)).2.1,f (trace (t+1)).1) ∧
      ((trace t).1=12 → tape=(trace t).2) := by
  rcases fixedFuture a h blank with v|v
  · obtain ⟨s,r⟩ := v t
    refine ⟨(trace t).2,(table (trace t).1 ((trace t).2 0)).1,s,?_,fun _ => rfl⟩
    rw [show trace (t+1)=go (trace t) from runAdd start t 1]
    exact r _ _
  · obtain ⟨s,r⟩ := v t
    obtain ⟨q,d,e⟩ := aligned t
    refine ⟨(recolored t).2,(alt (recolored t).1 ((recolored t).2 0)).1,?_,?_,fun g => congrArg Prod.snd (e g).symm⟩
    · rw [q];exact s
    rw [d,q,(aligned (t+1)).1,show recolored (t+1)=advance (recolored t) from
      Function.iterate_succ_apply' _ _ _]
    exact r _ _

end QuickMap
#print axioms QuickMap.never
#print axioms QuickMap.fixedFuture
#print axioms QuickMap.forever
