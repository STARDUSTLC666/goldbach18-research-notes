import TimeInner
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace New18.Room.Time32
open Motion NoPort
variable {x : Conf} {m : ℕ}

lemma short_ones (l : Tape) : ∃ d t, norm l=norm (w d ++ false::t) ∧ d≤l.length := by
  induction l with
  | nil => exact ⟨0,[],rfl,le_rfl⟩
  | cons b l ih =>
    cases b
    · exact ⟨0,l,rfl,Nat.zero_le _⟩
    obtain ⟨d,t,h,g⟩ := ih
    exact ⟨d+1,t,congrArg (push true) h,Nat.succ_le_succ g⟩

lemma left_ray {r : Tape} {s : State} (v : action s false=(false,false,s)) (i : ℕ) :
    goDir (run step (L s [] r) i)=false := by
  have u (t : ℕ) : ∃ r', run step (L s [] r) t=L s [] r' := by
    induction t with
    | zero => exact ⟨r,rfl⟩
    | succ t ih =>
      obtain ⟨r',e⟩ := ih
      exact ⟨false::r',by rw [run,e];exact lstep v [] r'⟩
  obtain ⟨r',h⟩ := u i
  rw [h]
  exact congrArg (fun z => z.2.1) v

def limitM (m : ℕ) := m+(m+2)*work m

theorem fastM (can : Canonical x) (sz : x.l.length+x.r.length+1≤m)
    (st : x.s=.M) (e : x.h=false) :
    ∃ t≤limitM m, (run step x t).s=.D ∨ ∀ j, goDir (run step x (t+j))=false := by
  have ex : x=L .M (false::x.l) x.r := by
    simp only [L,List.tail_cons,List.headD_cons,can.1,can.2,←e,←st]
  have y := M0 x.l x.r
  rw [←ex] at y
  unfold limitM
  rcases before_one x.l with ⟨b,bh⟩|⟨b,l,bh⟩
  · rw [bh] at sz
    simp only [z,List.length_replicate] at sz
    rw [bh,show z b=z b++[] by simp] at y
    have g := ((y.next (Gs _ _ _)).erase (by intro v;cases v)).1
    refine ⟨1+b,by omega,.inr (fun j => ?_)⟩
    · rw [run_add,g];exact left_ray rfl _
  rw [bh] at y sz
  have g := y.next ((Gs _ _ _).next (G1 _ _))
  rcases before_one l with ⟨s,rfl⟩|⟨s,u,rfl⟩
  · simp only [z,List.length_append,List.length_cons,List.length_replicate] at sz
    rw [show z s=z s++[] by simp] at g
    have q := ((g.next (Hs _ _ _)).erase (by intro v;cases v)).1
    refine ⟨1+(b+1)+s,by omega,.inr (fun j => ?_)⟩
    · rw [run_add,q];exact left_ray rfl _
  have h := g.next ((Hs _ _ _).next (H1 _ _))
  obtain ⟨i,l',el,il⟩ := short_ones u
  obtain ⟨j,r',er,jl⟩ := short_ones x.r
  have eg : L .I u (false::(z s++true::(z b++true::x.r)))=inner l' r' i (s+1) j b := by
    unfold inner
    apply replace_L el
    have v := extend_norm (false::(z s++true::(z b++[true]))) er
    simpa only [List.cons_append,List.nil_append,List.append_assoc,ws,zs] using v
  rw [eg] at h
  simp only [z,List.length_append,List.length_cons,List.length_replicate] at sz
  obtain ⟨k,bk,ek⟩ := from_inner l' r' (m:=m) (u:=i) (s:=s+1) (a:=j) (b:=b)
    (by omega) (by omega)
  refine ⟨1+(b+1)+(s+1)+k,by omega,.inl ?_⟩
  rw [run_add,(h.erase (by intro v;cases v)).1,ek]

end New18.Room.Time32
#print axioms New18.Room.Time32.fastM
