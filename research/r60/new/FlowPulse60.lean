import FlowTable60
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow60
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58 Flow59
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}



open Blink46 (stays written)

lemma readout_at (t : ℕ) (c : ℤ) :
    cell (run step blank t) c = Blink46.read (pos t+c) t := by
  rw [Blink46.read,absolute,Mark33.blank_drift,full_run,show pos t+c-pos t=c by omega]
  rfl

/-- A pulse at *any* time, including startup, locates an actual pair. -/
theorem pinpoint (g : Burst c t) : Pin (t+5) ∧ pos (t+5)=c+1 := by
  obtain ⟨p,a,b,u⟩ := trace_four g
  have h : pos (t+3) = c-1 := by
    rw [Blink46.move (t+3),a] at p
    change pos (t+3)+1=c at p
    omega
  have j : pos (t+5)=c+1 := by rw [Blink46.move (t+4),p,b];rfl
  have l : cell (run step blank (t+5)) (-2)=false := by
    rw [readout_at,j,show c+1+(-2)=c-1 by omega,stays (t:=t+4) (by omega),written h,a]
    rfl
  refine ⟨?_,j⟩
  rintro (e|⟨y,z⟩|w)
  · apply e
    change (mark (t+5)).1=.O
    rw [Blink46.state (t+4),b];rfl
  · rcases u with r|⟨m,n⟩
    · have x := h
      rw [Blink46.move (t+2),r] at h
      change pos (t+2)+1=c-1 at h
      have v : pos (t+2)=c-2 := by omega
      rw [readout_at,j,show c+1+(-3)=c-2 by omega,
        stays (t:=t+4) (by omega),stays (t:=t+3) (by omega),written v,r] at z
      cases z
    have v := h
    rw [Blink46.move (t+2),m] at h
    change pos (t+2)+(-1)=c-1 at h
    have f : pos (t+1)=c+1 := by
      rw [Blink46.move (t+1),n] at h
      change pos (t+1)+(-1)+(-1)=c-1 at h;omega
    change (mark (t+5)).2=false at y
    rw [←by_head,j] at y
    change Blink46.read (c+1) (t+5)=false at y
    rw [stays (t:=t+4) (by omega),stays (t:=t+3) (by omega),
      stays (t:=t+2) (by omega),written f,n] at y
    cases y
  rw [l] at w
  contradiction

theorem locate (g : Burst c t) :
    ∃ k p q : ℕ, c+1=k ∧ Reached (t+5) (pair p q) k ∧
      p+q=2*k+4 ∧ 1≤p ∧ 2≤q := by
  obtain ⟨m,n⟩ := pinpoint g
  obtain ⟨k,p,q,v,e,a,b⟩ := source m
  exact ⟨k,p,q,n.symm.trans v.head,v,e,a,b⟩
end New18.Room.Flow60

#print axioms New18.Room.Flow60.pinpoint
#print axioms New18.Room.Flow60.locate
