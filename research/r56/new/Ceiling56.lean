import SharpReader56
/-! If the reader is correct just on composite inputs (2,q), its
blank run eventually halts with output length at most twice the
number of reading controls plus two, provided it boots. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Goldbach18.Port56
variable {f : Plug} {k p q : ℕ}

def Safe (f : Plug) := ∀ q : ℕ, 2≤q → ¬q.Prime → drops f 2 q

namespace Reader
variable (d : Reader f k)

theorem honest (s : Safe f) (two : d.language 2) (hq : 2≤q) (x : d.language q) :
    q.Prime := by
  by_contra bad
  exact d.test.progress.exclusive hq ⟨((d.test.updates 2 q le_rfl hq).1 ⟨two,x⟩),s q hq bad⟩

theorem bound (s : Safe f) (two : d.language 2) (hq : 2≤q) (x : d.language q) :
    q≤k := by
  by_contra! gt
  obtain ⟨i,j,lt,c,e⟩ := d.collision
  let n := q+q*(j-i)
  have strict : q<n := Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) (by omega))
  have copy : d.language n := by
    unfold language
    rw [show n-2=q-2+q*(j-i) by unfold n;omega,
      ←d.repeat_at e lt (a:=q-2) (by omega) q]
    exact x
  have h := d.honest s two (q:=n) (by omega) copy
  have div : q ∣ n := ⟨1+(j-i),by unfold n;ring⟩
  have := (Nat.dvd_prime h).mp div
  omega

theorem large (s : Safe f) (two : d.language 2) (p q : ℕ)
    (hp : 1≤p) (hq : 2≤q) (high : 2*k<p+q) :
    reaches (board f) (pair 14 p q) (output 17 (p+q)) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases z : p=0
    · subst p
      rw [show 0+1+q=q+1 by omega]
      exact ⟨6,by decide,unit f q⟩
    have yes := (d.test.updates (p+1) q (by omega) hq).2
    have g : drops f (p+1) q := yes (by
      rintro ⟨a,b⟩
      have := d.bound s two (q:=p+1) (by omega) a
      have := d.bound s two hq b
      omega)
    rw [show p+1+q=p+(q+1) by omega]
    exact g.trans (ih _ (by omega) (by omega) (by omega))

theorem endBound (s : Safe f) (two : d.language 2) (p q : ℕ)
    (hp : 1≤p) (hq : 2≤q) (small : p+q≤2*k+2) :
    ∃ m, m≤2*k+2 ∧ reaches (board f) (pair 14 p q) (output 17 m) := by
  by_cases unitary : p=1
  · subst p
    exact ⟨q+1,by omega,6,by decide,unit f q⟩
  have both := d.test.updates p q (by omega) hq
  by_cases hit : d.language p ∧ d.language q
  · have a := d.bound s two (q:=p) (by omega) hit.1
    have b := d.bound s two hq hit.2
    obtain ⟨m,w,g⟩ := endBound s two (p+q) 2 (by omega) le_rfl (by omega)
    exact ⟨m,w,(both.1 hit).trans g⟩
  obtain ⟨m,w,g⟩ := endBound s two (p-1) (q+1) (by omega) (by omega) (by omega)
  exact ⟨m,w,(both.2 hit).trans g⟩
termination_by (2*k+2-(p+q),p)
decreasing_by all_goals simp_wf; omega

include d in
theorem ceiling (s : Safe f) (booted : reaches (board f) (blank 5) (pair 14 2 2)) :
    ∃ m, m≤2*k+2 ∧ reaches (board f) (blank 5) (output 17 m) := by
  have pos := d.first.isLt
  by_cases two : d.language 2
  · obtain ⟨m,h,g⟩ := d.endBound s two 2 2 (by decide) le_rfl (by omega)
    exact ⟨m,h,booted.trans g⟩
  have x := (d.test.updates 2 2 le_rfl le_rfl).2 (fun t => two t.1)
  exact ⟨4,by omega,(booted.trans x).trans ⟨6,by decide,unit f 3⟩⟩

end Reader
end Goldbach18.Port56
#print axioms Goldbach18.Port56.Reader.bound
#print axioms Goldbach18.Port56.Reader.large
#print axioms Goldbach18.Port56.Reader.ceiling
